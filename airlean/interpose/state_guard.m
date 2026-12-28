// state_guard.m — Globals, state objects, ordering trace, page guard, pending memory & staging
#import "internal.h"

MTLREC_INTERNAL pthread_mutex_t g_lock;
MTLREC_INTERNAL pthread_mutex_t g_hook_lock;
MTLREC_INTERNAL pthread_mutex_t g_cb_init_lock;
MTLREC_INTERNAL pthread_cond_t g_cb_init_cond = PTHREAD_COND_INITIALIZER;
MTLREC_INTERNAL pthread_mutex_t g_commit_lock = PTHREAD_MUTEX_INITIALIZER;
MTLREC_INTERNAL atomic_int g_rotate_inflight;
MTLREC_INTERNAL FILE *g_out;
MTLREC_INTERNAL FILE *g_after;
MTLREC_INTERNAL FILE *g_meta;
MTLREC_INTERNAL FILE *g_events;
MTLREC_INTERNAL FILE *g_gpu;
MTLREC_INTERNAL FILE *g_blobs;
MTLREC_INTERNAL atomic_bool g_recording;
MTLREC_INTERNAL atomic_bool g_forked_closed;
MTLREC_INTERNAL BOOL g_meta_on;
MTLREC_INTERNAL BOOL g_events_on;
MTLREC_INTERNAL BOOL g_gpu_on;
MTLREC_INTERNAL BOOL g_blobs_on;
MTLREC_INTERNAL _Atomic(char *) g_out_path;
MTLREC_INTERNAL _Atomic pid_t g_pid;
MTLREC_INTERNAL _Atomic unsigned long long g_epoch;
MTLREC_INTERNAL _Atomic long g_evn;
MTLREC_INTERNAL long g_objid;
MTLREC_INTERNAL BOOL g_snapshot;
MTLREC_INTERNAL BOOL g_after_on;
MTLREC_INTERNAL BOOL g_trace;
MTLREC_INTERNAL BOOL g_encoder_status;
MTLREC_INTERNAL BOOL g_guard;
MTLREC_INTERNAL size_t g_pagesize = 16384;
MTLREC_INTERNAL unsigned long long g_snap_max = 64ull << 20;
MTLREC_INTERNAL BOOL g_snap_window = YES;
MTLREC_INTERNAL unsigned long long g_max_bytes;
MTLREC_INTERNAL _Atomic unsigned long long g_out_bytes;
MTLREC_INTERNAL _Atomic unsigned long long g_budget_reserved;
MTLREC_INTERNAL long g_dedupe_n;
MTLREC_INTERNAL NSCountedSet *g_sigs;
MTLREC_INTERNAL NSMutableSet *g_keepsigs;
MTLREC_INTERNAL NSMutableSet *g_keep_kernels;
MTLREC_INTERNAL NSMutableArray<NSString *> *g_keep_patterns;
MTLREC_INTERNAL __thread BOOL t_nosnap;
MTLREC_INTERNAL __thread BOOL t_waitpend;
MTLREC_INTERNAL __thread BOOL t_ignore_self_opaque;
MTLREC_INTERNAL NSMutableArray *g_waits;
MTLREC_INTERNAL NSString *g_libdir;
MTLREC_INTERNAL _Atomic long g_seq;
MTLREC_INTERNAL _Atomic long g_cbid;
MTLREC_INTERNAL _Atomic unsigned long long g_present_epoch;
MTLREC_INTERNAL NSHashTable *g_enq;
MTLREC_INTERNAL NSHashTable *g_live_cbs;
MTLREC_INTERNAL NSHashTable *g_rsets;
MTLREC_INTERNAL long g_enqn;
MTLREC_INTERNAL BOOL g_snap_private;
static NSMapTable *g_snapq_by_dev;    // per-device queue for private-buffer snapshots
MTLREC_INTERNAL NSCountedSet *g_counts;
MTLREC_INTERNAL NSMutableSet *g_hooked;
MTLREC_INTERNAL NSMutableSet *g_ourImps;
MTLREC_INTERNAL NSMutableDictionary *g_classes;
MTLREC_INTERNAL NSMutableArray *g_unsupported;
MTLREC_INTERNAL __thread int t_depth;
MTLREC_INTERNAL int g_gpu_snap;
MTLREC_INTERNAL unsigned long long g_gpu_inflight;
MTLREC_INTERNAL unsigned long long g_gpu_inflight_max;
MTLREC_INTERNAL __thread __unsafe_unretained id t_enc;
MTLREC_INTERNAL __thread __unsafe_unretained NSMutableArray *t_copies;
                                      // @[buffer, start, length] (owned by record_dispatch)
MTLREC_INTERNAL __thread BOOL t_ours;
MTLREC_INTERNAL __thread __unsafe_unretained id t_ind;
MTLREC_INTERNAL __thread NSUInteger t_ind_off;
MTLREC_INTERNAL __thread __unsafe_unretained NSString *t_m4;
MTLREC_INTERNAL __thread long t_icb_call;
MTLREC_INTERNAL __thread __unsafe_unretained NSMutableArray *t_icb_group;
MTLREC_INTERNAL __thread BOOL t_icb_pend;
MTLREC_INTERNAL __thread NSUInteger t_icb_cmd;
MTLREC_INTERNAL __thread long t_seq_out;
MTLREC_INTERNAL __thread uint64_t t_ind4;
MTLREC_INTERNAL __thread BOOL t_ind4_threads;

MTLREC_INTERNAL const void *kProv = &kProv;
MTLREC_INTERNAL const void *kState = &kState;
MTLREC_INTERNAL const void *kConst = &kConst;
MTLREC_INTERNAL const void *kTexIOSurfaceMeta = &kTexIOSurfaceMeta;

MTLREC_INTERNAL iosurf_plane_fn g_iosurf_plane_w;
MTLREC_INTERNAL iosurf_plane_fn g_iosurf_plane_h;
MTLREC_INTERNAL iosurf_plane_fn g_iosurf_plane_bpr;
static dispatch_once_t g_iosurf_once;
MTLREC_INTERNAL void iosurf_resolve_plane_fns(void) {
    dispatch_once(&g_iosurf_once, ^{
        g_iosurf_plane_w = (iosurf_plane_fn)dlsym(RTLD_DEFAULT, "IOSurfaceGetWidthOfPlane");
        g_iosurf_plane_h = (iosurf_plane_fn)dlsym(RTLD_DEFAULT, "IOSurfaceGetHeightOfPlane");
        g_iosurf_plane_bpr = (iosurf_plane_fn)dlsym(RTLD_DEFAULT, "IOSurfaceGetBytesPerRowOfPlane");
    });
}


MTLREC_INTERNAL void count(const char *sel) {
    if (t_ours) return;
    LOCK; [g_counts addObject:@(sel)]; UNLOCK;
    if (g_trace) fprintf(stderr, "[mtlrec] %s (depth %d)\n", sel, t_depth);
}

MTLREC_INTERNAL atomic_bool g_unsupported_any;
MTLREC_INTERNAL void note_unsupported(NSString *what) {
    LOCK;
    g_unsupported_any = true;
    if (![g_unsupported containsObject:what]) {
        [g_unsupported addObject:what];
        fprintf(stderr, "[mtlrec] unsupported Metal API used: %s\n", what.UTF8String);
    }
    UNLOCK;
}

// --------------------------------------------------------------------------- state objects
@implementation RecWeakBox @end

// Recorded command buffers with recorded work not done: a dispatch recorded or a commit begun,
// and the completion not handled yet (nor the command buffer freed uncommitted). The SIGTERM
// handler writes an exit line only when there are none (on_sigterm). nil, and a committed one
// freed unhandled (work the recorder cannot follow to its end), count for good.
MTLREC_INTERNAL atomic_long g_active_cbs;
static size_t g_m4_gsnaps_live;
MTLREC_INTERNAL void m4_gsnaps_mark_locked(RecCB *s) { if (!s->hasM4Gsnaps) { s->hasM4Gsnaps = YES; g_m4_gsnaps_live++; } }
MTLREC_INTERNAL void m4_gsnaps_clear_locked(RecCB *s) { if (s->hasM4Gsnaps) { s->hasM4Gsnaps = NO; if (g_m4_gsnaps_live > 0) g_m4_gsnaps_live--; } }
MTLREC_INTERNAL void cb_active(RecCB *s) {
    if (!s || !atomic_exchange(&s->active, YES)) atomic_fetch_add(&g_active_cbs, 1);
}
MTLREC_INTERNAL void cb_done(RecCB *s) {
    s->finished = YES;
    if (atomic_exchange(&s->active, NO)) atomic_fetch_sub(&g_active_cbs, 1);
}
@implementation RecCB
- (void)dealloc {             // never-committed command buffers
    release_touched(self);
    LOCK; m4_gsnaps_clear_locked(self); UNLOCK;
    drop_gpu_snaps(gsnaps);
    if (!committed && atomic_exchange(&active, NO)) atomic_fetch_sub(&g_active_cbs, 1);
}
@end

@implementation RecEnc
@end

// --------------------------------------------------------------------------- ordering trace
MTLREC_INTERNAL const void *kObjId = &kObjId;
MTLREC_INTERNAL long obj_uid(id o) {
    if (!o) return 0;
    LOCK;
    NSNumber *n = objc_getAssociatedObject(o, kObjId);
    if (!n) { n = @(++g_objid); objc_setAssociatedObject(o, kObjId, n, OBJC_ASSOCIATION_RETAIN); }
    UNLOCK;
    return n.longValue;
}
// One events.jsonl line; "n" is reserved atomically so guard-mode signal traps stay ordered
// chronologically between commit and completion/host_wait without taking locks in the handler.
MTLREC_INTERNAL void emit(NSDictionary *ev) {
    if (!g_events_on) return;
    if (g_guard) guard_drain_traps();
    NSMutableDictionary *d = [ev mutableCopy];
    LOCK;
    if (!g_events && atomic_load_explicit(&g_forked_closed, memory_order_acquire)) lazy_reopen_file_locked(&g_events);
    if (!g_events) { UNLOCK; return; }
    long n = atomic_fetch_add_explicit(&g_evn, 1, memory_order_acq_rel);
    d[@"n"] = @(n);
    write_line(&g_events, d);
    UNLOCK;
}

// --------------------------------------------------------------------------- Guard mode (MTLREC_GUARD=1)
// Opt-in live host-GPU race detector: on commit, CPU-visible buffers touched by the command buffer
// have their CPU pages protected with PROT_NONE; the first CPU access per page per flight traps
// into guard_handler (SIGBUS/SIGSEGV), restores PROT_READ|PROT_WRITE, records an async-signal-safe
// GuardTrap with an atomically reserved event `n`, and resumes execution. Traps are drained into
// events.jsonl outside the signal handler on emit(), completion, host_wait, and process exit.
#define GUARD_MAX_RANGES 4096
#define GUARD_MAX_PAGES  16384
#define GUARD_MAX_TRAPS  4096
#define GUARD_MAX_CBS    16

typedef struct {
    uintptr_t start, end;
    uintptr_t pstart, pend;
    uint64_t uid;
    long cb_id;
    int status;
    int active;
} GuardRange;

typedef struct {
    uintptr_t page;
    int refcount;
    int tripped;
    int orig_prot;
    int temp_unprot;
    uint64_t trip_epoch;
    uint64_t temp_epoch;
} GuardPage;

typedef struct { uintptr_t pstart, pend; uint64_t epoch; } GuardRecentRange;
typedef struct { uint64_t tid; uintptr_t last_pg; uint64_t last_epoch; int count; } GuardThreadRetry;

#define GUARD_MAX_THREADS 256
#define GUARD_RECENT_RANGES 4096

typedef struct {
    _Atomic uint64_t tid;
    _Atomic int depth;
} GuardSuppressSlot;

typedef struct {
    long n;
    uint64_t uid;
    uint64_t off;
    int write;
    uint64_t tid;
    int ncbs;
    long cbs[GUARD_MAX_CBS];
    int statuses[GUARD_MAX_CBS];
    _Atomic int ready;
} GuardTrap;

static atomic_flag g_guard_spin = ATOMIC_FLAG_INIT;
static GuardRange g_guard_ranges[GUARD_MAX_RANGES];
static int g_guard_nrange;
static GuardPage g_guard_pages[GUARD_MAX_PAGES];
static int g_guard_npages;
static GuardRecentRange g_guard_recent[GUARD_RECENT_RANGES];
static uint32_t g_guard_recent_pos;
static uint64_t g_guard_recent_epoch = 1;
static GuardThreadRetry g_guard_retries[GUARD_MAX_THREADS];
static uint32_t g_guard_retry_evict;
MTLREC_INTERNAL sigset_t g_fork_guard_mask;
MTLREC_INTERNAL BOOL g_fork_guard_locked;
static GuardTrap g_guard_traps[GUARD_MAX_TRAPS];
static _Atomic uint64_t g_guard_trap_w;
static _Atomic int g_guard_traps_dropped;
static _Atomic uint64_t g_guard_trap_r;
static struct sigaction g_old_sigbus, g_old_sigsegv;
static _Atomic uint64_t g_in_guard_tids[GUARD_MAX_THREADS];
static GuardSuppressSlot g_guard_suppress_slots[GUARD_MAX_THREADS];
static _Atomic int g_guard_suppress_active;
static _Atomic int g_guard_temp_unprot_cnt;

static inline uint64_t guard_self_tid(void) {
    uint64_t tid = 0;
    if (pthread_threadid_np(NULL, &tid) != 0 || tid == 0)
        tid = (uint64_t)(uintptr_t)pthread_self();
    return tid ? tid : 1;
}
static inline void guard_spin_lock(void) {
    while (atomic_flag_test_and_set_explicit(&g_guard_spin, memory_order_acquire)) {}
}
static inline void guard_spin_unlock(void) {
    atomic_flag_clear_explicit(&g_guard_spin, memory_order_release);
}
MTLREC_INTERNAL void guard_spin_lock_nosig(sigset_t *oldmask) {
    sigset_t block;
    sigemptyset(&block);
    sigaddset(&block, SIGBUS);
    sigaddset(&block, SIGSEGV);
    pthread_sigmask(SIG_BLOCK, &block, oldmask);
    guard_spin_lock();
}
MTLREC_INTERNAL void guard_spin_unlock_nosig(const sigset_t *oldmask) {
    guard_spin_unlock();
    pthread_sigmask(SIG_SETMASK, oldmask, NULL);
}
static inline int guard_enter_handler(uint64_t tid) {
    for (int i = 0; i < GUARD_MAX_THREADS; i++) {
        if (atomic_load_explicit(&g_in_guard_tids[i], memory_order_acquire) == tid) return -1;
    }
    for (int i = 0; i < GUARD_MAX_THREADS; i++) {
        uint64_t zero = 0;
        if (atomic_compare_exchange_strong_explicit(&g_in_guard_tids[i], &zero, tid,
                                                    memory_order_acq_rel, memory_order_relaxed)) {
            return i;
        }
    }
    return -1;
}
static inline void guard_leave_handler(int slot) {
    if (slot >= 0 && slot < GUARD_MAX_THREADS) {
        atomic_store_explicit(&g_in_guard_tids[slot], 0, memory_order_release);
    }
}
static inline BOOL guard_is_suppressed(uint64_t tid) {
    if (atomic_load_explicit(&g_guard_suppress_active, memory_order_acquire) <= 0) return NO;
    for (int i = 0; i < GUARD_MAX_THREADS; i++) {
        if (atomic_load_explicit(&g_guard_suppress_slots[i].tid, memory_order_acquire) == tid &&
            atomic_load_explicit(&g_guard_suppress_slots[i].depth, memory_order_acquire) > 0) {
            return YES;
        }
    }
    return NO;
}
static void guard_rearm_suppressed(void) {
    if (!g_guard) return;
    if (atomic_load_explicit(&g_guard_suppress_active, memory_order_acquire) > 0) return;
    if (atomic_load_explicit(&g_guard_temp_unprot_cnt, memory_order_acquire) <= 0) return;
    sigset_t oldmask;
    guard_spin_lock_nosig(&oldmask);
    if (atomic_load_explicit(&g_guard_suppress_active, memory_order_acquire) > 0) {
        guard_spin_unlock_nosig(&oldmask);
        return;
    }
    for (int i = 0; i < g_guard_npages; i++) {
        if (g_guard_pages[i].temp_unprot) {
            if (g_guard_pages[i].refcount > 0 && !g_guard_pages[i].tripped) {
                (void)mprotect((void *)g_guard_pages[i].page, g_pagesize, PROT_NONE);
            }
            g_guard_pages[i].temp_unprot = 0;
        }
    }
    atomic_store_explicit(&g_guard_temp_unprot_cnt, 0, memory_order_release);
    guard_spin_unlock_nosig(&oldmask);
}
MTLREC_INTERNAL int guard_suppress_push(void) {
    if (!g_guard) return -1;
    uint64_t tid = guard_self_tid();
    for (int i = 0; i < GUARD_MAX_THREADS; i++) {
        if (atomic_load_explicit(&g_guard_suppress_slots[i].tid, memory_order_acquire) == tid) {
            atomic_fetch_add_explicit(&g_guard_suppress_slots[i].depth, 1, memory_order_acq_rel);
            return i;
        }
    }
    for (int i = 0; i < GUARD_MAX_THREADS; i++) {
        uint64_t zero = 0;
        if (atomic_compare_exchange_strong_explicit(&g_guard_suppress_slots[i].tid, &zero, tid,
                                                    memory_order_acq_rel, memory_order_relaxed)) {
            atomic_store_explicit(&g_guard_suppress_slots[i].depth, 1, memory_order_release);
            atomic_fetch_add_explicit(&g_guard_suppress_active, 1, memory_order_acq_rel);
            return i;
        }
    }
    return -1;
}
MTLREC_INTERNAL void guard_suppress_pop(int slot) {
    if (slot < 0 || slot >= GUARD_MAX_THREADS) return;
    int prev = atomic_fetch_sub_explicit(&g_guard_suppress_slots[slot].depth, 1, memory_order_acq_rel);
    if (prev <= 1) {
        atomic_store_explicit(&g_guard_suppress_slots[slot].tid, 0, memory_order_release);
        if (atomic_fetch_sub_explicit(&g_guard_suppress_active, 1, memory_order_acq_rel) <= 1) {
            guard_rearm_suppressed();
        }
    }
}
static inline uint64_t guard_next_epoch_locked(void) {
    uint64_t ep = ++g_guard_recent_epoch;
    return ep ? ep : ++g_guard_recent_epoch;
}
static inline void guard_recent_record_range_locked(uintptr_t pstart, uintptr_t pend) {
    if (pstart >= pend) return;
    g_guard_recent[g_guard_recent_pos++ & (GUARD_RECENT_RANGES - 1)] = (GuardRecentRange){pstart, pend, guard_next_epoch_locked()};
}
static inline BOOL guard_thread_retry_ok_locked(uint64_t tid, uintptr_t pg, uint64_t ep) {
    int empty = -1;
    for (int i = 0; i < GUARD_MAX_THREADS; i++) {
        if (g_guard_retries[i].tid == tid) {
            if (g_guard_retries[i].last_pg == pg && g_guard_retries[i].last_epoch == ep)
                return g_guard_retries[i].count < 2 ? (++g_guard_retries[i].count, YES) : NO;
            g_guard_retries[i] = (GuardThreadRetry){tid, pg, ep, 1};
            return YES;
        }
        if (empty < 0 && g_guard_retries[i].tid == 0) empty = i;
    }
    int slot = (empty >= 0) ? empty : (int)(g_guard_retry_evict++ & (GUARD_MAX_THREADS - 1));
    g_guard_retries[slot] = (GuardThreadRetry){tid, pg, ep, 1};
    return YES;
}
static inline int guard_find_page_locked(uintptr_t p) {
    for (int j = 0; j < g_guard_npages; j++) if (g_guard_pages[j].page == p) return j;
    return -1;
}
static void guard_release_pages_locked(uintptr_t pstart, uintptr_t pend, int *fails, int *last_err) {
    BOOL any_unprot = NO;
    for (uintptr_t p = pstart; p < pend; p += g_pagesize) {
        int j = guard_find_page_locked(p);
        if (j < 0) continue;
        if (g_guard_pages[j].refcount > 0) g_guard_pages[j].refcount--;
        if (g_guard_pages[j].refcount == 0) {
            if (!g_guard_pages[j].tripped && mprotect((void *)p, g_pagesize, g_guard_pages[j].orig_prot) != 0 && fails) {
                (*fails)++;
                if (last_err) *last_err = errno;
            }
            any_unprot = YES;
            g_guard_pages[j] = g_guard_pages[--g_guard_npages];
        }
    }
    if (any_unprot) guard_recent_record_range_locked(pstart, pend);
}
static int vm_prot_to_posix(vm_prot_t vp) {
    int p = PROT_NONE;
    if (vp & VM_PROT_READ) p |= PROT_READ;
    if (vp & VM_PROT_WRITE) p |= PROT_WRITE;
    if (vp & VM_PROT_EXECUTE) p |= PROT_EXEC;
    return p;
}
static BOOL query_page_prot(uintptr_t page, int *out_prot) {
    mach_vm_address_t addr = (mach_vm_address_t)page;
    mach_vm_size_t size = 0;
    vm_region_basic_info_data_64_t info;
    mach_msg_type_number_t cnt = VM_REGION_BASIC_INFO_COUNT_64;
    mach_port_t obj = MACH_PORT_NULL;
    kern_return_t kr = mach_vm_region(mach_task_self(), &addr, &size,
                                      VM_REGION_BASIC_INFO_64,
                                      (vm_region_info_t)&info, &cnt, &obj);
    if (obj != MACH_PORT_NULL) mach_port_deallocate(mach_task_self(), obj);
    if (kr != KERN_SUCCESS || addr > (mach_vm_address_t)page) return NO;
    if (out_prot) *out_prot = vm_prot_to_posix(info.protection);
    return YES;
}
static void guard_chain_signal(int sig, siginfo_t *si, void *uap) {
    struct sigaction *old = (sig == SIGBUS) ? &g_old_sigbus : &g_old_sigsegv;
    if ((old->sa_flags & SA_SIGINFO) && old->sa_sigaction) {
        old->sa_sigaction(sig, si, uap);
        return;
    }
    if (old->sa_handler && old->sa_handler != SIG_DFL && old->sa_handler != SIG_IGN) {
        old->sa_handler(sig);
        return;
    }
    signal(sig, SIG_DFL);
    raise(sig);
}
static void guard_handler(int sig, siginfo_t *si, void *uap) {
    if (!g_guard || !si) {
        guard_chain_signal(sig, si, uap);
        return;
    }
    uint64_t tid = guard_self_tid();
    int in_slot = guard_enter_handler(tid);
    if (in_slot < 0) {
        guard_chain_signal(sig, si, uap);
        return;
    }
    uintptr_t addr = (uintptr_t)si->si_addr;
    uintptr_t pg = addr & ~(g_pagesize - 1);
    int is_write = 0;
#if defined(__aarch64__)
    if (uap) {
        ucontext_t *uc = (ucontext_t *)uap;
        uint32_t esr = uc->uc_mcontext ? uc->uc_mcontext->__es.__esr : 0;
        is_write = (esr & (1u << 6)) != 0;   // ARM64 ISS.WnR bit 6
    }
#endif
    guard_spin_lock();
    int pslot = -1;
    for (int i = 0; i < g_guard_npages; i++) {
        if (g_guard_pages[i].page == pg && g_guard_pages[i].refcount > 0) {
            pslot = i;
            break;
        }
    }
    if (pslot < 0) {
        BOOL recent = NO;
        uint32_t head = g_guard_recent_pos;
        for (uint32_t k = 0; k < GUARD_RECENT_RANGES; k++) {
            uint32_t idx = (head - 1u - k) & (GUARD_RECENT_RANGES - 1);
            if (g_guard_recent[idx].epoch == 0) continue;
            if (pg >= g_guard_recent[idx].pstart && pg < g_guard_recent[idx].pend) {
                recent = guard_thread_retry_ok_locked(tid, pg, g_guard_recent[idx].epoch);
                break;
            }
        }
        guard_spin_unlock();
        guard_leave_handler(in_slot);
        if (recent) return;
        guard_chain_signal(sig, si, uap);
        return;
    }
    int orig_prot = g_guard_pages[pslot].orig_prot;
    BOOL perm_ok = !(is_write && !(orig_prot & PROT_WRITE)) && (is_write || (orig_prot & PROT_READ));
    // Already tripped to orig_prot: allow bounded per-thread TLB-shootdown retries, chain real faults.
    if (g_guard_pages[pslot].tripped > 0) {
        BOOL retry_ok = perm_ok && guard_thread_retry_ok_locked(tid, pg, g_guard_pages[pslot].trip_epoch);
        guard_spin_unlock();
        guard_leave_handler(in_slot);
        if (retry_ok) return;
        guard_chain_signal(sig, si, uap);
        return;
    }
    if (mprotect((void *)pg, g_pagesize, orig_prot) != 0) {
        guard_spin_unlock();
        guard_leave_handler(in_slot);
        guard_chain_signal(sig, si, uap);
        return;
    }
    if (guard_is_suppressed(tid)) {
        if (!g_guard_pages[pslot].temp_unprot) {
            g_guard_pages[pslot].temp_unprot = 1;
            g_guard_pages[pslot].temp_epoch = guard_next_epoch_locked();
            atomic_fetch_add_explicit(&g_guard_temp_unprot_cnt, 1, memory_order_acq_rel);
        }
        BOOL retry_ok = perm_ok && guard_thread_retry_ok_locked(tid, pg, g_guard_pages[pslot].temp_epoch);
        guard_spin_unlock();
        guard_leave_handler(in_slot);
        if (retry_ok) return;
        guard_chain_signal(sig, si, uap);
        return;
    }
    g_guard_pages[pslot].tripped = 1;
    g_guard_pages[pslot].trip_epoch = guard_next_epoch_locked();
    g_guard_pages[pslot].temp_unprot = 0;
    {
        uint64_t seen_uids[16];
        int nseen = 0;
        for (int i = 0; i < g_guard_nrange; i++) {
            GuardRange *r = &g_guard_ranges[i];
            if (!r->active || addr < r->start || addr >= r->end) continue;
            int dup = 0;
            for (int k = 0; k < nseen; k++) if (seen_uids[k] == r->uid) { dup = 1; break; }
            if (dup) continue;
            if (nseen >= 16) {
                atomic_fetch_add_explicit(&g_guard_traps_dropped, 1, memory_order_relaxed);
                continue;
            }
            seen_uids[nseen++] = r->uid;
            uint64_t w = atomic_load_explicit(&g_guard_trap_w, memory_order_relaxed);
            uint64_t rd = atomic_load_explicit(&g_guard_trap_r, memory_order_acquire);
            if ((w - rd) < GUARD_MAX_TRAPS) {
                GuardTrap *tr = &g_guard_traps[w & (GUARD_MAX_TRAPS - 1)];
                tr->n = atomic_fetch_add_explicit(&g_evn, 1, memory_order_acq_rel);
                tr->uid = r->uid;
                tr->off = (uint64_t)(addr - r->start);
                tr->write = is_write;
                tr->tid = tid;
                int nc = 0;
                for (int j = 0; j < g_guard_nrange && nc < GUARD_MAX_CBS; j++) {
                    GuardRange *r2 = &g_guard_ranges[j];
                    if (!r2->active || r2->uid != r->uid || addr < r2->start || addr >= r2->end) continue;
                    int cb_dup = 0;
                    for (int c = 0; c < nc; c++) if (tr->cbs[c] == r2->cb_id) { cb_dup = 1; break; }
                    if (cb_dup) continue;
                    tr->cbs[nc] = r2->cb_id;
                    tr->statuses[nc] = r2->status;
                    nc++;
                }
                tr->ncbs = nc;
                atomic_store_explicit(&tr->ready, 1, memory_order_release);
                atomic_store_explicit(&g_guard_trap_w, w + 1, memory_order_release);
            } else {
                atomic_fetch_add_explicit(&g_guard_traps_dropped, 1, memory_order_relaxed);
            }
        }
    }
    guard_spin_unlock();
    guard_leave_handler(in_slot);
}
MTLREC_INTERNAL void guard_install(void) {
    long ps = sysconf(_SC_PAGESIZE);
    if (ps > 0) g_pagesize = (size_t)ps;
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = guard_handler;
    sigemptyset(&sa.sa_mask);
    sigaddset(&sa.sa_mask, SIGBUS);
    sigaddset(&sa.sa_mask, SIGSEGV);
    sa.sa_flags = SA_SIGINFO;
    sigaction(SIGBUS, &sa, &g_old_sigbus);
    sigaction(SIGSEGV, &sa, &g_old_sigsegv);
}
MTLREC_INTERNAL void guard_drain_traps(void) {
    if (!g_guard || !g_events_on) return;
    int dropped = atomic_exchange_explicit(&g_guard_traps_dropped, 0, memory_order_acq_rel);
    if (dropped > 0) {
        write_line(&g_meta, @{@"phase": @"note", @"what": @"write-failed",
                              @"file": @"events", @"why": @"guard trap ring overflow",
                              @"dropped": @(dropped)});
    }
    uint64_t w = atomic_load_explicit(&g_guard_trap_w, memory_order_acquire);
    uint64_t rd = atomic_load_explicit(&g_guard_trap_r, memory_order_acquire);
    if (rd >= w) return;
    LOCK;
    if (!g_events && atomic_load_explicit(&g_forked_closed, memory_order_acquire)) lazy_reopen_file_locked(&g_events);
    if (!g_events) { UNLOCK; return; }
    rd = atomic_load_explicit(&g_guard_trap_r, memory_order_acquire);
    w = atomic_load_explicit(&g_guard_trap_w, memory_order_acquire);
    while (rd < w) {
        GuardTrap *tr = &g_guard_traps[rd & (GUARD_MAX_TRAPS - 1)];
        if (!atomic_load_explicit(&tr->ready, memory_order_acquire)) break;
        NSMutableArray *cbs = [NSMutableArray arrayWithCapacity:(NSUInteger)tr->ncbs];
        for (int i = 0; i < tr->ncbs; i++)
            [cbs addObject:@[@(tr->cbs[i]), @(tr->statuses[i])]];
        NSDictionary *ev = @{
            @"ev": @"host_access",
            @"n": @(tr->n),
            @"uid": @(tr->uid),
            @"off": @(tr->off),
            @"write": @((BOOL)(tr->write != 0)),
            @"tid": @(tr->tid),
            @"cbs": cbs,
        };
        write_line(&g_events, ev);
        atomic_store_explicit(&tr->ready, 0, memory_order_release);
        rd++;
        atomic_store_explicit(&g_guard_trap_r, rd, memory_order_release);
    }
    UNLOCK;
}
MTLREC_INTERNAL void guard_protect_cb(RecCB *s) {
    if (!g_guard || !s) return;
    LOCK;
    NSArray *bufs = [s->guardBufs copy];
    [s->guardBufs removeAllObjects];
    long cbid = s->cbid;
    UNLOCK;
    if (!bufs.count) return;
    for (NSArray *pair in bufs) {
        id<MTLBuffer> b = ((RecWeakBox *)pair[0])->obj;
        if (!b) continue;
        uint64_t uid = [pair[1] unsignedLongLongValue];
        uintptr_t start = 0;
        size_t len = 0;
        @try {
            if (!cpu_visible(b)) continue;
            start = (uintptr_t)b.contents;
            len = (size_t)b.length;
        } @catch (NSException *ex) { continue; }
        if (!start || !len || !uid) continue;
        if (len > UINTPTR_MAX - start || start + len > UINTPTR_MAX - (g_pagesize - 1)) continue;
        uintptr_t pstart = start & ~(g_pagesize - 1);
        uintptr_t pend = (start + len + g_pagesize - 1) & ~(g_pagesize - 1);
        if ((pend - pstart) / g_pagesize > (size_t)GUARD_MAX_PAGES) continue;
        sigset_t oldmask;
        guard_spin_lock_nosig(&oldmask);
        int rslot = -1;
        for (int i = 0; i < g_guard_nrange; i++) {
            if (!g_guard_ranges[i].active) { rslot = i; break; }
        }
        if (rslot < 0 && g_guard_nrange < GUARD_MAX_RANGES) rslot = g_guard_nrange++;
        if (rslot >= 0) {
            int need_new = 0;
            for (uintptr_t p = pstart; p < pend; p += g_pagesize) if (guard_find_page_locked(p) < 0) need_new++;
            if (need_new <= GUARD_MAX_PAGES - g_guard_npages) {
                BOOL ok = YES;
                uintptr_t done_end = pstart;
                for (uintptr_t p = pstart; p < pend; p += g_pagesize) {
                    int pslot = guard_find_page_locked(p);
                    if (pslot < 0 && g_guard_npages < GUARD_MAX_PAGES) {
                        pslot = g_guard_npages++;
                        g_guard_pages[pslot] = (GuardPage){p, 0, 0, PROT_READ | PROT_WRITE, 0, 0, 0};
                    }
                    if (pslot < 0) { ok = NO; break; }
                    if (g_guard_pages[pslot].refcount == 0) {
                        int orig_prot = PROT_NONE;
                        if (!query_page_prot(p, &orig_prot) || orig_prot == PROT_NONE ||
                            mprotect((void *)p, g_pagesize, PROT_NONE) != 0) {
                            g_guard_pages[pslot] = g_guard_pages[--g_guard_npages];
                            ok = NO; break;
                        }
                        g_guard_pages[pslot].tripped = 0;
                        g_guard_pages[pslot].orig_prot = orig_prot;
                        g_guard_pages[pslot].temp_unprot = 0;
                    } else if (g_guard_pages[pslot].tripped > 0) {
                        if (mprotect((void *)p, g_pagesize, PROT_NONE) != 0) { ok = NO; break; }
                        g_guard_pages[pslot].tripped = 0;
                        g_guard_pages[pslot].temp_unprot = 0;
                    }
                    g_guard_pages[pslot].refcount++;
                    done_end = p + g_pagesize;
                }
                if (ok) g_guard_ranges[rslot] = (GuardRange){start, start + len, pstart, pend, uid, cbid, 2, 1};
                else guard_release_pages_locked(pstart, done_end, NULL, NULL);
            }
        }
        guard_spin_unlock_nosig(&oldmask);
    }
}
MTLREC_INTERNAL void guard_set_cb_status(long cbid, int status) {
    if (!g_guard || !cbid) return;
    sigset_t oldmask;
    guard_spin_lock_nosig(&oldmask);
    for (int i = 0; i < g_guard_nrange; i++) {
        if (g_guard_ranges[i].active && g_guard_ranges[i].cb_id == cbid && g_guard_ranges[i].status < status)
            g_guard_ranges[i].status = status;
    }
    guard_spin_unlock_nosig(&oldmask);
}
MTLREC_INTERNAL void guard_unprotect_cb(long cbid, int status) {
    if (!g_guard || !cbid) return;
    int mprot_fails = 0;
    int last_err = 0;
    sigset_t oldmask;
    guard_spin_lock_nosig(&oldmask);
    for (int i = 0; i < g_guard_nrange; i++) {
        GuardRange *r = &g_guard_ranges[i];
        if (!r->active || r->cb_id != cbid) continue;
        r->status = status;
        r->active = 0;
        guard_release_pages_locked(r->pstart, r->pend, &mprot_fails, &last_err);
    }
    guard_spin_unlock_nosig(&oldmask);
    if (mprot_fails > 0) {
        fprintf(stderr, "[mtlrec] guard_unprotect_cb: mprotect failed for %d page(s) (errno=%d)\n",
                mprot_fails, last_err);
        write_line(&g_meta, @{@"phase": @"note", @"what": @"guard-unprotect-failed",
                              @"pages": @(mprot_fails), @"errno": @(last_err)});
    }
    guard_drain_traps();
}
MTLREC_INTERNAL void guard_invalidate_uid(uint64_t uid) {
    if (!g_guard || !uid) return;
    sigset_t oldmask;
    guard_spin_lock_nosig(&oldmask);
    for (int i = 0; i < g_guard_nrange; i++) {
        GuardRange *r = &g_guard_ranges[i];
        if (!r->active || r->uid != uid) continue;
        r->active = 0;
        guard_release_pages_locked(r->pstart, r->pend, NULL, NULL);
    }
    guard_spin_unlock_nosig(&oldmask);
}
MTLREC_INTERNAL void guard_unprotect_all(void) {
    if (!g_guard) return;
    int mprot_fails = 0;
    int last_err = 0;
    sigset_t oldmask;
    guard_spin_lock_nosig(&oldmask);
    for (int i = 0; i < g_guard_nrange; i++) {
        if (g_guard_ranges[i].active) {
            guard_recent_record_range_locked(g_guard_ranges[i].pstart, g_guard_ranges[i].pend);
            g_guard_ranges[i].active = 0;
        }
    }
    g_guard_nrange = 0;
    for (int j = 0; j < g_guard_npages; j++) {
        if (g_guard_pages[j].refcount > 0) {
            if (!g_guard_pages[j].tripped &&
                mprotect((void *)g_guard_pages[j].page, g_pagesize, g_guard_pages[j].orig_prot) != 0) {
                mprot_fails++;
                last_err = errno;
            }
        }
    }
    g_guard_npages = 0;
    guard_spin_unlock_nosig(&oldmask);
    if (mprot_fails > 0) {
        fprintf(stderr, "[mtlrec] guard_unprotect_all: mprotect failed for %d page(s) (errno=%d)\n",
                mprot_fails, last_err);
    }
    guard_drain_traps();
}
MTLREC_INTERNAL void guard_reset_child(void) {
    BOOL was_guard = g_guard, was_locked = g_fork_guard_locked;
    g_fork_guard_locked = NO;
    if (was_guard) {
        for (int j = 0; j < g_guard_npages; j++)
            if (g_guard_pages[j].refcount > 0 && !g_guard_pages[j].tripped)
                (void)mprotect((void *)g_guard_pages[j].page, g_pagesize, g_guard_pages[j].orig_prot);
        sigaction(SIGBUS, &g_old_sigbus, NULL);
        sigaction(SIGSEGV, &g_old_sigsegv, NULL);
    }
    g_guard = NO;
    atomic_flag_clear_explicit(&g_guard_spin, memory_order_release);
    g_guard_nrange = g_guard_npages = 0;
    memset(g_guard_recent, 0, sizeof g_guard_recent);
    g_guard_recent_pos = 0; g_guard_recent_epoch = 1;
    memset(g_guard_retries, 0, sizeof g_guard_retries);
    g_guard_retry_evict = 0;
    for (int i = 0; i < GUARD_MAX_THREADS; i++) {
        atomic_store_explicit(&g_in_guard_tids[i], 0, memory_order_release);
        atomic_store_explicit(&g_guard_suppress_slots[i].tid, 0, memory_order_release);
        atomic_store_explicit(&g_guard_suppress_slots[i].depth, 0, memory_order_release);
    }
    atomic_store_explicit(&g_guard_suppress_active, 0, memory_order_release);
    atomic_store_explicit(&g_guard_temp_unprot_cnt, 0, memory_order_release);
    atomic_store_explicit(&g_guard_trap_w, 0, memory_order_release);
    atomic_store_explicit(&g_guard_traps_dropped, 0, memory_order_release);
    atomic_store_explicit(&g_guard_trap_r, 0, memory_order_release);
    if (was_locked) pthread_sigmask(SIG_SETMASK, &g_fork_guard_mask, NULL);
}

MTLREC_INTERNAL BOOL cpu_visible(id<MTLBuffer> b) {
    return b.storageMode != MTLStorageModePrivate && b.storageMode != MTLStorageModeMemoryless && b.contents != NULL;
}

// Memory bound or written in a command buffer that has not completed yet may be modified by
// GPU work that has not run yet: its encode-time contents are not what a later dispatch sees.
// Pending memory is kept by address range, not by MTLBuffer object, because buffers alias
// (two buffers at one offset of a placement heap, newBufferWithBytesNoCopy on the same pages):
// one entry per touched key (a buffer's pointer) with its GPU address range and, for CPU-visible
// storage, its CPU range [lo, hi), counted over the command buffers that touch it. Few entries
// are live at a time (the buffers of the command buffers in flight): a linear scan is enough.
MTLREC_INTERNAL Pending *g_pend;
MTLREC_INTERNAL size_t g_npend;
static size_t g_cappend;
MTLREC_INTERNAL BOOL g_pend_lost;
MTLREC_INTERNAL long g_opaque;


MTLREC_INTERNAL void mem_ranges(id<MTLBuffer> b, uint64_t r[4]) {
    r[0] = r[1] = r[2] = r[3] = 0;
    uint64_t len = b.length, ga = 0;
    @try { ga = b.gpuAddress; } @catch (NSException *e) {}
    if (ga) { r[0] = ga; r[1] = ga + len; }
    if (cpu_visible(b)) { r[2] = (uintptr_t)b.contents; r[3] = r[2] + len; }
}
MTLREC_INTERNAL BOOL overlaps(const uint64_t a[2], const uint64_t b[2]) { return a[0] < b[1] && b[0] < a[1]; }
static inline BOOL pend_same(const Pending *p, uint64_t key, const uint64_t r[4]) {
    return p->key == key && p->r[0] == r[0] && p->r[1] == r[1] && p->r[2] == r[2] && p->r[3] == r[3];
}
// Mark [key, ranges] pending for `cb` until it completes (release_touched). Callers pass the
// unique buffer uid (bit 63 = 0) or a raw host pointer key (bit 63 = 1, IO loads into memory),
// keyed by (key, r[0..3]) so pointer reuse or differing loadBytes sizes never discard a range.
MTLREC_INTERNAL void touch_mem(RecCB *cb, uint64_t key, const uint64_t r[4]) {
    if (!cb) return;
    PendingKey pk = {key, {r[0], r[1], r[2], r[3]}};
    NSData *dk = [NSData dataWithBytes:&pk length:sizeof pk];
    LOCK;
    if (!cb->released && ![cb->touched containsObject:dk]) {
        size_t i = 0;
        while (i < g_npend && !pend_same(&g_pend[i], key, r)) i++;
        if (i == g_npend) {
            if (g_npend == g_cappend) {
                size_t cap = g_cappend ? 2 * g_cappend : 256;
                Pending *p = realloc(g_pend, cap * sizeof *p);
                if (!p) { g_pend_lost = YES; UNLOCK; return; }
                g_pend = p;
                g_cappend = cap;
            }
            g_pend[g_npend] = (Pending){key, {r[0], r[1], r[2], r[3]}, 0};
            g_npend++;
        }
        [cb->touched addObject:dk];
        if (!(key & PEND_RAW_BIT) && key != 0) [cb->touchedUids addObject:@(key)];
        g_pend[i].n++;
    }
    if (g_m4_gsnaps_live > 0 && g_live_cbs) {
        for (RecCB *other in g_live_cbs) {
            if (!other->hasM4Gsnaps) continue;
            for (id gobj in other->gsnaps) {
                if (![gobj isKindOfClass:[NSMutableArray class]] || [(NSArray *)gobj count] < 9) continue;
                NSMutableArray *g = (NSMutableArray *)gobj;
                NSArray *ri = g[8];
                if (other == cb && cb->activeM4Eid && cb->activeM4Eid == [ri[0] longValue]) continue;
                uint64_t gg[2] = {[ri[1] unsignedLongLongValue], [ri[2] unsignedLongLongValue]};
                uint64_t cc[2] = {[ri[3] unsignedLongLongValue], [ri[4] unsignedLongLongValue]};
                if ((r[0] && gg[0] && overlaps(r, gg)) || (r[2] && cc[0] && overlaps(r + 2, cc))) g[5] = @[@(-1)];
            }
        }
    }
    UNLOCK;
}
@implementation RecWait @end
MTLREC_INTERNAL RecWait *make_wait(id ev, uint64_t val, RecCB *cb) {
    RecWait *w = [RecWait new]; w->ev = ev; w->val = val; w->cb = cb; w->hasCb = (cb != nil); return w;
}

static void touch_guard(RecCB *cb, id buf) {
    if (!g_guard || t_ours || cb->isIO || ![buf conformsToProtocol:@protocol(MTLBuffer)] || !cpu_visible(buf)) return;
    uint64_t uid = 0;
    if (!guard_buf_info(buf, &uid) || !uid) return;
    LOCK;
    if (!cb->released) {
        BOOL seen = NO;
        for (NSArray *a in cb->guardBufs) if (((RecWeakBox *)a[0])->obj == buf) { seen = YES; break; }
        if (!seen) [cb->guardBufs addObject:@[wbox(buf), @(uid)]];
    }
    UNLOCK;
}
MTLREC_INTERNAL void touch(RecCB *cb, id buf) {
    if (!cb || !buf) return;
    uint64_t r[4];
    mem_ranges(buf, r);
    touch_mem(cb, buf_pend_key(buf), r);
    touch_guard(cb, buf);
}
MTLREC_INTERNAL void touch_read(RecCB *cb, id buf) {
    if (!cb || !buf) return;
    uint64_t key = buf_pend_key(buf);
    if (!(key & PEND_RAW_BIT) && key != 0) {
        LOCK; if (!cb->released) [cb->touchedUids addObject:@(key)]; UNLOCK;
    }
    touch_guard(cb, buf);
}
MTLREC_INTERNAL void release_touched(RecCB *s) {
    NSMutableArray *droppedWaits = nil;
    LOCK;
    if (!s->released) {
        s->released = YES;
        if (s->opaque) g_opaque--;
        for (NSData *dk in s->touched) {
            if (dk.length != sizeof(PendingKey)) continue;
            PendingKey pk;
            memcpy(&pk, dk.bytes, sizeof pk);
            for (size_t i = 0; i < g_npend; i++)
                if (pend_same(&g_pend[i], pk.key, pk.r)) {
                    if (--g_pend[i].n == 0) g_pend[i] = g_pend[--g_npend];
                    break;
                }
        }
    }
    for (NSInteger i = (NSInteger)g_waits.count - 1; i >= 0; i--) {
        RecWait *w = g_waits[(NSUInteger)i];
        RecCB *wcb = w->cb;
        if (w->hasCb && (!wcb || wcb == s || wcb->released)) {
            if (!droppedWaits) droppedWaits = [NSMutableArray array];
            [droppedWaits addObject:w];
            [g_waits removeObjectAtIndex:(NSUInteger)i];
        }
    }
    UNLOCK;
    (void)droppedWaits; // released outside g_lock
}
// A command buffer that waits for an event (MLX: the GPU stream waits for a CPU-stream op,
// e.g. linalg on the CPU, through encodeWaitForEvent:value:) runs after work the recorder never
// sees, and so does everything queued behind it. Until the event reaches the value (a shared
// event: signaledValue) or that command buffer completed, encode-time bytes are not final.
MTLREC_INTERNAL BOOL waits_pending(void) {
    NSMutableArray *dropped = nil;
    LOCK;
    NSMutableArray *keep = [NSMutableArray array];
    BOOL pending = NO;
    for (RecWait *w in g_waits) {
        RecCB *wcb = w->cb;
        if ((w->hasCb && (!wcb || wcb->released)) ||
            ([w->ev respondsToSelector:@selector(signaledValue)] && [(id<MTLSharedEvent>)w->ev signaledValue] >= w->val)) {
            if (!dropped) dropped = [NSMutableArray array];
            [dropped addObject:w];
            continue;
        }
        [keep addObject:w];
        pending = YES;
    }
    [g_waits setArray:keep];
    UNLOCK;
    (void)dropped; // released outside g_lock
    return pending;
}
// enqueue reserves a command buffer's place in its queue; it runs before command buffers
// enqueued or committed after it, but the program may still be encoding it (ggml encodes the
// command buffers of a graph in parallel after enqueueing them in order). GPU work encoded
// into it later may write what a dispatch of a later command buffer reads: until it is
// committed, encode-time bytes are not final. An unknown queue (0) matches every queue.
MTLREC_INTERNAL BOOL enqueued_ahead(RecCB *cb) {
    if (!cb) return NO;
    BOOL ahead = NO;
    LOCK;
    for (RecCB *o in g_enq.allObjects)
        if (o != cb && (o->qid == cb->qid || !o->qid || !cb->qid) && (!cb->enq || o->enq < cb->enq)) {
            ahead = YES;
            break;
        }
    UNLOCK;
    return ahead;
}
MTLREC_INTERNAL BOOL is_dirty(id buf) {
    uint64_t r[4];
    mem_ranges(buf, r);
    uint64_t key = buf_pend_key_existing(buf);
    LOCK;
    BOOL d = g_pend_lost || g_opaque > (t_ignore_self_opaque ? 1 : 0);
    for (size_t i = 0; i < g_npend && !d; i++)
        d = (key != 0 && g_pend[i].key == key) || overlaps(g_pend[i].r, r) || overlaps(g_pend[i].r + 2, r + 2);
    UNLOCK;
    return d;
}
// Staging buffer pool for private/GPU snapshots: power-of-2 buckets [4 KiB .. 16 MiB],
// bounded at 64 MiB total. Uses its own lock so it never nests with g_lock or g_blob_lock.
#define STAGE_POOL_MIN_SHIFT 12          // 4 KiB
#define STAGE_POOL_MAX_SHIFT 24          // 16 MiB
#define STAGE_POOL_BUCKETS (STAGE_POOL_MAX_SHIFT - STAGE_POOL_MIN_SHIFT + 1)
#define STAGE_POOL_MAX_PER_BUCKET 8
#define STAGE_POOL_MAX_TOTAL (64ull << 20)
MTLREC_INTERNAL pthread_mutex_t g_stage_lock;
static id<MTLDevice> g_stage_dev;
static NSMutableArray *g_stage_buckets[STAGE_POOL_BUCKETS];
static unsigned long long g_stage_total;

static int stage_bucket_for(NSUInteger n, NSUInteger *out_sz) {
    NSUInteger sz = 1ul << STAGE_POOL_MIN_SHIFT;
    int idx = 0;
    while (sz < n && idx + 1 < STAGE_POOL_BUCKETS) { sz <<= 1; idx++; }
    if (sz < n) return -1;
    if (out_sz) *out_sz = sz;
    return idx;
}

MTLREC_INTERNAL id<MTLBuffer> stage_acquire(id<MTLDevice> dev, NSUInteger n) {
    if (!dev || !n) return nil;
    NSUInteger bsz = n;
    int idx = stage_bucket_for(n, &bsz);
    if (idx >= 0) {
        pthread_mutex_lock(&g_stage_lock);
        if (g_stage_dev == dev && g_stage_buckets[idx].count > 0) {
            id<MTLBuffer> buf = g_stage_buckets[idx].lastObject;
            [g_stage_buckets[idx] removeLastObject];
            g_stage_total -= bsz;
            pthread_mutex_unlock(&g_stage_lock);
            return buf;
        }
        pthread_mutex_unlock(&g_stage_lock);
        return [dev newBufferWithLength:bsz options:MTLResourceStorageModeShared];
    }
    return [dev newBufferWithLength:n options:MTLResourceStorageModeShared];
}

MTLREC_INTERNAL void stage_release(id<MTLBuffer> buf) {
    if (!buf) return;
    NSUInteger len = buf.length;
    if (len < (1ul << STAGE_POOL_MIN_SHIFT) || len > (1ul << STAGE_POOL_MAX_SHIFT)) return;
    if ((len & (len - 1)) != 0) return;
    int idx = stage_bucket_for(len, NULL);
    if (idx < 0) return;
    id<MTLDevice> dev = buf.device;
    pthread_mutex_lock(&g_stage_lock);
    if (!g_stage_dev) g_stage_dev = dev;
    if (g_stage_dev == dev && g_stage_total + len <= STAGE_POOL_MAX_TOTAL) {
        if (!g_stage_buckets[idx]) g_stage_buckets[idx] = [NSMutableArray array];
        if (g_stage_buckets[idx].count < STAGE_POOL_MAX_PER_BUCKET) {
            [g_stage_buckets[idx] addObject:buf];
            g_stage_total += len;
        }
    }
    pthread_mutex_unlock(&g_stage_lock);
}

// Copy a private buffer's bytes through a blit on our own queue (synchronously).  Only used
// when no incomplete command buffer touches the buffer, so its contents are final.
MTLREC_INTERNAL NSData *private_snapshot(id<MTLBuffer> b, NSUInteger off, NSUInteger len) {
    if (!b || !len) return [NSData data];
    BOOL prev_ours = t_ours; t_ours = YES; t_depth++;
    id<MTLBuffer> st = nil;
    NSData *out = nil;
    @try {
        id<MTLDevice> dev = b.device;
        if (!dev) return nil;
        LOCK; id<MTLCommandQueue> q = g_snapq_by_dev ? [g_snapq_by_dev objectForKey:dev] : nil; UNLOCK;
        if (!q) {
            id<MTLCommandQueue> nq = [dev newCommandQueue];
            if (!nq) return nil;
            LOCK;
            if (!g_snapq_by_dev)
                g_snapq_by_dev = [NSMapTable mapTableWithKeyOptions:NSPointerFunctionsWeakMemory | NSPointerFunctionsObjectPointerPersonality
                                                       valueOptions:NSPointerFunctionsStrongMemory];
            q = [g_snapq_by_dev objectForKey:dev] ?: ({ [g_snapq_by_dev setObject:nq forKey:dev]; nq; });
            UNLOCK;
        }
        st = stage_acquire(dev, len);
        id<MTLCommandBuffer> cb = st ? [q commandBuffer] : nil;
        id<MTLBlitCommandEncoder> be = [cb blitCommandEncoder];
        if (be) {
            [be copyFromBuffer:b sourceOffset:off toBuffer:st destinationOffset:0 size:len];
            [be endEncoding];
            [cb commit];
            [cb waitUntilCompleted];
            if (cb.status == MTLCommandBufferStatusCompleted && st.contents != NULL)
                out = [NSData dataWithBytes:st.contents length:len];
        }
    } @catch (NSException *ex) { out = nil; }
    @finally { if (st) stage_release(st); t_ours = prev_ours; t_depth--; }
    return out;
}

