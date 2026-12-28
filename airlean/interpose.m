// AIRLean dispatch recorder.
//
// Loaded with DYLD_INSERT_LIBRARIES into a process we start ourselves (MLX, PyTorch MPS, ...).
// Records every compute dispatch as one JSON line in the airlean.dispatch.Dispatch format.
//
// Environment:
//   MTLREC_OUT            output JSONL path (required; nothing is hooked without it)
//   MTLREC_SNAPSHOT=1     copy the visible bytes of every bound buffer at encode time; when
//                         the whole MTLBuffer fits the cap, also the bytes before the binding
//                         offset ("data_before"), which negative-stride kernels read
//   MTLREC_SNAPSHOT_MAX   per-buffer snapshot cap in bytes (default 64 MiB); a binding whose
//                         visible bytes exceed it gets a window [offset, offset + cap) only
//                         (len(data) < length)
//   MTLREC_SNAPSHOT_WINDOW=0  disable partial window snapshots when a binding exceeds
//                         MTLREC_SNAPSHOT_MAX (default: 1, snapshot [offset, offset + cap))
//   MTLREC_SNAPSHOT_PRIVATE=0  do not snapshot private-storage buffers (default: copied out
//                         through a blit on the recorder's own queue when final)
//   MTLREC_DEDUPE_N       snapshot each launch signature at most N times (default: unlimited);
//                         later launches are recorded without data, "skipped": "dedupe" (see
//                         dedupe_signature)
//   MTLREC_KEEP_KERNELS   comma-separated kernel names or glob patterns exempt from dedupe
//                         skipping
//   MTLREC_MAX_BYTES      stop snapshotting once the main JSONL and the blob store hold this
//                         many bytes on disk; later
//                         dispatches are still recorded, without data, "skipped": "budget"
//                         (default: unlimited; airlean/recorder.py passes 1 GiB)
//   MTLREC_GPU_SNAPSHOT   with MTLREC_SNAPSHOT=1: 1 (default) a binding whose encode-time bytes
//                         are not final is copied on the GPU right before its dispatch instead
//                         (see "GPU-side snapshots"); 2 also copy the bindings whose CPU snapshot
//                         is valid (a cross-check: both are written); 0 off
//   MTLREC_GPU_INFLIGHT   bytes of GPU-snapshot staging in flight at once (default: an eighth
//                         of the device's recommended working set, 1 to 4 GiB); a binding
//                         over it gets no GPU copy
//   MTLREC_GPU_ERROR_STATUS=1  request MTLCommandBufferErrorOptionEncoderExecutionStatus on
//                         command buffers and insert debug signposts for GPU fault attribution
//   MTLREC_AFTER=1        also snapshot bound buffers when the command buffer completes
//                         (written to $MTLREC_OUT.after.jsonl as {seq,index,data})
//   MTLREC_BLOB_FILE      path to a shared blob store reused across runs (default:
//                         $MTLREC_OUT.blobs)
//   MTLREC_BLOB_CODEC     blob compression codec: auto (default), zlib, shuffle4-zlib
//                         (or shuffle-zlib), shuffle2-zlib, or lz4
//   MTLREC_BLOB_LEVEL     zlib compression level 1..9 (default: 1; 6 for shuffle*-zlib)
//   MTLREC_LIBDIR         where metallibs loaded from memory (newLibraryWithData:) are saved
//                         (default: <dir of MTLREC_OUT>/libs)
//   MTLREC_TRACE=1        log every hooked call to stderr
//   MTLREC_CENSUS=1       count the program's calls of Metal methods the recorder does not
//                         hook; the exit meta line names them ("census", see "API census")
//   MTLREC_EVENTS=0       do not write the ordering trace $MTLREC_OUT.events.jsonl (default: on)
//   MTLREC_GUARD=1        install SIGBUS/SIGSEGV page-guard handlers to trap host accesses to
//                         GPU-in-flight shared buffers (requires MTLREC_EVENTS != 0)
//   MTLREC_ROTATE_SIGNAL=0  disable SIGUSR1 log rotation (default: enabled when SIGUSR1 is
//                         SIG_DFL)
//   MTLREC_CHILDREN       which child processes get the recorder: all (default), python (only
//                         executables whose name starts with "python"), none; the others are
//                         started without it and named by an "unrecorded-child" note, why
//                         "excluded" (see child_env)
//   MTLREC_TORCH_EXTENTS=1  (read by airlean/pyhook/sitecustomize.py, not here) the
//                         recorded Python process reports PyTorch storage extents through
//                         mtlrec_extent_push/pop/out (see "tensor extents" below)
// Side files: $MTLREC_OUT.meta.jsonl (one line per process at start and at exit: concrete
// classes, per-selector call counts, unsupported API use; the start line names the format,
// see MTLREC_FORMAT_VERSION, and the environment, see start_env; a "note" line {what:
// "write-failed", file, seq | n} for every line the recorder could not write (file "meta", no
// id: before the exit line, see g_meta_lost), which makes the analysis exit 3; a "library" line
// {path, size, mtime_ns, sha256} per metallib file loaded by path, see manifest_library; an
// "invalid" line {seq, buffer, why} for a snapshot found stale after its dispatch line was
// written, see recheck_snapshots). The start line requires "snapshot-validity": a reader that does not
// apply the invalid lines must refuse the recording; and "icb-range" (format 2.3): a reader that
// does not drop the indirect commands not known to have run must refuse it (see
// execute_icb_pending).
// $MTLREC_OUT.blobs: the blob store (format 2, see "blob store"): every snapshot and every
// source of 1 KiB or more, cut into 64 KiB chunks stored once per content id, compressed; lines
// name them by id ("blob": {id, start, len} on a binding, "source_blob" on a dispatch line).
// $MTLREC_OUT.gpu.jsonl: GPU-side snapshots {seq, buffer, start, len, blob, status[, unordered]},
// written when the command buffer completes; a binding they replace says "snap": "gpu" in its
// dispatch line (see "GPU-side snapshots"). A line with "icb_call" instead of seq is the copy of
// the range of an executeCommandsInBuffer call that the GPU wrote (see execute_icb_pending).
// A process image ends with an "exit" line (atexit, the _exit hook, or SIGTERM: "signal", see
// on_sigterm) or an "exec" line {path, dispatches} ("exec-failed" when the exec returns, and the exit line comes later); a
// "note" line {what: "unrecorded-child", path, why: protected|environment[, cmd, cmd_len]}
// names a child that runs without the recorder, and {what: "late-load"} a recorder loaded after
// the program started (see "process start, end, children"). The analysis exits 3 for each,
// except for a child left out on purpose by MTLREC_CHILDREN (why: excluded) and a shell whose
// command runs only programs without GPU work (see child_note).
// Every line of every file carries "pid" and "epoch": (pid, epoch) names one process image.
// The epoch is CLOCK_MONOTONIC_RAW in ns when the recorder started in that image: a program
// that execs itself keeps its pid but runs the constructor again (new epoch, counters from 0),
// and a fork child (pthread_atfork) gets a new epoch and continues its parent's counters. So
// seq, n and command buffer ids are unique per (pid, epoch), never per pid alone.
// $MTLREC_OUT.events.jsonl: the ordering trace read by the Lean hazard engine
// (`airlean-bin hazardextcmd` / `lean/AIRLean/`), one JSON object per
// host-side Metal call that orders GPU work, in call order ("n": counter per (pid, epoch)).
// Kinds ("ev"): cb (command buffer created: cb, q, unretained), enc (encoder created: enc, cb,
// kind compute|blit, concurrent), end (endEncoding), dispatch (seq of the dispatch line, enc,
// cb, bufs [[buffer_id, uid]...], pso {max_threads, exec_width, static_tg}; "icb_call": the
// executeCommandsInBuffer call of an indirect command, see execute_icb; "icb_pending" [i, i + 1]:
// a command not known to have run, see execute_icb_pending), barrier (enc,
// scope bitmask | resources [[buffer_id, uid]...]; "icb": command index for an indirect
// command's setBarrier, see execute_icb; "icb_pending" [lo, hi): the commands it stands for),
// fence_update / fence_wait (enc, fence),
// signal / wait (cb, event, value), blit (enc, op copy|fill, src/dst [[buffer_id, uid]],
// offsets, size), enqueue (cb: an explicit enqueue), commit (cb), complete (cb, status,
// domain, code, error: from a completion handler), host_wait (cb, status, optional via: waitUntilCompleted returned / the program saw a final
// status / a completion or feedback handler ran), host_event (event, value, optional via: the program saw a shared event's value or notification), host_signal
// (event, value: the program set a shared event's value, setSignaledValue:), buffer (buf,
// uid, len, storage, hazard tracked|untracked, heap), mtl4 (q: a Metal 4 queue was created;
// its work has no other events, see "Metal 4"). Buffer "uid"s distinguish MTLBuffers that
// reuse an address; fence / event ids are per-object serials.
//
// Hooks are installed per concrete class with class_replaceMethod; each installed IMP is a
// block that captures the class's original IMP.  Classes are discovered by creating dummy
// objects in the constructor and lazily whenever a hooked factory returns an object of a
// class we have not hooked yet.  Object-returning hooks use void* so ARC never changes the
// ownership of +1 ("new...") results; a per-thread depth counter makes nested calls (one
// Metal API implemented on top of another, debug-layer wrappers) pass through unrecorded.

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#import <IOSurface/IOSurface.h>
#import <objc/runtime.h>
#import <objc/message.h>
#import <CommonCrypto/CommonDigest.h>
#include <compression.h>
#include <zlib.h>
#include <pthread.h>
#include <signal.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <fnmatch.h>
#include <unistd.h>
#include <stdatomic.h>
#include <os/lock.h>
#include <dlfcn.h>
#include <spawn.h>
#include <crt_externs.h>
#include <sys/sysctl.h>
#include <sys/mman.h>
#include <sys/ucontext.h>
#include <mach-o/dyld.h>
#include <mach-o/fat.h>
#include <mach-o/getsect.h>
#include <mach/mach.h>
#include <mach/mach_vm.h>
#include <arpa/inet.h>

#define MAXB 32

// Recording format written here (lean/AIRLean/Rec/Recording.lean reads it; its FORMAT_VERSION must be the
// same): in the meta start line, and its major as "fmt" on every
// dispatch line, because a dispatch file can travel without its meta file.
#define MTLREC_FORMAT "airlean-recording"
#define MTLREC_FORMAT_VERSION "2.5"

static pthread_mutex_t g_lock;
static pthread_mutex_t g_hook_lock;   // serializes class hook & census installation (above g_commit_lock)
static pthread_mutex_t g_cb_init_lock;
static pthread_cond_t g_cb_init_cond = PTHREAD_COND_INITIALIZER;
static pthread_mutex_t g_commit_lock = PTHREAD_MUTEX_INITIALIZER;
static atomic_int g_rotate_inflight;  // in-flight rotate_from_signal() calls (drained in at_exit)
static FILE *g_out, *g_after, *g_meta, *g_events, *g_gpu, *g_blobs;
static atomic_bool g_recording;       // true after mtlrec_init opens g_out (read locklessly)
static atomic_bool g_forked_closed;   // fork_child closed fds async-signal-safely; reopen lazily if needed
static BOOL g_meta_on, g_events_on, g_gpu_on, g_blobs_on; // immutable feature flags set once in mtlrec_init
static _Atomic(char *) g_out_path;    // MTLREC_OUT, to reopen the files in a fork child
static _Atomic pid_t g_pid;           // this process, and the epoch of its image (see above)
static _Atomic unsigned long long g_epoch;
static _Atomic long g_evn;            // events.jsonl line counter (atomic for signal-safe guard traps)
static long g_objid;                  // serials of queues, encoders, fences, events, buffers
static BOOL g_snapshot, g_after_on, g_trace, g_encoder_status, g_guard;
static size_t g_pagesize = 16384;
static unsigned long long g_snap_max = 64ull << 20;
static BOOL g_snap_window = YES;      // over the cap, snapshot [offset, offset + cap) (MTLREC_SNAPSHOT_WINDOW=0: nothing)
static unsigned long long g_max_bytes; // MTLREC_MAX_BYTES: snapshot budget, bytes of the JSONL and blob store (0: none)
static _Atomic unsigned long long g_out_bytes;  // bytes written to g_out and g_blobs so far
static _Atomic unsigned long long g_budget_reserved; // estimated bytes reserved by in-flight dispatches
static long g_dedupe_n;               // MTLREC_DEDUPE_N: snapshot a launch signature at most N times
static NSCountedSet *g_sigs;          // launch signature -> times seen
static NSMutableSet *g_keepsigs;      // signatures never skipped (dedupe_signature)
static NSMutableSet *g_keep_kernels;  // exact kernel names never deduped (MTLREC_KEEP_KERNELS)
static NSMutableArray<NSString *> *g_keep_patterns; // wildcard patterns (*gather*, ...) from MTLREC_KEEP_KERNELS
static __thread BOOL t_nosnap;        // skip snapshots for the dispatch being recorded
static __thread BOOL t_waitpend;      // an encoded event wait is unsatisfied: snapshots not final
static __thread BOOL t_ignore_self_opaque; // first clean draw of a render encoder ignores its own opaque count
static NSMutableArray *g_waits;       // RecWait: encodeWaitForEvent:value: / waitForEvent:value: calls
static NSString *g_libdir;
static _Atomic long g_seq, g_cbid;
static _Atomic unsigned long long g_present_epoch;
static NSHashTable *g_enq;            // RecCBs enqueued explicitly and not yet committed (weak)
static NSHashTable *g_live_cbs;       // every RecCB alive (weak), see buffer_released, recheck_snapshots
static NSHashTable *g_rsets;          // every live RecRSet (weak), see residency
static long g_enqn;                   // enqueue and commit counter (RecCB enq, pos)
static BOOL g_snap_private;           // snapshot private buffers through a blit (MTLREC_SNAPSHOT_PRIVATE)
static NSMapTable *g_snapq_by_dev;    // per-device queue for private-buffer snapshots
static NSCountedSet *g_counts;        // selector -> calls
static NSMutableSet *g_hooked;        // "category:Class"
static NSMutableSet *g_ourImps;       // NSValue(IMP) of installed hooks
static NSMutableDictionary *g_classes; // category -> [class names]
static NSMutableArray *g_unsupported; // notes
static __thread int t_depth;
static int g_gpu_snap;                // MTLREC_GPU_SNAPSHOT: 0 off, 1 bindings not final at encode, 2 all
static unsigned long long g_gpu_inflight;  // bytes of GPU-snapshot staging buffers not yet released
static unsigned long long g_gpu_inflight_max;  // MTLREC_GPU_INFLIGHT, else inflight_cap()
static __thread __unsafe_unretained id t_enc;   // compute encoder of the direct dispatch being recorded
static __thread __unsafe_unretained NSMutableArray *t_copies;  // its planned GPU snapshots:
                                      // @[buffer, start, length] (owned by record_dispatch)
static __thread BOOL t_ours;          // the recorder's own Metal calls: not counted
static __thread __unsafe_unretained id t_ind;   // indirect-argument buffer of the dispatch being recorded
static __thread NSUInteger t_ind_off;            // when its arguments are not final (indirect_args)
static __thread __unsafe_unretained NSString *t_m4;  // recording a Metal 4 dispatch: its origin words (see "Metal 4")
static __thread long t_icb_call;                 // recording an ICB command: its execute call (execute_icb)
static __thread __unsafe_unretained NSMutableArray *t_icb_group;  // and the seqs its GPU snapshots run unordered with
static __thread BOOL t_icb_pend;                 // ... a command of a call whose range the GPU writes (execute_icb_pending)
static __thread NSUInteger t_icb_cmd;            // ... and its index
static __thread long t_seq_out;                  // the seq record_dispatch_state gave its dispatch
static __thread uint64_t t_ind4;                 // Metal 4 indirect arguments not final at encode: their GPU address
static __thread BOOL t_ind4_threads;             // ... dispatchThreadsWithIndirectBuffer: (24 bytes, else 12)

static const void *kProv = &kProv;     // associated provenance dict (library/function/pipeline)
static const void *kState = &kState;   // associated RecEnc / RecCB
static const void *kConst = &kConst;   // associated constant values dict on MTLFunctionConstantValues
static const void *kTexIOSurfaceMeta = &kTexIOSurfaceMeta; // associated IOSurface plane geometry dict

typedef size_t (*iosurf_plane_fn)(IOSurfaceRef, size_t);
static iosurf_plane_fn g_iosurf_plane_w, g_iosurf_plane_h, g_iosurf_plane_bpr;
static dispatch_once_t g_iosurf_once;
static void iosurf_resolve_plane_fns(void) {
    dispatch_once(&g_iosurf_once, ^{
        g_iosurf_plane_w = (iosurf_plane_fn)dlsym(RTLD_DEFAULT, "IOSurfaceGetWidthOfPlane");
        g_iosurf_plane_h = (iosurf_plane_fn)dlsym(RTLD_DEFAULT, "IOSurfaceGetHeightOfPlane");
        g_iosurf_plane_bpr = (iosurf_plane_fn)dlsym(RTLD_DEFAULT, "IOSurfaceGetBytesPerRowOfPlane");
    });
}

#define LOCK pthread_mutex_lock(&g_lock)
#define UNLOCK pthread_mutex_unlock(&g_lock)

static void count(const char *sel) {
    if (t_ours) return;
    LOCK; [g_counts addObject:@(sel)]; UNLOCK;
    if (g_trace) fprintf(stderr, "[mtlrec] %s (depth %d)\n", sel, t_depth);
}

static atomic_bool g_unsupported_any; // g_unsupported is not empty (read by on_sigterm)
static void note_unsupported(NSString *what) {
    LOCK;
    g_unsupported_any = true;
    if (![g_unsupported containsObject:what]) {
        [g_unsupported addObject:what];
        fprintf(stderr, "[mtlrec] unsupported Metal API used: %s\n", what.UTF8String);
    }
    UNLOCK;
}

// --------------------------------------------------------------------------- state objects
@interface RecWeakBox : NSObject { @public __weak id obj; } @end
@implementation RecWeakBox @end
static inline RecWeakBox *wbox(id o) { RecWeakBox *b = [RecWeakBox new]; b->obj = o; return b; }

@interface RecCB : NSObject {
@public
    long cbid;
    long qid;                  // queue serial (0: unknown)
    long enq;                  // order of an explicit enqueue (0: not enqueued)
    long pos;                  // its place in queue order: enq, else its commit's (0: neither yet)
    NSMutableSet *touched;     // NSData(PendingKey) bound/written earlier in this CB
    NSMutableSet *touchedUids; // NSNumber(buffer uid) bound/written earlier in this CB (buffer_released)
    NSMutableArray *afters;    // @[seq, index, buffer, offset, staging buffer | NSNull]
    NSMutableArray *checks;    // @[seq, buffer, start, length, hash] of valid CPU/private snapshots
    NSMutableArray *icbChecks; // @[icb, @(gen), @[seq, ...]] of recorded ICB dispatches
    NSMutableArray *guardBufs; // @[buffer, @(uid)] CPU-visible buffers protected on commit (MTLREC_GUARD=1)
    NSMutableArray *gsnaps;    // @[seq | NSNull, buffer id, start, staging, length, group | NSNull, line fields
                               // | NSNull, objects kept alive | NSNull]: GPU copies (write_gpu_snaps)
    _Atomic BOOL committed;
    BOOL released;             // touched entries removed from the pending memory
    _Atomic BOOL hostSaw;      // a host_wait event was written for this command buffer
    BOOL opaque;               // it has an encoder whose writes the recorder does not follow
    __weak id obj;             // the command buffer (its live status, see buffer_released)
    __weak id queueObj;        // parent MTLCommandQueue for Metal 3 CBs (residency sets)
    NSHashTable *rsets;        // weak RecRSet instances attached via useResidencySet(s):
    NSMutableArray *noneSeqs;  // seqs of dispatches on this CB that had a "resident": "none" resource
    _Atomic BOOL finished;     // our completion handler has returned (at_exit waits for it)
    _Atomic BOOL active;       // counted in g_active_cbs
    BOOL isMtl4;               // MTL4CommandBuffer (no -status selector; tracked via finished/committed)
    BOOL isIO;                 // MTLIOCommandBuffer (MTLIOStatus != MTLCommandBufferStatus)
    long ioEncId;              // synthetic blit encoder id for MTLIOCommandBuffer writes
    BOOL ioEncEnded;           // synthetic encoder end emitted on commit
    long allocUid;             // backing MTL4CommandAllocator uid (0: none/Metal 3)
    BOOL ready;                // kState initialization (handlers installed) complete
    id doneEv;                 // Metal 4 trailing completion MTLSharedEvent (live status check)
    uint64_t doneVal;          // Metal 4 trailing completion signal value
    long activeM4Eid;          // currently open Metal 4 compute encoder id (0: none)
    BOOL hasM4Gsnaps;          // has Metal 4 gsnaps entries tracked by g_m4_gsnaps_live
}
@end
// Recorded command buffers with recorded work not done: a dispatch recorded or a commit begun,
// and the completion not handled yet (nor the command buffer freed uncommitted). The SIGTERM
// handler writes an exit line only when there are none (on_sigterm). nil, and a committed one
// freed unhandled (work the recorder cannot follow to its end), count for good.
static atomic_long g_active_cbs;
static size_t g_m4_gsnaps_live;
static inline void __attribute__((unused)) m4_gsnaps_mark_locked(RecCB *s) { if (!s->hasM4Gsnaps) { s->hasM4Gsnaps = YES; g_m4_gsnaps_live++; } }
static inline void m4_gsnaps_clear_locked(RecCB *s) { if (s->hasM4Gsnaps) { s->hasM4Gsnaps = NO; if (g_m4_gsnaps_live > 0) g_m4_gsnaps_live--; } }
static void cb_active(RecCB *s) {
    if (!s || !atomic_exchange(&s->active, YES)) atomic_fetch_add(&g_active_cbs, 1);
}
static void cb_done(RecCB *s) {
    s->finished = YES;
    if (atomic_exchange(&s->active, NO)) atomic_fetch_sub(&g_active_cbs, 1);
}
static void release_touched(RecCB *s);
static void drop_gpu_snaps(NSArray *gs);
@implementation RecCB
- (void)dealloc {             // never-committed command buffers
    release_touched(self);
    LOCK; m4_gsnaps_clear_locked(self); UNLOCK;
    drop_gpu_snaps(gsnaps);
    if (!committed && atomic_exchange(&active, NO)) atomic_fetch_sub(&g_active_cbs, 1);
}
@end

#define NOSTRIDE NSUIntegerMax
@interface RecEnc : NSObject {
@public
    id pso;
    __weak id bufs[MAXB];      // weak: the recorder must not keep a freed buffer alive
    uint64_t buf_uids[MAXB];   // recorded buffer uid even if the weak ref later becomes nil
    NSUInteger offs[MAXB];
    NSUInteger strides[MAXB];  // attributeStride of setBuffer / setBytes (NOSTRIDE: none)
    NSData *__strong bytes[MAXB];
    BOOL nilset[MAXB];         // setBuffer:nil at this index: the kernel sees a null pointer
    BOOL concurrent;           // MTLDispatchTypeConcurrent
    NSMutableArray *group;     // concurrent: seqs of the dispatches since the last buffer barrier
                               // (-1: a command the recorder did not see), see write_gpu_snaps
    NSUInteger tgmem[MAXB];
    BOOL tgset[MAXB];
    BOOL textures;
    NSMutableDictionary *texs; // NSNumber(index) -> bound texture (texture_dict), see "textures"
    NSMapTable *texBufs;       // NSNumber(index) -> weak backing id<MTLBuffer> of buffer-backed texture
    NSMapTable *texObjs;       // NSNumber(index) -> weak root id<MTLTexture> of non-buffer-backed texture
    NSMutableIndexSet *samplers;  // indices of bound sampler states
    BOOL heaps;
    BOOL tables;               // visible function tables: calls the replay cannot rebuild
    NSMutableIndexSet *rtSlots; // buffer indices holding intersection function tables / accel structs
    NSMutableIndexSet *rtIftSlots; // buffer indices holding non-nil intersection function tables
    NSMutableDictionary *rtAccels; // NSNumber(index) -> captured acceleration structure descriptor
    BOOL rtIft;                // non-nil intersection function table bound on this encoder
    BOOL stageIn;              // setStageInRegion: called on this encoder
    NSHashTable *used;         // weak pointer-identity set of resources from useResource(s):usage:
    NSMutableDictionary *usedUsage; // buf_id(r) -> @(combined MTLResourceUsage)
    NSHashTable *usedHeaps;    // weak pointer-identity set of heaps from useHeap(s):
    NSHashTable *everBound;    // every buffer bound on it at an index so far (weak)
    NSMutableArray *noneSeqs;  // seqs of its dispatches that reach a resource not made resident
    RecCB *cb;
    long eid;                  // encoder serial (events.jsonl)
    BOOL mtl4;                 // a Metal 4 encoder: none of its work is in events.jsonl
    NSUInteger m4stages;       // Metal 4: stages encoded since the last visibility barrier (mtl4_barrier)
    NSSet *m4prior;            // Metal 4: what earlier encoders of its command buffer touched (mtl4_outside)
    os_unfair_lock busy_lock;  // held by the thread inside one of its hooked methods (enc_busy_in)
    _Atomic uint64_t busy;     // the last thread that took it
    _Atomic(const char *) busy_sel;
    BOOL raced;                // a "concurrent" event was written for it
}
@end
@implementation RecEnc
@end

// --------------------------------------------------------------------------- ordering trace
static const void *kObjId = &kObjId;   // associated serial (NSNumber) on queues, fences, events
static long obj_uid(id o) {
    if (!o) return 0;
    LOCK;
    NSNumber *n = objc_getAssociatedObject(o, kObjId);
    if (!n) { n = @(++g_objid); objc_setAssociatedObject(o, kObjId, n, OBJC_ASSOCIATION_RETAIN); }
    UNLOCK;
    return n.longValue;
}
static BOOL write_line(FILE **fp, NSDictionary *obj);
static void lazy_reopen_file_locked(FILE **fp);
static void guard_drain_traps(void);
// One events.jsonl line; "n" is reserved atomically so guard-mode signal traps stay ordered
// chronologically between commit and completion/host_wait without taking locks in the handler.
static void emit(NSDictionary *ev) {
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
static sigset_t g_fork_guard_mask;
static BOOL g_fork_guard_locked;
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
static inline void guard_spin_lock_nosig(sigset_t *oldmask) {
    sigset_t block;
    sigemptyset(&block);
    sigaddset(&block, SIGBUS);
    sigaddset(&block, SIGSEGV);
    pthread_sigmask(SIG_BLOCK, &block, oldmask);
    guard_spin_lock();
}
static inline void guard_spin_unlock_nosig(const sigset_t *oldmask) {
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
static int guard_suppress_push(void) {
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
static void guard_suppress_pop(int slot) {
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
static void guard_install(void) {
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
static void guard_drain_traps(void) {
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
static BOOL cpu_visible(id<MTLBuffer> b);
static void guard_protect_cb(RecCB *s) {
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
static void guard_set_cb_status(long cbid, int status) {
    if (!g_guard || !cbid) return;
    sigset_t oldmask;
    guard_spin_lock_nosig(&oldmask);
    for (int i = 0; i < g_guard_nrange; i++) {
        if (g_guard_ranges[i].active && g_guard_ranges[i].cb_id == cbid && g_guard_ranges[i].status < status)
            g_guard_ranges[i].status = status;
    }
    guard_spin_unlock_nosig(&oldmask);
}
static void guard_unprotect_cb(long cbid, int status) {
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
static void guard_invalidate_uid(uint64_t uid) {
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
static void guard_unprotect_all(void) {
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
static void guard_reset_child(void) {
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

static BOOL cpu_visible(id<MTLBuffer> b) {
    return b.storageMode != MTLStorageModePrivate && b.storageMode != MTLStorageModeMemoryless && b.contents != NULL;
}

// Memory bound or written in a command buffer that has not completed yet may be modified by
// GPU work that has not run yet: its encode-time contents are not what a later dispatch sees.
// Pending memory is kept by address range, not by MTLBuffer object, because buffers alias
// (two buffers at one offset of a placement heap, newBufferWithBytesNoCopy on the same pages):
// one entry per touched key (a buffer's pointer) with its GPU address range and, for CPU-visible
// storage, its CPU range [lo, hi), counted over the command buffers that touch it. Few entries
// are live at a time (the buffers of the command buffers in flight): a linear scan is enough.
#define PEND_RAW_BIT (1ull << 63)
typedef struct { uint64_t key; uint64_t r[4]; } PendingKey;          // no padding: 40 bytes
typedef struct { uint64_t key; uint64_t r[4]; long n; } Pending;     // r: gpu lo, hi, cpu lo, hi
static Pending *g_pend;
static size_t g_npend, g_cappend;
static BOOL g_pend_lost;              // out of memory for the table: everything is pending
static long g_opaque;                 // command buffers not done with an opaque_encoder: as lost

static uint64_t buf_pend_key(id buf);
static uint64_t buf_pend_key_existing(id buf);

static void mem_ranges(id<MTLBuffer> b, uint64_t r[4]) {
    r[0] = r[1] = r[2] = r[3] = 0;
    uint64_t len = b.length, ga = 0;
    @try { ga = b.gpuAddress; } @catch (NSException *e) {}
    if (ga) { r[0] = ga; r[1] = ga + len; }
    if (cpu_visible(b)) { r[2] = (uintptr_t)b.contents; r[3] = r[2] + len; }
}
static BOOL overlaps(const uint64_t a[2], const uint64_t b[2]) { return a[0] < b[1] && b[0] < a[1]; }
static inline BOOL pend_same(const Pending *p, uint64_t key, const uint64_t r[4]) {
    return p->key == key && p->r[0] == r[0] && p->r[1] == r[1] && p->r[2] == r[2] && p->r[3] == r[3];
}
// Mark [key, ranges] pending for `cb` until it completes (release_touched). Callers pass the
// unique buffer uid (bit 63 = 0) or a raw host pointer key (bit 63 = 1, IO loads into memory),
// keyed by (key, r[0..3]) so pointer reuse or differing loadBytes sizes never discard a range.
static void touch_mem(RecCB *cb, uint64_t key, const uint64_t r[4]) {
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
@interface RecWait : NSObject { @public id ev; uint64_t val; __weak RecCB *cb; BOOL hasCb; } @end
@implementation RecWait @end
static RecWait *make_wait(id ev, uint64_t val, RecCB *cb) {
    RecWait *w = [RecWait new]; w->ev = ev; w->val = val; w->cb = cb; w->hasCb = (cb != nil); return w;
}

static BOOL guard_buf_info(id buf, uint64_t *outUid);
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
static void touch(RecCB *cb, id buf) {
    if (!cb || !buf) return;
    uint64_t r[4];
    mem_ranges(buf, r);
    touch_mem(cb, buf_pend_key(buf), r);
    touch_guard(cb, buf);
}
static void touch_read(RecCB *cb, id buf) {
    if (!cb || !buf) return;
    uint64_t key = buf_pend_key(buf);
    if (!(key & PEND_RAW_BIT) && key != 0) {
        LOCK; if (!cb->released) [cb->touchedUids addObject:@(key)]; UNLOCK;
    }
    touch_guard(cb, buf);
}
static void release_touched(RecCB *s) {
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
static BOOL waits_pending(void) {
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
static BOOL enqueued_ahead(RecCB *cb) {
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
static BOOL is_dirty(id buf) {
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
static pthread_mutex_t g_stage_lock;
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

static id<MTLBuffer> stage_acquire(id<MTLDevice> dev, NSUInteger n) {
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

static void stage_release(id<MTLBuffer> buf) {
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
static NSData *private_snapshot(id<MTLBuffer> b, NSUInteger off, NSUInteger len) {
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

// --------------------------------------------------------------------------- output
// Nothing here may throw into the host program or leave a partial line. A line that cannot be
// serialised or written is dropped and a meta "note" line names it (seq of a dispatch or an
// after-snapshot, n of an event); the analysis then reports the run as not trustworthy.

// Append bytes to `f` while the caller holds flock(fileno(f), LOCK_EX). When `line` is YES and a
// crashed prior writer left a torn non-newline-terminated line at EOF, truncate back to the last
// complete '\n' so this line is never fused onto it. A failed write is cut off again so the file
// stays well-formed. Returns 0 or the errno of the failure.
static atomic_bool g_meta_lost;

static int flock_retry(int fd, int op) { int r; do { r = flock(fd, op); } while (r < 0 && errno == EINTR); return r; }

static ssize_t pread_full(int fd, void *buf, size_t n, off_t off) {
    size_t done = 0;
    while (done < n) {
        ssize_t r = pread(fd, (uint8_t *)buf + done, n - done, off + (off_t)done);
        if (r < 0) { if (errno == EINTR) continue; return -1; }
        if (r == 0) break;
        done += (size_t)r;
    }
    return (ssize_t)done;
}

static int truncate_torn_line(int fd, off_t *io_end, BOOL is_meta, BOOL strict) {
    off_t end = *io_end;
    if (end <= 0) return 0;
    char last = '\0';
    ssize_t lr = pread_full(fd, &last, 1, end - 1);
    if (lr < 0) return strict ? (errno ? errno : EIO) : 0;
    if (lr != 1 || last == '\n') return 0;
    off_t cut = 0, pos = end;
    char buf[4096];
    while (pos > 0) {
        size_t chunk = (size_t)(pos > (off_t)sizeof(buf) ? (off_t)sizeof(buf) : pos);
        pos -= (off_t)chunk;
        ssize_t r = pread_full(fd, buf, chunk, pos);
        if (r != (ssize_t)chunk) return strict ? (errno ? errno : EIO) : 0;
        for (ssize_t i = r - 1; i >= 0; i--)
            if (buf[i] == '\n') { cut = pos + i + 1; pos = 0; break; }
    }
    if (ftruncate(fd, cut) != 0) {
        if (strict) return errno ? errno : EIO;
        *io_end = lseek(fd, 0, SEEK_END);
        return 0;
    }
    *io_end = lseek(fd, 0, SEEK_END);
    if (is_meta) atomic_store(&g_meta_lost, true);
    return 0;
}

static int append_locked(FILE *f, const void *p, size_t n, BOOL line) {
    int fd = fileno(f);
    off_t end = lseek(fd, 0, SEEK_END);
    if (line) { int terr = truncate_torn_line(fd, &end, f == g_meta, YES); if (terr) return terr; }
    int err = 0;
    if (fwrite(p, 1, n, f) != n || (line && fputc('\n', f) == EOF) || fflush(f) != 0) {
        err = errno ? errno : EIO;
        fpurge(f);              // drop what stdio still buffers, or the next fflush writes it
        clearerr(f);
        if (end >= 0) (void)ftruncate(fd, end);
    }
    return err;
}

// Append one line (or one blob record: no newline) under the file lock (other processes of the
// recording append to the same file).
static int append(FILE *f, const void *p, size_t n, BOOL line) {
    int fd = fileno(f);
    if (flock_retry(fd, LOCK_EX) != 0) return errno ? errno : EIO;
    int err = append_locked(f, p, n, line);
    (void)flock_retry(fd, LOCK_UN);
    return err;
}

static _Atomic long g_gen;            // recording file generation (mtlrec_rotate)
// A meta line could not be written (or a torn prior meta tail was truncated in append_locked):
// no note can say so in the meta file now. The exit line writes it first, and is left out when
// that fails too (write_meta), so the image reads as cut.
static void lost_line(FILE **fp, NSDictionary *obj, const char *why) {
    static atomic_bool warned;
    const char *file = fp == &g_out ? "dispatches" : fp == &g_after ? "after" : fp == &g_events ? "events" :
                       fp == &g_gpu ? "gpu" : "meta";
    if (!atomic_exchange(&warned, true))
        fprintf(stderr, "[mtlrec] could not write a line of the %s file (%s); the recording is incomplete\n",
                file, why);
    if (fp == &g_meta) { atomic_store(&g_meta_lost, true); return; }
    NSMutableDictionary *m = [NSMutableDictionary dictionaryWithDictionary:
        @{@"phase": @"note", @"what": @"write-failed", @"file": @(file)}];
    for (NSString *k in @[@"seq", @"n"])
        if ([obj[k] isKindOfClass:[NSNumber class]]) m[k] = obj[k];
    write_line(&g_meta, m);
}

static void lost_blob(const char *why, size_t bytes) {
    static atomic_bool warned;
    const char *msg = why ?: "I/O error";
    if (!atomic_exchange(&warned, true))
        fprintf(stderr, "[mtlrec] could not write a record of the blobs file (%s); the recording is incomplete\n",
                msg);
    write_line(&g_meta, @{@"phase": @"note", @"what": @"write-failed", @"file": @"blobs",
                          @"bytes": @(bytes), @"error": @(msg)});
}

static void lazy_reopen_file_locked(FILE **fp);
static void lazy_reopen_blobs_locked(void);

// Every line names its process image: "pid" and "epoch". NO when it was lost (lost_line).
// Takes the global FILE** slot so concurrent mtlrec_rotate never causes a closed FILE* UAF
// or writes a stale epoch into the rotated file.
static BOOL write_line(FILE **fp, NSDictionary *obj) {
    for (;;) {
        LOCK;
        if (!*fp && atomic_load_explicit(&g_forked_closed, memory_order_acquire)) lazy_reopen_file_locked(fp);
        FILE *f = *fp;
        pid_t pid = atomic_load_explicit(&g_pid, memory_order_relaxed);
        unsigned long long epoch = atomic_load_explicit(&g_epoch, memory_order_relaxed);
        long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
        UNLOCK;
        if (!f) return NO;
        NSData *d = nil;
        NSString *why = nil;
        @try {
            NSMutableDictionary *m = [obj mutableCopy];
            m[@"pid"] = @(pid);
            m[@"epoch"] = @(epoch);
            NSError *err = nil;
            d = [NSJSONSerialization dataWithJSONObject:m options:NSJSONWritingWithoutEscapingSlashes error:&err];
            if (!d) why = err.description;
        } @catch (NSException *e) {
            why = e.reason;
        }
        if (!d) { lost_line(fp, obj, why.UTF8String ?: "JSON error"); return NO; }
        LOCK;
        if (atomic_load_explicit(&g_gen, memory_order_acquire) != gen) {
            UNLOCK;
            continue;
        }
        if (!*fp && atomic_load_explicit(&g_forked_closed, memory_order_acquire)) lazy_reopen_file_locked(fp);
        f = *fp;
        if (!f) { UNLOCK; return NO; }
        int err = append(f, d.bytes, d.length, YES);
        if (!err && fp == &g_out) g_out_bytes += d.length + 1;
        if (err && fp == &g_meta) atomic_store(&g_meta_lost, true);
        UNLOCK;
        if (err) lost_line(fp, obj, strerror(err));
        return !err;
    }
}

// --------------------------------------------------------------------------- blob store
// Snapshots and long sources go to $MTLREC_OUT.blobs (format 2), content-addressed: a record
// per distinct piece of content, appended once per process image. Bytes over BLOB_CHUNK (64 KiB)
// are aligned to 64 KiB buffer boundaries (format 2.5, aligned-chunks) so successive snapshots
// and offset windows share every unchanged interior chunk, and stored as a manifest record
// listing the chunks' ids. A record: id (16 bytes: the start of SHA-256 over the kind
// byte and the content), content length and stored length (uint32 LE), kind (0 bytes,
// 1 manifest), codec (0 none, 1 zlib, 2 4-byte shuffle + zlib, 3 LZ4 raw), 2 zero bytes; then
// the stored content. A line names a record by its id in hex. The budget (MTLREC_MAX_BYTES)
// counts the stored bytes.
#define BLOB_CHUNK (64u << 10)
#define BLOB_ID 16

typedef struct {
    uint8_t *keys;   // cap * BLOB_ID bytes
    uint8_t *used;   // cap bytes (0 empty, 1 occupied)
    size_t cap;      // power of 2
    size_t len;
} BlobIdSet;

static BlobIdSet g_blob_set;          // C open-addressing hash set of written/preloaded blob ids
static pthread_mutex_t g_blob_lock;   // protects g_blob_set, g_src_blobs, and g_blobs writes
static NSMutableDictionary *g_src_blobs;  // source text -> its blob id (sources repeat)
static NSString *g_shared_blobs_path; // non-nil when MTLREC_BLOB_FILE shares one blob store across runs
static char *g_shared_blobs_cpath;    // C copy of MTLREC_BLOB_FILE for async-safe fork_child reopen
static int g_blob_codec;              // 0 auto (min of raw, uniform [codec 5], zlib, shuffle4+zlib, shuffle2+zlib), 1 zlib, 2 shuffle4+zlib, 3 lz4, 4 shuffle2+zlib; record codec 0..5 (5 uniform-fill)
static int g_blob_level = 1;          // zlib compression level 1..9
static off_t g_blob_known_end = -1;   // last validated EOF of g_blobs under g_blob_lock

// Under g_blob_lock and LOCK_EX on `fd`: if another process wrote to `fd` (or we have not
// validated its tail yet), advance across complete 28-byte-header records and truncate any
// torn trailing record left by a crashed writer before appending new records.
static int repair_blob_tail_locked(int fd) {
    off_t sz = lseek(fd, 0, SEEK_END);
    if (sz < 0) return errno ? errno : EIO;
    if (sz == g_blob_known_end) return 0;
    off_t pos = (g_blob_known_end >= 0 && g_blob_known_end < sz) ? g_blob_known_end : 0;
    uint8_t hd[28];
    while (pos + 28 <= sz) {
        ssize_t r = pread_full(fd, hd, 28, pos);
        if (r < 0) { g_blob_known_end = -1; return errno ? errno : EIO; }
        if (r != 28) break;
        uint32_t sn = 0;
        memcpy(&sn, hd + 20, 4);
        uint8_t kind = hd[24], codec = hd[25];
        if (kind > 1 || codec > 5 || (off_t)sn > sz - pos - 28) break;
        pos += 28 + (off_t)sn;
    }
    if (pos < sz) {
        if (ftruncate(fd, pos) != 0) { g_blob_known_end = -1; return errno ? errno : EIO; }
        sz = pos;
    }
    (void)lseek(fd, sz, SEEK_SET);
    g_blob_known_end = sz;
    return 0;
}

static BOOL blobset_grow(BlobIdSet *s, size_t new_cap) {
    uint8_t *nk = calloc(new_cap, BLOB_ID);
    uint8_t *nu = calloc(new_cap, 1);
    if (!nk || !nu) { free(nk); free(nu); return NO; }
    size_t mask = new_cap - 1;
    for (size_t i = 0; i < s->cap; i++) {
        if (!s->used[i]) continue;
        const uint8_t *k = s->keys + i * BLOB_ID;
        uint64_t h = 0;
        memcpy(&h, k, 8);
        size_t pos = (size_t)h & mask;
        while (nu[pos]) pos = (pos + 1) & mask;
        memcpy(nk + pos * BLOB_ID, k, BLOB_ID);
        nu[pos] = 1;
    }
    free(s->keys);
    free(s->used);
    s->keys = nk;
    s->used = nu;
    s->cap = new_cap;
    return YES;
}

static BOOL blobset_has(const BlobIdSet *s, const uint8_t id[BLOB_ID]) {
    if (!s->cap) return NO;
    uint64_t h = 0;
    memcpy(&h, id, 8);
    size_t mask = s->cap - 1;
    size_t pos = (size_t)h & mask;
    while (s->used[pos]) {
        if (memcmp(s->keys + pos * BLOB_ID, id, BLOB_ID) == 0) return YES;
        pos = (pos + 1) & mask;
    }
    return NO;
}

static void blobset_add(BlobIdSet *s, const uint8_t id[BLOB_ID]) {
    if (!s->cap) {
        if (!blobset_grow(s, 1024)) return;
    } else if ((s->len + 1) * 10 >= s->cap * 7) {
        if (!blobset_grow(s, s->cap * 2)) return;
    }
    uint64_t h = 0;
    memcpy(&h, id, 8);
    size_t mask = s->cap - 1;
    size_t pos = (size_t)h & mask;
    while (s->used[pos]) {
        if (memcmp(s->keys + pos * BLOB_ID, id, BLOB_ID) == 0) return;
        pos = (pos + 1) & mask;
    }
    memcpy(s->keys + pos * BLOB_ID, id, BLOB_ID);
    s->used[pos] = 1;
    s->len++;
}

static void blobset_clear(BlobIdSet *s) {
    if (s->used && s->cap) memset(s->used, 0, s->cap);
    s->len = 0;
}

static void blob_id(uint8_t kind, const uint8_t *p, size_t n, uint8_t id[BLOB_ID]) {
    CC_SHA256_CTX c;
    uint8_t md[CC_SHA256_DIGEST_LENGTH];
    CC_SHA256_Init(&c);
    CC_SHA256_Update(&c, &kind, 1);
    CC_SHA256_Update(&c, p, (CC_LONG)n);
    CC_SHA256_Final(md, &c);
    memcpy(id, md, BLOB_ID);
}

static void shuffle4(uint8_t *dst, const uint8_t *src, size_t n) {
    size_t q = n / 4, rem = n % 4;
    for (size_t i = 0; i < q; i++) {
        dst[i] = src[4 * i];
        dst[q + i] = src[4 * i + 1];
        dst[2 * q + i] = src[4 * i + 2];
        dst[3 * q + i] = src[4 * i + 3];
    }
    if (rem) memcpy(dst + 4 * q, src + 4 * q, rem);
}

static void shuffle2(uint8_t *dst, const uint8_t *src, size_t n) {
    size_t h = n / 2, rem = n & 1;
    for (size_t i = 0; i < h; i++) {
        dst[i] = src[2 * i];
        dst[h + i] = src[2 * i + 1];
    }
    if (rem) dst[2 * h] = src[2 * h];
}

static BOOL is_uniform_bytes(const uint8_t *p, size_t n) {
    if (n <= 1) return YES;
    uint8_t b = p[0];
    uint64_t pat = (uint64_t)b * 0x0101010101010101ULL;
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        uint64_t v = 0;
        memcpy(&v, p + i, 8);
        if (v != pat) return NO;
    }
    for (; i < n; i++) {
        if (p[i] != b) return NO;
    }
    return YES;
}

static void preload_blob_ids(FILE *fp) {
    if (!fp) return;
    int fd = fileno(fp);
    if (fd < 0) return;
    if (flock_retry(fd, LOCK_SH) != 0) return;
    struct stat st;
    if (fstat(fd, &st) == 0 && st.st_size >= 28) {
        off_t pos = 0, sz = st.st_size;
        uint8_t hd[28];
        while (pos + 28 <= sz) {
            if (pread_full(fd, hd, 28, pos) != 28) break;
            uint32_t sn = 0;
            memcpy(&sn, hd + 20, 4);
            uint8_t kind = hd[24], codec = hd[25];
            if (kind > 1 || codec > 5) break;
            if ((off_t)sn > sz - pos - 28) break;
            blobset_add(&g_blob_set, hd);
            pos += 28 + (off_t)sn;
        }
    }
    (void)flock_retry(fd, LOCK_UN);
}

// Pack one blob record [28-byte header | body] into a newly allocated buffer (caller frees).
// Runs completely outside g_blob_lock so concurrent threads compress in parallel.
static uint8_t *pack_record(uint8_t kind, const uint8_t *p, size_t n, const uint8_t id[BLOB_ID],
                            size_t *out_len) {
    uint8_t codec = 0;
    uint8_t ubyte = 0;
    const uint8_t *body = p;
    size_t best_len = n;
    uint8_t *z1 = NULL, *z2 = NULL, *z3 = NULL, *shuf = NULL;

    // Fast path (codec 5: uniform-fill) in auto mode: 64 KiB zero/constant chunks compress to 1 byte
    // with zero compressor allocations.
    if (kind == 0 && n > 1 && g_blob_codec == 0 && is_uniform_bytes(p, n)) {
        ubyte = p[0];
        codec = 5;
        body = &ubyte;
        best_len = 1;
    } else if (g_blob_codec == 3 && n > 0) {
        size_t cap = n + 64;
        z1 = malloc(cap);
        if (z1) {
            size_t lz = compression_encode_buffer(z1, cap, p, n, NULL, COMPRESSION_LZ4_RAW);
            if (lz > 0 && lz < best_len) {
                codec = 3;
                body = z1;
                best_len = lz;
            }
        }
    } else if (n > 0) {
        uLong zcap = compressBound((uLong)n);
        if (g_blob_codec != 2 && g_blob_codec != 4) {
            z1 = malloc(zcap);
            if (z1) {
                uLongf zn = zcap;
                if (compress2(z1, &zn, p, (uLong)n, g_blob_level) == Z_OK && zn < best_len) {
                    codec = 1;
                    body = z1;
                    best_len = (size_t)zn;
                }
            }
        }
        // In auto mode (0), skip shuffle passes when zlib already cut size by >= 80%.
        BOOL try_shuf4 = (kind == 0 && n >= 64 && g_blob_codec != 1 && g_blob_codec != 4) &&
                         (g_blob_codec == 2 || best_len * 5 > n);
        if (try_shuf4) {
            shuf = malloc(n);
            z2 = malloc(zcap);
            if (shuf && z2) {
                shuffle4(shuf, p, n);
                uLongf zn2 = zcap;
                if (compress2(z2, &zn2, shuf, (uLong)n, g_blob_level) == Z_OK && zn2 < best_len) {
                    codec = 2;
                    body = z2;
                    best_len = (size_t)zn2;
                }
            }
        }
        // Codec 4 (shuffle2+zlib): 2-byte plane shuffle for FP16/BF16 tensors.
        BOOL try_shuf2 = (kind == 0 && n >= 64 && g_blob_codec != 1 && g_blob_codec != 2) &&
                         (g_blob_codec == 4 || best_len * 5 > n);
        if (try_shuf2) {
            if (!shuf) shuf = malloc(n);
            uint8_t *zout = (z2 && body != z2) ? z2 : (z3 = malloc(zcap));
            if (shuf && zout) {
                shuffle2(shuf, p, n);
                uLongf zn3 = zcap;
                if (compress2(zout, &zn3, shuf, (uLong)n, g_blob_level) == Z_OK && zn3 < best_len) {
                    codec = 4;
                    body = zout;
                    best_len = (size_t)zn3;
                }
            }
        }
    }

    size_t total = 28 + best_len;
    uint8_t *rec = malloc(total);
    if (rec) {
        uint32_t lens[2] = {(uint32_t)n, (uint32_t)best_len};
        memset(rec, 0, 28);
        memcpy(rec, id, BLOB_ID);
        memcpy(rec + BLOB_ID, lens, 8);
        rec[24] = kind;
        rec[25] = codec;
        if (best_len) memcpy(rec + 28, body, best_len);
        *out_len = total;
    }
    free(z1);
    free(z2);
    free(z3);
    free(shuf);
    return rec;
}

typedef struct {
    uint8_t *buf;
    size_t len;
    size_t cap;
    uint8_t (*ids)[BLOB_ID];
    size_t n_ids;
    size_t cap_ids;
} BlobBatch;

static void batch_free(BlobBatch *b) {
    free(b->buf);
    free(b->ids);
    b->buf = NULL; b->ids = NULL;
    b->len = b->cap = b->n_ids = b->cap_ids = 0;
}

static BOOL batch_has(const BlobBatch *b, const uint8_t id[BLOB_ID]) {
    for (size_t i = 0; i < b->n_ids; i++)
        if (memcmp(b->ids[i], id, BLOB_ID) == 0) return YES;
    return NO;
}

static BOOL batch_append(BlobBatch *b, const uint8_t id[BLOB_ID], const uint8_t *rec, size_t rlen) {
    if (b->len + rlen > b->cap) {
        size_t nc = b->cap ? b->cap * 2 : 65536;
        while (nc < b->len + rlen) nc *= 2;
        uint8_t *nb = realloc(b->buf, nc);
        if (!nb) return NO;
        b->buf = nb;
        b->cap = nc;
    }
    if (b->n_ids + 1 > b->cap_ids) {
        size_t nc = b->cap_ids ? b->cap_ids * 2 : 32;
        uint8_t (*ni)[BLOB_ID] = realloc(b->ids, nc * BLOB_ID);
        if (!ni) return NO;
        b->ids = ni;
        b->cap_ids = nc;
    }
    memcpy(b->buf + b->len, rec, rlen);
    b->len += rlen;
    memcpy(b->ids[b->n_ids++], id, BLOB_ID);
    return YES;
}

// Flush a batch of packed records under one g_blob_lock + one flock + one fwrite/fflush.
// If g_gen changed since the batch was planned (concurrent mtlrec_rotate), sets *gen_mismatch
// and returns NO without recording a lost-blob error so the caller can retry in the new segment.
static int write_blob_bytes_locked(const void *buf, size_t len) {
    int fd = fileno(g_blobs);
    if (flock_retry(fd, LOCK_EX) != 0) return errno ? errno : EIO;
    int err = repair_blob_tail_locked(fd);
    if (!err) err = append_locked(g_blobs, buf, len, NO);
    if (!err && g_blob_known_end >= 0) g_blob_known_end += (off_t)len;
    (void)flock_retry(fd, LOCK_UN);
    return err;
}
static BOOL batch_pack_append(BlobBatch *b, uint8_t kind, const void *p, size_t n, const uint8_t id[BLOB_ID]) {
    size_t rlen = 0;
    uint8_t *rec = pack_record(kind, p, n, id, &rlen);
    BOOL ok = rec != NULL && batch_append(b, id, rec, rlen);
    free(rec);
    return ok;
}

static BOOL flush_batch(const BlobBatch *b, long expect_gen, BOOL *gen_mismatch) {
    if (gen_mismatch) *gen_mismatch = NO;
    if (!b->len) return YES;
    pthread_mutex_lock(&g_blob_lock);
    if (atomic_load_explicit(&g_gen, memory_order_acquire) != expect_gen) {
        pthread_mutex_unlock(&g_blob_lock);
        if (gen_mismatch) *gen_mismatch = YES;
        return NO;
    }
    BOOL ok = NO;
    int err = 0;
    BOOL missing = NO;
    if (g_blobs) {
        err = write_blob_bytes_locked(b->buf, b->len);
        ok = (err == 0);
        if (ok) {
            for (size_t i = 0; i < b->n_ids; i++) blobset_add(&g_blob_set, b->ids[i]);
            g_out_bytes += b->len;
        }
    } else {
        missing = g_blobs_on;
    }
    pthread_mutex_unlock(&g_blob_lock);
    if (err) lost_blob(strerror(err), b->len);
    else if (missing) lost_blob("blob store closed", b->len);
    return ok;
}

// Store one record (n <= 4 GiB) unless this image (or shared store) did already. NO when it cannot be written.
static BOOL put_record(uint8_t kind, const uint8_t *p, size_t n, uint8_t id[BLOB_ID]) {
    blob_id(kind, p, n, id);
    uint8_t *rec = NULL;
    size_t rlen = 0;
    for (int attempt = 0; attempt < 4; attempt++) {
        pthread_mutex_lock(&g_blob_lock);
        if (!g_blobs && g_blobs_on && atomic_load_explicit(&g_forked_closed, memory_order_acquire))
            lazy_reopen_blobs_locked();
        long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
        BOOL have = blobset_has(&g_blob_set, id);
        BOOL has_file = g_blobs != NULL;
        pthread_mutex_unlock(&g_blob_lock);
        if (have) {
            if (atomic_load_explicit(&g_gen, memory_order_acquire) != gen) continue;
            free(rec);
            return YES;
        }
        if (!has_file) {
            free(rec);
            if (g_blobs_on) lost_blob("blob store closed", n);
            return NO;
        }

        if (!rec) {
            rec = pack_record(kind, p, n, id, &rlen);
            if (!rec) {
                lost_blob("out of memory", n);
                return NO;
            }
        }

        pthread_mutex_lock(&g_blob_lock);
        if (atomic_load_explicit(&g_gen, memory_order_acquire) != gen) {
            pthread_mutex_unlock(&g_blob_lock);
            continue;
        }
        BOOL ok = blobset_has(&g_blob_set, id);
        int err = 0;
        BOOL missing = NO;
        if (!ok && g_blobs) {
            err = write_blob_bytes_locked(rec, rlen);
            ok = (err == 0);
            if (ok) { blobset_add(&g_blob_set, id); g_out_bytes += rlen; }
        } else if (!ok) {
            missing = g_blobs_on;
        }
        pthread_mutex_unlock(&g_blob_lock);
        free(rec);
        if (err) lost_blob(strerror(err), rlen);
        else if (missing) lost_blob("blob store closed", rlen);
        return ok;
    }
    free(rec);
    lost_blob("rotation race", n);
    return NO;
}

static NSString *hex(const uint8_t *p, size_t n) {
    static const char kHex[] = "0123456789abcdef";
    char buf[BLOB_ID * 2 + 1];
    if (n == BLOB_ID) {
        for (size_t i = 0; i < BLOB_ID; i++) {
            buf[2 * i] = kHex[p[i] >> 4];
            buf[2 * i + 1] = kHex[p[i] & 0xf];
        }
        buf[BLOB_ID * 2] = '\0';
        return [NSString stringWithUTF8String:buf];
    }
    NSMutableString *h = [NSMutableString stringWithCapacity:2 * n];
    for (size_t i = 0; i < n; i++) [h appendFormat:@"%02x", p[i]];
    return h;
}

// Store bytes p[0, n) starting at byte offset `buf_start` in their buffer: chunks are cut on
// BLOB_CHUNK boundaries relative to buffer start 0 so windows of one large buffer at different
// offsets share interior chunks. Compresses outside g_blob_lock and writes all new chunks +
// manifest in one batched flock/fwrite. Returns the record id (hex), or nil on error.
static NSString *store_blob_aligned(const void *p, size_t n, size_t buf_start) {
    uint8_t id[BLOB_ID];
    if (n > (1ull << 32) - 1) return nil;
    size_t rem_in_block = (size_t)BLOB_CHUNK - (buf_start % (size_t)BLOB_CHUNK);
    size_t first = n < rem_in_block ? n : rem_in_block;
    if (first == n) return put_record(0, p, n, id) ? hex(id, BLOB_ID) : nil;
    size_t rest = n - first;
    size_t k = 1 + (rest + BLOB_CHUNK - 1) / BLOB_CHUNK;
    uint8_t *ids = malloc(k * BLOB_ID);
    if (!ids) { lost_blob("out of memory", n); return nil; }

    // 1) Hash all chunks outside g_blob_lock
    const uint8_t *base = (const uint8_t *)p;
    blob_id(0, base, first, ids);
    size_t off = first;
    for (size_t i = 1; i < k; i++) {
        size_t clen = MIN((size_t)BLOB_CHUNK, n - off);
        blob_id(0, base + off, clen, ids + i * BLOB_ID);
        off += clen;
    }
    blob_id(1, ids, k * BLOB_ID, id);

    // 2) Single lock check to find which chunks + manifest are missing; retry on concurrent rotate
    uint8_t *need = calloc(k + 1, 1);
    if (!need) { free(ids); lost_blob("out of memory", n); return nil; }
    BOOL ok = NO;
    for (int attempt = 0; attempt < 4; attempt++) {
        memset(need, 0, k + 1);
        pthread_mutex_lock(&g_blob_lock);
        if (!g_blobs && g_blobs_on && atomic_load_explicit(&g_forked_closed, memory_order_acquire))
            lazy_reopen_blobs_locked();
        long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
        BOOL has_file = g_blobs != NULL;
        BOOL manifest_known = blobset_has(&g_blob_set, id);
        if (!manifest_known && has_file) {
            for (size_t i = 0; i < k; i++)
                need[i] = !blobset_has(&g_blob_set, ids + i * BLOB_ID);
            need[k] = 1;
        }
        pthread_mutex_unlock(&g_blob_lock);

        if (manifest_known) {
            if (atomic_load_explicit(&g_gen, memory_order_acquire) != gen) continue;
            ok = YES;
            break;
        }
        if (!has_file) {
            if (g_blobs_on) lost_blob("blob store closed", n);
            ok = NO;
            break;
        }

        // 3) Compress all missing chunks + manifest outside g_blob_lock into one contiguous batch
        BlobBatch batch = {0};
        BOOL built = YES;
        off = 0;
        for (size_t i = 0; built && i < k; i++) {
            size_t clen = (i == 0) ? first : MIN((size_t)BLOB_CHUNK, n - off);
            const uint8_t *cid = ids + i * BLOB_ID;
            if (need[i] && !batch_has(&batch, cid)) {
                size_t rlen = 0;
                uint8_t *rec = pack_record(0, base + off, clen, cid, &rlen);
                built = rec != NULL && batch_append(&batch, cid, rec, rlen);
                free(rec);
            }
            off += clen;
        }
        if (built && need[k]) {
            size_t rlen = 0;
            uint8_t *rec = pack_record(1, ids, k * BLOB_ID, id, &rlen);
            built = rec != NULL && batch_append(&batch, id, rec, rlen);
            free(rec);
        }

        // 4) Single g_blob_lock + flock + fwrite/fflush for the whole buffer
        BOOL gen_mismatch = NO;
        if (built) ok = flush_batch(&batch, gen, &gen_mismatch);
        else { lost_blob("out of memory", n); ok = NO; }
        batch_free(&batch);
        if (gen_mismatch) {
            ok = NO;
            if (attempt == 3) lost_blob("rotation race", n);
            continue;
        }
        break;
    }
    free(need);
    free(ids);
    return ok ? hex(id, BLOB_ID) : nil;
}

// Store bytes p[0, n): the id (hex) of their record, or nil when they could not be stored.
static NSString *store_blob(const void *p, size_t n) {
    return store_blob_aligned(p, n, 0);
}

// Caller holds g_blob_lock (mtlrec_rotate preserves cached source/dag blobs in the new store).
static NSString *store_blob_locked(const void *p, size_t n) {
    if (!g_blobs || n > (1ull << 32) - 1) return nil;
    uint8_t id[BLOB_ID];
    BlobBatch batch = {0};
    BOOL built = YES;
    if (n <= (size_t)BLOB_CHUNK) {
        blob_id(0, p, n, id);
        if (!blobset_has(&g_blob_set, id)) built = batch_pack_append(&batch, 0, p, n, id);
    } else {
        size_t k = (n + (size_t)BLOB_CHUNK - 1) / (size_t)BLOB_CHUNK;
        uint8_t *ids = malloc(k * BLOB_ID);
        if (!ids) return nil;
        const uint8_t *base = (const uint8_t *)p;
        for (size_t i = 0; i < k; i++) {
            size_t off = i * (size_t)BLOB_CHUNK;
            blob_id(0, base + off, MIN((size_t)BLOB_CHUNK, n - off), ids + i * BLOB_ID);
        }
        blob_id(1, ids, k * BLOB_ID, id);
        if (!blobset_has(&g_blob_set, id)) {
            for (size_t i = 0; built && i < k; i++) {
                size_t off = i * (size_t)BLOB_CHUNK;
                const uint8_t *cid = ids + i * BLOB_ID;
                if (!blobset_has(&g_blob_set, cid) && !batch_has(&batch, cid))
                    built = batch_pack_append(&batch, 0, base + off, MIN((size_t)BLOB_CHUNK, n - off), cid);
            }
            if (built) built = batch_pack_append(&batch, 1, ids, k * BLOB_ID, id);
        }
        free(ids);
    }
    BOOL ok = built;
    if (ok && batch.len > 0) {
        ok = (write_blob_bytes_locked(batch.buf, batch.len) == 0);
        if (ok) {
            for (size_t i = 0; i < batch.n_ids; i++) blobset_add(&g_blob_set, batch.ids[i]);
            g_out_bytes += batch.len;
        }
    }
    batch_free(&batch);
    return ok ? hex(id, BLOB_ID) : nil;
}

// d[key] = text when short, else d[key + "_blob"] = the id of the text in the blob store (stored
// once): the source of a dispatch line ("source_blob"), the description of a DAG library.
static void put_text(NSMutableDictionary *d, NSString *key, NSString *src) {
    if (![src isKindOfClass:[NSString class]] || src.length < 1024 || !g_blobs_on) {
        d[key] = src ?: [NSNull null];
        return;
    }
    NSString *bid = nil;
    for (int attempt = 0; attempt < 4; attempt++) {
        pthread_mutex_lock(&g_blob_lock);
        long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
        bid = g_src_blobs[src];
        pthread_mutex_unlock(&g_blob_lock);
        if (bid) {
            if (atomic_load_explicit(&g_gen, memory_order_acquire) != gen) { bid = nil; continue; }
            break;
        }
        NSData *u = [src dataUsingEncoding:NSUTF8StringEncoding];
        bid = u ? store_blob(u.bytes, u.length) : nil;
        if (!bid) break;
        pthread_mutex_lock(&g_blob_lock);
        BOOL same_gen = (atomic_load_explicit(&g_gen, memory_order_acquire) == gen);
        if (same_gen) g_src_blobs[src] = bid;
        pthread_mutex_unlock(&g_blob_lock);
        if (same_gen) break;
        bid = nil;
    }
    d[key] = bid ? [NSNull null] : src;
    if (bid) d[[key stringByAppendingString:@"_blob"]] = bid;
}
static void put_source(NSMutableDictionary *d, NSString *src) { put_text(d, @"source", src); }

// --------------------------------------------------------------------------- data types
typedef struct { int dt; const char *name; char kind; int esize; int n; } DTInfo;
static const DTInfo kDT[] = {
    {3,"float",'f',4,1},{4,"float2",'f',4,2},{5,"float3",'f',4,3},{6,"float4",'f',4,4},
    {16,"half",'h',2,1},{17,"half2",'h',2,2},{18,"half3",'h',2,3},{19,"half4",'h',2,4},
    {29,"int",'i',4,1},{30,"int2",'i',4,2},{31,"int3",'i',4,3},{32,"int4",'i',4,4},
    {33,"uint",'u',4,1},{34,"uint2",'u',4,2},{35,"uint3",'u',4,3},{36,"uint4",'u',4,4},
    {37,"short",'i',2,1},{38,"short2",'i',2,2},{39,"short3",'i',2,3},{40,"short4",'i',2,4},
    {41,"ushort",'u',2,1},{42,"ushort2",'u',2,2},{43,"ushort3",'u',2,3},{44,"ushort4",'u',2,4},
    {45,"char",'i',1,1},{46,"char2",'i',1,2},{47,"char3",'i',1,3},{48,"char4",'i',1,4},
    {49,"uchar",'u',1,1},{50,"uchar2",'u',1,2},{51,"uchar3",'u',1,3},{52,"uchar4",'u',1,4},
    {53,"bool",'b',1,1},{54,"bool2",'b',1,2},{55,"bool3",'b',1,3},{56,"bool4",'b',1,4},
    {81,"long",'i',8,1},{82,"long2",'i',8,2},{83,"long3",'i',8,3},{84,"long4",'i',8,4},
    {85,"ulong",'u',8,1},{86,"ulong2",'u',8,2},{87,"ulong3",'u',8,3},{88,"ulong4",'u',8,4},
    {121,"bfloat",'B',2,1},{122,"bfloat2",'B',2,2},{123,"bfloat3",'B',2,3},{124,"bfloat4",'B',2,4},
};
static const DTInfo *dtinfo(NSUInteger dt) {
    for (size_t i = 0; i < sizeof(kDT) / sizeof(kDT[0]); i++) if ((NSUInteger)kDT[i].dt == dt) return &kDT[i];
    return NULL;
}
static size_t dt_size(const DTInfo *t) {  // 3-vectors are padded to 4 elements in Metal (including char3/uchar3/bool3)
    if (!t) return 0;
    int n = (t->n == 3) ? 4 : t->n;
    return (size_t)t->esize * n;
}
static id float_value(float v) {   // JSON has no inf or NaN: strings, decoded by the reader
    if (isnan(v)) return @"nan";
    if (isinf(v)) return v > 0 ? @"inf" : @"-inf";
    return @(v);
}
static id decode_scalar(const DTInfo *t, const uint8_t *p) {
    switch (t->kind) {
    case 'f': { float v; memcpy(&v, p, 4); return float_value(v); }
    case 'h': { __fp16 v; memcpy(&v, p, 2); return float_value((float)v); }
    case 'B': { uint16_t raw; memcpy(&raw, p, 2); uint32_t u = (uint32_t)raw << 16; float v; memcpy(&v, &u, 4); return float_value(v); }
    case 'b': return @((BOOL)(p[0] != 0));
    case 'i':
        if (t->esize == 1) { int8_t v; memcpy(&v, p, 1); return @(v); }
        if (t->esize == 2) { int16_t v; memcpy(&v, p, 2); return @(v); }
        if (t->esize == 4) { int32_t v; memcpy(&v, p, 4); return @(v); }
        { int64_t v; memcpy(&v, p, 8); return @(v); }
    case 'u':
        if (t->esize == 1) { uint8_t v; memcpy(&v, p, 1); return @(v); }
        if (t->esize == 2) { uint16_t v; memcpy(&v, p, 2); return @(v); }
        if (t->esize == 4) { uint32_t v; memcpy(&v, p, 4); return @(v); }
        { uint64_t v; memcpy(&v, p, 8); return @(v); }
    }
    return [NSNull null];
}
static NSDictionary *const_entry(const void *value, NSUInteger dt, NSString *name) {
    const DTInfo *t = dtinfo(dt);
    NSMutableDictionary *e = [NSMutableDictionary dictionary];
    if (!t) {
        e[@"type"] = @(dt);
        e[@"value"] = [NSNull null];
        return e;
    }
    size_t sz = dt_size(t);
    size_t live = (size_t)t->esize * (size_t)t->n;
    uint8_t buf[32] = {0};
    if (live > sizeof(buf)) live = sizeof(buf);
    if (sz > sizeof(buf)) sz = sizeof(buf);
    if (value && live) memcpy(buf, value, live);
    e[@"type"] = @(t->name);
    e[@"raw"] = [[NSData dataWithBytes:buf length:sz] base64EncodedStringWithOptions:0];
    if (t->n == 1) e[@"value"] = decode_scalar(t, buf);
    else {
        NSMutableArray *a = [NSMutableArray array];
        for (int i = 0; i < t->n; i++) [a addObject:decode_scalar(t, buf + i * t->esize)];
        e[@"value"] = a;
    }
    if (name) e[@"name"] = name;
    return e;
}

// --------------------------------------------------------------------------- hook plumbing
static void hook_lock_cleanup(int *locked) {
    if (*locked) pthread_mutex_unlock(&g_hook_lock);
}
#define CLAIM_GUARD(cat, cls) \
    int _hk_locked __attribute__((cleanup(hook_lock_cleanup))) = 1; \
    pthread_mutex_lock(&g_hook_lock); \
    if (!(cls) || !claim((cat), (cls))) return

static void census_wrap(Class c);
static IMP prep_hook(Class c, SEL s) {
    Method m = class_getInstanceMethod(c, s);
    if (!m) return NULL;
    IMP cur = method_getImplementation(m);
    LOCK;
    BOOL ours = [g_ourImps containsObject:[NSValue valueWithPointer:(const void *)cur]];
    UNLOCK;
    return ours ? NULL : cur;   // inherited from an already-hooked superclass: covered
}
static void install_hook(Class c, SEL s, id block) {
    Method m = class_getInstanceMethod(c, s);
    IMP imp = imp_implementationWithBlock(block);
    LOCK; [g_ourImps addObject:[NSValue valueWithPointer:(const void *)imp]]; UNLOCK;
    class_replaceMethod(c, s, imp, method_getTypeEncoding(m));
}
static BOOL claim(NSString *cat, Class c) {
    if (!c) return NO;
    NSString *k = [NSString stringWithFormat:@"%@:%s", cat, class_getName(c)];
    LOCK;
    BOOL fresh = ![g_hooked containsObject:k];
    if (fresh) {
        [g_hooked addObject:k];
        NSArray *a = g_classes[cat];
        NSString *cn = @(class_getName(c));
        g_classes[cat] = a ? [a arrayByAddingObject:cn] : @[cn];
    }
    UNLOCK;
    if (fresh) census_wrap(c);
    return fresh;
}

// --------------------------------------------------------------------------- API census
// MTLREC_CENSUS=1: every instance method that the recorder does not hook, of
// the Metal classes it meets (the classes it hooks and those of buffers) and of their
// superclasses below NSObject, is wrapped in a counting stub, so that the exit meta line can
// name the unhooked selectors the program called ("census"). A stub is one entry of a fixed
// table in __TEXT (census_stubs): it puts its index in x16 and jumps to census_common, which
// saves the argument registers (x0-x8, q0-q7), asks census_hit for the original IMP (counting
// the call when the program made it: outside every hook, not the recorder's own, and from code
// outside Metal itself, see census_internal), restores them and jumps there, so any signature
// passes through unchanged. One stub per (class,
// selector): a [super ...] call reaches the superclass's own stub, never the subclass's IMP.
// A hook installed later on a wrapped method calls the stub, which then does not count.
#define CENSUS_N 16384
static int g_census;                       // MTLREC_CENSUS
static IMP g_census_imp[CENSUS_N];
static Class g_census_cls[CENSUS_N];
static SEL g_census_sel[CENSUS_N];
static _Atomic unsigned long long g_census_n[CENSUS_N];
static int g_census_used;
static BOOL g_census_full;                 // the table ran out: some methods are not counted
static NSMutableSet *g_census_done;        // classes whose methods are wrapped

// __TEXT ranges of Metal's own images (Metal, IOGPU, the AGX driver, the debug layer): calls
// from there are Metal's internal work (completion callbacks, resource accounting), not the
// program's API use. Set once, by the first census_wrap (the device exists by then).
static uintptr_t g_census_int[32][2];
static int g_census_nint;
static void census_internal(void) {
    static const char *const names[] = {"/Metal.framework/", "/IOGPU.framework/", "/AGXMetal",
                                        "/MetalTools.framework/", NULL};
    for (uint32_t i = 0; i < _dyld_image_count() && g_census_nint < 32; i++) {
        const char *path = _dyld_get_image_name(i);
        BOOL ours = NO;
        for (const char *const *n = names; *n && !ours; n++) ours = path && strstr(path, *n);
        unsigned long size = 0;
        uint8_t *text = ours ? getsegmentdata((const struct mach_header_64 *)_dyld_get_image_header(i),
                                              "__TEXT", &size) : NULL;
        if (text) {
            g_census_int[g_census_nint][0] = (uintptr_t)text;
            g_census_int[g_census_nint][1] = (uintptr_t)text + size;
            g_census_nint++;
        }
    }
}
__attribute__((visibility("hidden"))) IMP census_hit(long i, uintptr_t ra) {
    if (!t_depth && !t_ours) {
        BOOL internal = NO;
        for (int k = 0; k < g_census_nint && !internal; k++)
            internal = ra >= g_census_int[k][0] && ra < g_census_int[k][1];
        if (!internal) g_census_n[i]++;
    }
    return g_census_imp[i];
}
#if defined(__arm64__)
__asm__(
    "   .text\n"
    "   .p2align 3\n"
    "_census_stubs:\n"
    "   .set census_i, 0\n"
    "   .rept 16384\n"
    "   movz x16, #census_i\n"
    "   b _census_common\n"
    "   .set census_i, census_i + 1\n"
    "   .endr\n"
    "_census_common:\n"
    "   stp x29, x30, [sp, #-224]!\n"
    "   mov x29, sp\n"
    "   stp x0, x1, [sp, #16]\n"
    "   stp x2, x3, [sp, #32]\n"
    "   stp x4, x5, [sp, #48]\n"
    "   stp x6, x7, [sp, #64]\n"
    "   str x8, [sp, #80]\n"
    "   stp q0, q1, [sp, #96]\n"
    "   stp q2, q3, [sp, #128]\n"
    "   stp q4, q5, [sp, #160]\n"
    "   stp q6, q7, [sp, #192]\n"
    "   mov x0, x16\n"
    "   mov x1, x30\n"
    "   bl _census_hit\n"
    "   mov x16, x0\n"
    "   ldp q6, q7, [sp, #192]\n"
    "   ldp q4, q5, [sp, #160]\n"
    "   ldp q2, q3, [sp, #128]\n"
    "   ldp q0, q1, [sp, #96]\n"
    "   ldr x8, [sp, #80]\n"
    "   ldp x6, x7, [sp, #64]\n"
    "   ldp x4, x5, [sp, #48]\n"
    "   ldp x2, x3, [sp, #32]\n"
    "   ldp x0, x1, [sp, #16]\n"
    "   ldp x29, x30, [sp], #224\n"
    "   br x16\n");
extern const char census_stubs[] __asm__("_census_stubs");
#endif

// Methods never wrapped: object lifetime and runtime introspection (called by the runtime
// itself, some while the object is being destroyed).
static const char *const kCensusSkip[] = {
    "dealloc", ".cxx_destruct", ".cxx_construct", "retain", "release", "autorelease",
    "retainCount", "_tryRetain", "_isDeallocating", "allowsWeakReference",
    "retainWeakReference", "class", "self", "zone", "hash", "isEqual:", "isKindOfClass:",
    "isMemberOfClass:", "respondsToSelector:", "conformsToProtocol:",
    "methodSignatureForSelector:", "forwardingTargetForSelector:", "forwardInvocation:",
    "doesNotRecognizeSelector:", NULL};

static void census_wrap(Class c) {
#if defined(__arm64__)
    if (!g_census) return;
    int _hk_locked __attribute__((cleanup(hook_lock_cleanup))) = 1;
    pthread_mutex_lock(&g_hook_lock);
    static dispatch_once_t once;
    dispatch_once(&once, ^{ census_internal(); });
    for (; c && c != [NSObject class]; c = class_getSuperclass(c)) {
        LOCK;
        BOOL fresh = ![g_census_done containsObject:c];
        if (fresh) [g_census_done addObject:c];
        UNLOCK;
        if (!fresh) return;               // and so are its superclasses
        unsigned n = 0;
        Method *ms = class_copyMethodList(c, &n);
        for (unsigned i = 0; i < n; i++) {
            SEL s = method_getName(ms[i]);
            const char *name = sel_getName(s);
            BOOL skip = NO;
            for (const char *const *k = kCensusSkip; *k && !skip; k++) skip = !strcmp(name, *k);
            IMP cur = method_getImplementation(ms[i]);
            LOCK;
            if (!skip) skip = [g_ourImps containsObject:[NSValue valueWithPointer:(const void *)cur]];
            int k = -1;
            if (!skip && g_census_used < CENSUS_N) {
                k = g_census_used++;
                g_census_imp[k] = cur; g_census_cls[k] = c; g_census_sel[k] = s;
            }
            else if (!skip) g_census_full = YES;
            UNLOCK;
            if (k < 0) continue;
            method_setImplementation(ms[i], (IMP)(census_stubs + 8 * k));
        }
        free(ms);
    }
#else
    if (g_census) g_census_full = YES;
#endif
}
// The exit line's "census": the unhooked methods the program called, [class, selector, calls],
// the classes wrapped, and whether every method of them was ("complete").
static NSDictionary *census_dict(void) {
    NSMutableArray *calls = [NSMutableArray array], *classes = [NSMutableArray array];
    LOCK;
    for (int i = 0; i < g_census_used; i++)
        if (g_census_n[i])
            [calls addObject:@[@(class_getName(g_census_cls[i])), @(sel_getName(g_census_sel[i])),
                               @(g_census_n[i])]];
    for (Class c in g_census_done) [classes addObject:@(class_getName(c))];
    BOOL complete = !g_census_full;
    UNLOCK;
    [classes sortUsingSelector:@selector(compare:)];
    return @{@"calls": calls, @"classes": classes, @"complete": @(complete)};
}

#define HOOK(CLS, SELSTR, ...) do { \
    SEL _s = sel_registerName(SELSTR); IMP _o = prep_hook(CLS, _s); \
    if (_o) { const char *_n = SELSTR; (void)_n; install_hook(CLS, _s, __VA_ARGS__); } } while (0)

typedef struct { int active; } DepthGuard;
static inline void depth_guard_cleanup(DepthGuard *g) { if (g->active) { g->active = 0; t_depth--; } }
typedef struct { os_unfair_lock_t lock; } EncBusyGuard;
static inline void enc_busy_cleanup(EncBusyGuard *g) { if (g->lock) { os_unfair_lock_unlock(g->lock); g->lock = NULL; } }
typedef struct { int saved, active; } AsProgramGuard;
static inline void as_program_cleanup(AsProgramGuard *g) { if (g->active) { g->active = 0; t_depth = g->saved; } }

#define ENTER(name) count(name); t_depth++; DepthGuard _dg __attribute__((cleanup(depth_guard_cleanup))) = {1}; BOOL outer = (t_depth == 1); (void)outer
#define LEAVE do { if (_dg.active) { _dg.active = 0; t_depth--; } } while (0)
// The program's own completion handler, called from a hook's wrapper: its calls are the program's.
#define AS_PROGRAM(call) do { AsProgramGuard _apg __attribute__((cleanup(as_program_cleanup))) = {t_depth, 1}; t_depth = 0; call; _apg.active = 0; t_depth = _apg.saved; } while (0)
// Encoder hooks: an encoder is not thread-safe, so a call that starts while
// another thread is inside one of its hooked methods is concurrent API use; it is written as a
// "concurrent" event {enc, cb, sel, other_sel, tid, other_tid}, once per encoder. The call then
// waits for the other to return: the recorder's state of the encoder (RecEnc) is not
// thread-safe either, and Metal itself tolerates what the program does more often than not.
static RecEnc *enc_busy_in(id enc, const char *sel);
#define ENC_ENTER(name) ENTER(name); RecEnc *_busy = outer ? enc_busy_in(self, name) : nil; EncBusyGuard _bg __attribute__((cleanup(enc_busy_cleanup))) = {_busy ? &_busy->busy_lock : NULL}; (void)_busy
#define ENC_LEAVE do { if (_bg.lock) { os_unfair_lock_unlock(_bg.lock); _bg.lock = NULL; } LEAVE; } while (0)

static void hook_device_class(Class c);
static void hook_library_class(Class c);
static void hook_queue_class(Class c);
static void hook_cb_class(Class c);
static void hook_compute_encoder_class(Class c);
static void hook_blit_encoder_class(Class c);
static void hook_fcv_class(Class c);
static void hook_heap_class(Class c);
static void hook_residency_set_class(Class c);
static void hook_ioqueue_class(Class c);
static void hook_event_class(Class c);
static const void *kIOQueueSerial = &kIOQueueSerial;
static void hook_buffer_class(Class c);
static void icb_created(id icb, MTLIndirectCommandBufferDescriptor *desc, NSUInteger n, NSUInteger opt);
static void hook_fn_class(Class c);
static void hook_argenc_class(Class c);
static void register_pso_rid(id pso);
static void pso_capture_res_slots(id pso, id fn, MTLComputePipelineDescriptor *desc, MTLComputePipelineReflection *refl);
static void collect_icb_pso_fixups(RecEnc *e, RecCB *cb, long seq, NSArray *bound,
                                   NSDictionary *boundRaw, NSDictionary *resRaw,
                                   NSMutableDictionary *d, BOOL *anyIcbOut);
static NSArray *tex_ref(id t);

// --------------------------------------------------------------------------- provenance
static NSArray *dylib_list(NSArray *ls);
static void hook_pso_class(Class c);
static NSDictionary *compile_options_dict(MTLCompileOptions *o) {
    NSMutableDictionary *d = [NSMutableDictionary dictionary];
    if (!o) return d;
    @try {
        NSUInteger lv = o.languageVersion;
        d[@"languageVersion"] = @(lv);
        d[@"languageVersionStr"] = [NSString stringWithFormat:@"%lu.%lu", (unsigned long)(lv >> 16), (unsigned long)(lv & 0xffff)];
        if ([o respondsToSelector:@selector(mathMode)]) d[@"mathMode"] = @((NSInteger)o.mathMode);
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
        d[@"fastMathEnabled"] = @(o.fastMathEnabled);
#pragma clang diagnostic pop
        if ([o respondsToSelector:@selector(mathFloatingPointFunctions)])
            d[@"mathFloatingPointFunctions"] = @((NSInteger)o.mathFloatingPointFunctions);
        if ([o respondsToSelector:@selector(optimizationLevel)]) d[@"optimizationLevel"] = @((NSInteger)o.optimizationLevel);
        d[@"libraryType"] = @((NSInteger)o.libraryType);
        if ([o respondsToSelector:@selector(enableLogging)]) d[@"enableLogging"] = @(o.enableLogging);
        if ([o respondsToSelector:@selector(preserveInvariance)] && o.preserveInvariance)
            d[@"preserveInvariance"] = @YES;
        if ([o respondsToSelector:@selector(maxTotalThreadsPerThreadgroup)] && o.maxTotalThreadsPerThreadgroup > 0)
            d[@"maxTotalThreadsPerThreadgroup"] = @(o.maxTotalThreadsPerThreadgroup);
        if ([o respondsToSelector:@selector(allowReferencingUndefinedSymbols)] && o.allowReferencingUndefinedSymbols)
            d[@"allowReferencingUndefinedSymbols"] = @YES;
        NSDictionary *m = o.preprocessorMacros;
        if (m.count) {
            NSMutableDictionary *mm = [NSMutableDictionary dictionary];
            for (id k in m) {
                id v = m[k];
                if ([v isKindOfClass:[NSNumber class]]) {
                    double dv = [(NSNumber *)v doubleValue];
                    mm[[k description]] = isfinite(dv) ? v : [v description];
                } else if ([v isKindOfClass:[NSString class]]) {
                    mm[[k description]] = v;
                } else {
                    mm[[k description]] = [v description];
                }
            }
            d[@"preprocessorMacros"] = mm;
        }
        if ([o respondsToSelector:@selector(libraries)] && o.libraries.count) d[@"libraries"] = dylib_list(o.libraries);
    } @catch (NSException *e) {
        d[@"error"] = e.reason ?: @"exception";
    }
    return d;
}

static void set_prov(id obj, NSDictionary *prov) {
    if (obj && prov) objc_setAssociatedObject(obj, kProv, prov, OBJC_ASSOCIATION_RETAIN);
}
static NSDictionary *get_prov(id obj) { return obj ? objc_getAssociatedObject(obj, kProv) : nil; }

static BOOL verify_existing_lib_in_dir(int dirfd, const char *fname, NSData *data) {
    struct stat st;
    if (fstatat(dirfd, fname, &st, AT_SYMLINK_NOFOLLOW) != 0 ||
        !S_ISREG(st.st_mode) || st.st_uid != geteuid() || st.st_nlink != 1 ||
        (st.st_mode & 0777) != 0600 || st.st_size < 0 ||
        (uint64_t)st.st_size != (uint64_t)data.length) {
        return NO;
    }
    int rfd;
    do { rfd = openat(dirfd, fname, O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC); } while (rfd < 0 && errno == EINTR);
    if (rfd < 0) return NO;
    struct stat rst;
    if (fstat(rfd, &rst) != 0 ||
        !S_ISREG(rst.st_mode) || rst.st_uid != geteuid() || rst.st_nlink != 1 ||
        (rst.st_mode & 0777) != 0600 || rst.st_size < 0 ||
        (uint64_t)rst.st_size != (uint64_t)data.length) {
        close(rfd);
        return NO;
    }
    int fl = fcntl(rfd, F_GETFL);
    if (fl < 0 || fcntl(rfd, F_SETFL, fl & ~O_NONBLOCK) < 0) {
        close(rfd);
        return NO;
    }
    const uint8_t *expected = (const uint8_t *)data.bytes;
    size_t total = 0, want = data.length;
    uint8_t buf[16384];
    BOOL match = (expected != NULL || want == 0);
    while (match) {
        ssize_t n = read(rfd, buf, sizeof(buf));
        if (n < 0) {
            if (errno == EINTR) continue;
            match = NO;
            break;
        }
        if (n == 0) break;
        if ((size_t)n > want - total || memcmp(buf, expected + total, (size_t)n) != 0) {
            match = NO;
            break;
        }
        total += (size_t)n;
    }
    close(rfd);
    return match && total == want;
}

static NSString *save_lib_data(NSData *data) {
    if (!data.length || !data.bytes || !g_libdir) return nil;
    unsigned char h[CC_SHA256_DIGEST_LENGTH];
    CC_SHA256_CTX ctx;
    CC_SHA256_Init(&ctx);
    const uint8_t *hashPtr = (const uint8_t *)data.bytes;
    size_t hashRem = data.length;
    while (hashRem > 0) {
        CC_LONG chunk = hashRem > (size_t)0x40000000U ? (CC_LONG)0x40000000U : (CC_LONG)hashRem;
        CC_SHA256_Update(&ctx, hashPtr, chunk);
        hashPtr += (size_t)chunk;
        hashRem -= (size_t)chunk;
    }
    CC_SHA256_Final(h, &ctx);
    [[NSFileManager defaultManager] createDirectoryAtPath:g_libdir withIntermediateDirectories:YES
                                               attributes:@{NSFilePosixPermissions: @0700} error:nil];
    const char *libdirFs = g_libdir.fileSystemRepresentation;
    if (!libdirFs || !*libdirFs) return nil;
    int dirfd;
    do { dirfd = open(libdirFs, O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC); } while (dirfd < 0 && errno == EINTR);
    if (dirfd < 0) return nil;
    struct stat dst;
    if (fstat(dirfd, &dst) != 0 ||
        !S_ISDIR(dst.st_mode) || dst.st_uid != geteuid() || (dst.st_mode & 0022) != 0) {
        close(dirfd);
        return nil;
    }
    NSString *hashHex = hex(h, 12);
    NSString *fnameNS = [hashHex stringByAppendingString:@".metallib"];
    const char *fname = fnameNS.UTF8String;
    NSString *p = [g_libdir stringByAppendingPathComponent:fnameNS];
    if (!fname || !*fname) {
        close(dirfd);
        return nil;
    }
    struct stat st;
    int pExists = fstatat(dirfd, fname, &st, AT_SYMLINK_NOFOLLOW);
    if (pExists == 0) {
        BOOL ok = verify_existing_lib_in_dir(dirfd, fname, data);
        close(dirfd);
        return ok ? p : nil;
    }
    if (errno != ENOENT) {
        close(dirfd);
        return nil;
    }
    char tmpName[128];
    int fd = -1;
    for (int attempt = 0; attempt < 16; attempt++) {
        uint8_t rnd[6];
        arc4random_buf(rnd, sizeof(rnd));
        int tn = snprintf(tmpName, sizeof(tmpName), ".%s.metallib.%02x%02x%02x%02x%02x%02x",
                          hashHex.UTF8String ?: "lib", rnd[0], rnd[1], rnd[2], rnd[3], rnd[4], rnd[5]);
        if (tn <= 0 || (size_t)tn >= sizeof(tmpName)) {
            close(dirfd);
            return nil;
        }
        do {
            fd = openat(dirfd, tmpName, O_CREAT | O_EXCL | O_WRONLY | O_NOFOLLOW | O_CLOEXEC, 0600);
        } while (fd < 0 && errno == EINTR);
        if (fd >= 0) break;
        if (errno != EEXIST) {
            BOOL ok = verify_existing_lib_in_dir(dirfd, fname, data);
            close(dirfd);
            return ok ? p : nil;
        }
    }
    if (fd < 0) {
        BOOL ok = verify_existing_lib_in_dir(dirfd, fname, data);
        close(dirfd);
        return ok ? p : nil;
    }
    BOOL wok = (fchmod(fd, 0600) == 0);
    const uint8_t *ptr = (const uint8_t *)data.bytes;
    size_t rem = data.length;
    while (wok && rem > 0) {
        ssize_t nw = write(fd, ptr, rem);
        if (nw < 0) {
            if (errno == EINTR) continue;
            wok = NO;
            break;
        }
        ptr += (size_t)nw;
        rem -= (size_t)nw;
    }
    if (close(fd) != 0) wok = NO;
    if (wok && renameat(dirfd, tmpName, dirfd, fname) != 0) wok = NO;
    if (!wok) {
        (void)unlinkat(dirfd, tmpName, 0);
        BOOL ok = verify_existing_lib_in_dir(dirfd, fname, data);
        close(dirfd);
        return ok ? p : nil;
    }
    close(dirfd);
    return p;
}

// Library manifest: {"phase": "library", "path", "size", "mtime_ns", "sha256"} in the meta file,
// once per metallib file per process, so that the analysis can refuse a file that changed since
// (lean/AIRLean/Rec/Recording.lean). Libraries passed as data are saved by hash instead (save_lib_data);
// libraries without a regular file (the dyld shared cache) get no line. MEASURED: hashing
// MLX's 214 MB mlx.metallib takes 0.15 s on M4, once per process.
static NSMutableSet *g_libfiles;      // paths that have a manifest line (or are being hashed)
static NSMutableArray *g_liblines;    // the manifest lines, written again by mtlrec_rotate
static void manifest_library(NSString *path) {
    if (!g_meta_on || ![path isKindOfClass:[NSString class]] || !path.length) return;
    LOCK;
    BOOL seen = [g_libfiles containsObject:path];
    if (!seen) [g_libfiles addObject:path];
    UNLOCK;
    if (seen) return;
    // read, not mapped: a file truncated while mapped would crash the program (SIGBUS)
    const char *pathFs = path.fileSystemRepresentation;
    if (!pathFs || !*pathFs) return;
    int fd;
    do { fd = open(pathFs, O_RDONLY | O_CLOEXEC | O_NONBLOCK); } while (fd < 0 && errno == EINTR);
    struct stat st;
    if (fd < 0 || fstat(fd, &st) != 0 || !S_ISREG(st.st_mode)) {
        BOOL retryable = (fd < 0 && errno != ENOENT && errno != ENOTDIR && errno != EACCES);
        if (fd >= 0) close(fd);
        if (retryable) { LOCK; [g_libfiles removeObject:path]; UNLOCK; }
        return;
    }
    int fl = fcntl(fd, F_GETFL);
    if (fl < 0 || fcntl(fd, F_SETFL, fl & ~O_NONBLOCK) < 0) {
        close(fd);
        LOCK; [g_libfiles removeObject:path]; UNLOCK;
        return;
    }
    enum { CHUNK = 1 << 22 };
    unsigned char *buf = malloc(CHUNK);
    CC_SHA256_CTX ctx;
    CC_SHA256_Init(&ctx);
    unsigned long long size = 0;
    ssize_t n = -1;
    while (buf) {
        n = read(fd, buf, CHUNK);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) break;
        CC_SHA256_Update(&ctx, buf, (CC_LONG)n);
        size += (unsigned long long)n;
    }
    free(buf);
    close(fd);
    if (n != 0) { LOCK; [g_libfiles removeObject:path]; UNLOCK; return; }
    unsigned char h[CC_SHA256_DIGEST_LENGTH];
    CC_SHA256_Final(h, &ctx);
    NSDictionary *line = @{@"phase": @"library", @"path": path, @"size": @(size),
                           @"mtime_ns": @((long long)st.st_mtimespec.tv_sec * 1000000000LL + st.st_mtimespec.tv_nsec),
                           @"sha256": hex(h, sizeof h)};
    LOCK; [g_liblines addObject:line]; write_line(&g_meta, line); UNLOCK;
}

static NSDictionary *with_caller(NSDictionary *prov, NSString *img);
static void lib_created(id lib, NSDictionary *prov, NSString *img) {
    if (!lib) return;
    if (!prov[@"library_origin"]) manifest_library(prov[@"library_path"]);
    set_prov(lib, with_caller(prov, img));
    hook_library_class(object_getClass(lib));
}

// function provenance = library provenance + name + constants
static NSDictionary *resolve_function_constants(id fn, id lib, NSString *name, NSDictionary *constsByKey) {
    if (!constsByKey.count) return nil;
    BOOL hasNamed = NO;
    for (NSString *k in constsByKey) if ([k hasPrefix:@"name:"]) { hasNamed = YES; break; }
    NSDictionary<NSString *, MTLFunctionConstant *> *fcd = nil;
    if (hasNamed) {
        @try { fcd = [(id<MTLFunction>)fn functionConstantsDictionary]; } @catch (NSException *e) {}
        if (!fcd.count && lib && name.length && [lib respondsToSelector:@selector(newFunctionWithName:)]) {
            BOOL prev_ours = t_ours; t_ours = YES; t_depth++;
            @try {
                id<MTLFunction> unspec = [(id<MTLLibrary>)lib newFunctionWithName:name];
                if (unspec) fcd = [unspec functionConstantsDictionary];
            } @catch (NSException *e) {}
            @finally { t_ours = prev_ours; t_depth--; }
        }
    }
    // Apply name: entries before numeric indices so explicit atIndex: always wins.
    NSMutableDictionary *out = [NSMutableDictionary dictionary];
    for (NSString *k in constsByKey) {
        if (![k hasPrefix:@"name:"]) continue;
        MTLFunctionConstant *c = fcd[[k substringFromIndex:5]];
        out[c ? [NSString stringWithFormat:@"%lu", (unsigned long)c.index] : k] = constsByKey[k];
    }
    for (NSString *k in constsByKey) if (![k hasPrefix:@"name:"]) out[k] = constsByKey[k];
    return out;
}

static void fn_created(id fn, id lib, NSString *name, NSDictionary *constsByKey) {
    if (!fn) return;
    NSMutableDictionary *p = [NSMutableDictionary dictionary];
    NSDictionary *lp = get_prov(lib);
    if (lp) [p addEntriesFromDictionary:lp];
    p[@"kernel"] = name ?: ([fn name] ?: @"");
    if (constsByKey.count) {
        p[@"function_constants"] = resolve_function_constants(fn, lib, p[@"kernel"], constsByKey);
    }
    set_prov(fn, p);
    hook_fn_class(object_getClass(fn));
}

// The code a pipeline runs, for dedupe_signature: a hash of its source or else its library
// file (lean/AIRLean/Rec/Recording.lean), and its function constants (index, type, raw bytes); its
// linked functions are added by pso_desc_created. nil when unknown: its launches are never
// skipped. Once per pipeline, only with MTLREC_DEDUPE_N.
static BOOL kernel_is_kept(NSString *k) {
    if (!k.length) return NO;
    if (g_keep_kernels && [g_keep_kernels containsObject:k]) return YES;
    if (g_keep_patterns) {
        const char *ks = k.UTF8String;
        if (ks) {
            for (NSString *pat in g_keep_patterns) {
                const char *ps = pat.UTF8String;
                if (ps && fnmatch(ps, ks, FNM_CASEFOLD) == 0) return YES;
            }
        }
    }
    return NO;
}

static NSString *json_sha256(id obj) {
    if (!obj) return nil;
    NSData *j = nil;
    @try {
        j = [NSJSONSerialization dataWithJSONObject:obj
                                            options:(NSJSONWritingSortedKeys | NSJSONWritingWithoutEscapingSlashes)
                                              error:nil];
    } @catch (NSException *ex) { return nil; }
    if (!j) return nil;
    unsigned char h[CC_SHA256_DIGEST_LENGTH];
    CC_SHA256(j.bytes, (CC_LONG)j.length, h);
    return hex(h, sizeof h);
}

static NSString *code_key(NSDictionary *p) {
    NSMutableString *k = [NSMutableString string];
    NSString *src = p[@"source"], *lib = p[@"library_path"];
    if ([src isKindOfClass:[NSString class]] && src.length) {
        NSData *b = [src dataUsingEncoding:NSUTF8StringEncoding];
        if (!b) return nil;
        unsigned char h[CC_SHA256_DIGEST_LENGTH];
        CC_SHA256(b.bytes, (CC_LONG)b.length, h);
        [k appendFormat:@"src:%@", hex(h, sizeof h)];
    } else if ([lib isKindOfClass:[NSString class]] && lib.length) {
        [k appendFormat:@"lib:%@", lib];
    } else {
        return nil;
    }
    NSDictionary *opts = p[@"compile_options"];
    if ([opts isKindOfClass:[NSDictionary class]] && opts.count) {
        NSString *oh = json_sha256(opts);
        if (!oh) return nil;
        [k appendFormat:@"|opts:%@", oh];
    }
    NSArray *pre = p[@"preloaded_libraries"];
    if ([pre isKindOfClass:[NSArray class]] && pre.count) {
        NSString *ph = json_sha256(pre);
        if (!ph) return nil;
        [k appendFormat:@"|pre:%@", ph];
    }
    NSDictionary *fc = p[@"function_constants"];
    for (NSString *i in [fc.allKeys sortedArrayUsingSelector:@selector(compare:)])
        [k appendFormat:@"|c%@:%@:%@", i, fc[i][@"type"], fc[i][@"raw"]];
    return k;
}

// The image that called a hooked library or pipeline method, when it lies under /System/ and is
// not Metal itself: Apple code that creates its own libraries and pipelines
// (lean/AIRLean/Rec/Recording.lean). `ra` is the hook's __builtin_return_address(0): objc_msgSend
// and the block trampoline jump to the hook, so it is the caller's return address.
static NSString *system_caller(void *ra) {
    Dl_info info;
    if (!ra || !dladdr(ra, &info) || !info.dli_fname || strncmp(info.dli_fname, "/System/", 8)) return nil;
    if (strstr(info.dli_fname, "/Metal.framework/") || strstr(info.dli_fname, "/MetalTools.framework/")
        || !strncmp(info.dli_fname, "/System/Library/Extensions/", 27)) return nil;   // the API, its layers, the driver
    return @(info.dli_fname);
}
#define CALLER NSString *_img = outer ? system_caller(__builtin_return_address(0)) : nil
// The image outside /System/ that called a hooked method (libtorch passing its metallib as data):
// airlean/analyze.py / lean/AIRLean/Rec/Recording.lean consumer tracks the loader image. nil for /System/ callers.
static NSString *loader_image(void *ra) {
    Dl_info info;
    if (!ra || !dladdr(ra, &info) || !info.dli_fname || !strncmp(info.dli_fname, "/System/", 8)) return nil;
    return @(info.dli_fname);
}
static NSDictionary *with_caller(NSDictionary *prov, NSString *img) {
    if (!img) return prov;
    NSMutableDictionary *p = [prov mutableCopy];
    p[@"caller_image"] = img;
    return p;
}

static NSError *err_from_out(void *err) {
    if (!err) return nil;
    id obj = *(__unsafe_unretained id *)err;
    return [obj isKindOfClass:[NSError class]] ? (NSError *)obj : nil;
}

static void record_build_failure(NSString *kind, NSString *api, NSString *name,
                                 NSString *lib_path, NSString *img, NSError *err) {
    if (!g_meta_on) return;
    NSMutableDictionary *d = [@{@"phase": @"build-failed", @"kind": kind ?: @"", @"api": api ?: @""} mutableCopy];
    if (name.length) d[@"name"] = name;
    if (lib_path.length) d[@"library_path"] = lib_path;
    if (img.length) d[@"caller_image"] = img;
    if (err) {
        NSString *desc = err.localizedDescription ?: @"";
        if (desc.length > 2048) {
            NSUInteger cut = 2048;
            if (CFStringIsSurrogateHighCharacter([desc characterAtIndex:cut - 1])) cut--;
            desc = [desc substringToIndex:cut];
        }
        d[@"error"] = desc;
        if (err.domain) d[@"domain"] = err.domain;
        d[@"code"] = @(err.code);
    }
    long seq = atomic_load_explicit(&g_seq, memory_order_relaxed);
    d[@"seq"] = @(seq);
    write_line(&g_meta, d);
}

static void pso_failed(NSString *api, id fn, NSString *img, NSError *err) {
    NSDictionary *fp = fn ? get_prov(fn) : nil;
    NSString *name = [fp[@"kernel"] isKindOfClass:[NSString class]] ? fp[@"kernel"] : nil;
    if (!name.length && fn) {
        @try { name = [(id<MTLFunction>)fn name]; } @catch (NSException *ex) {}
    }
    NSString *lp = [fp[@"library_path"] isKindOfClass:[NSString class]] ? fp[@"library_path"] : nil;
    NSString *ci = [fp[@"caller_image"] isKindOfClass:[NSString class]] ? fp[@"caller_image"] : img;
    record_build_failure(@"pipeline", api, name, lp, ci, err);
}

static void fn_failed(NSString *api, id lib, NSString *name, NSError *err) {
    NSDictionary *lp = lib ? get_prov(lib) : nil;
    NSString *path = [lp[@"library_path"] isKindOfClass:[NSString class]] ? lp[@"library_path"] : nil;
    NSString *ci = [lp[@"caller_image"] isKindOfClass:[NSString class]] ? lp[@"caller_image"] : nil;
    record_build_failure(@"function", api, name, path, ci, err);
}

static NSDictionary *pso_pipeline_stats(id pso) {
    if (!pso) return nil;
    NSMutableDictionary *stats = [NSMutableDictionary dictionaryWithCapacity:3];
    @try {
        if ([pso respondsToSelector:@selector(maxTotalThreadsPerThreadgroup)]) {
            NSUInteger m = [(id<MTLComputePipelineState>)pso maxTotalThreadsPerThreadgroup];
            if (m > 0) stats[@"max_total_threads_per_threadgroup"] = @(m);
        }
        if ([pso respondsToSelector:@selector(threadExecutionWidth)]) {
            NSUInteger w = [(id<MTLComputePipelineState>)pso threadExecutionWidth];
            if (w > 0) stats[@"thread_execution_width"] = @(w);
        }
        if ([pso respondsToSelector:@selector(staticThreadgroupMemoryLength)]) {
            NSUInteger s = [(id<MTLComputePipelineState>)pso staticThreadgroupMemoryLength];
            stats[@"static_threadgroup_memory_length"] = @(s);
        }
    } @catch (NSException *ex) { (void)ex; }
    return stats.count ? [stats copy] : nil;
}

static void pso_created_base(id pso, id fn, NSString *img, BOOL captureSlots) {
    if (!pso) return;
    NSMutableDictionary *p = [NSMutableDictionary dictionary];
    NSDictionary *fp = get_prov(fn);
    if (fp) [p addEntriesFromDictionary:fp];
    if (!p[@"kernel"]) p[@"kernel"] = [(id<MTLFunction>)fn name] ?: @"";
    if (img && !p[@"caller_image"]) p[@"caller_image"] = img;
    NSDictionary *ps = pso_pipeline_stats(pso);
    if (ps) p[@"pipeline_stats"] = ps;
    if (g_dedupe_n > 0 || g_max_bytes > 0) p[@"code_key"] = code_key(p) ?: [NSNull null];
    set_prov(pso, p);
    hook_pso_class(object_getClass(pso));   // visible function tables and derived pipelines
    register_pso_rid(pso);
    if (captureSlots) pso_capture_res_slots(pso, fn, nil, nil);
}
static void pso_created(id pso, id fn, NSString *img) {
    pso_created_base(pso, fn, img, YES);
}
static BOOL store_text_blob(NSString *s) {
    NSData *u = [s dataUsingEncoding:NSUTF8StringEncoding];
    return u && store_blob(u.bytes, u.length) != nil;
}
static void ensure_linked_blob(id pso, NSDictionary *prov, NSMutableDictionary *d) {
    if (!prov || !d || !g_blobs_on) return;
    NSArray *nestedTexts = prov[@"_nested_texts"];
    NSData *j = prov[@"linked_blob_data"];
    if (!j && !nestedTexts.count) return;
    long cur_gen = atomic_load_explicit(&g_gen, memory_order_acquire);
    NSNumber *bgen = prov[@"linked_blob_gen"];
    if (bgen && bgen.longValue == cur_gen) return;
    long store_gen = atomic_load_explicit(&g_gen, memory_order_acquire);
    BOOL allOk = YES;
    for (NSString *txt in nestedTexts)
        if ([txt isKindOfClass:[NSString class]] && txt.length >= 1024 && !store_text_blob(txt)) { allOk = NO; break; }
    NSString *bid = nil;
    if (j && prov[@"linked_blob"]) {
        bid = store_blob(j.bytes, j.length);
        if (bid) d[@"linked_blob"] = bid; else allOk = NO;
    }
    if (allOk && pso) {
        NSMutableDictionary *up = [prov mutableCopy];
        if (bid) up[@"linked_blob"] = bid;
        up[@"linked_blob_gen"] = @(store_gen);
        set_prov(pso, up);
    }
}

// Linked and stitched functions: enough to rebuild the pipeline for a
// replay (lean/ffi/metal_host.m) and to link the functions' AIR (lean/AIRLean/Rec/Recording.lean). An entry
// is the function's name plus its library's provenance; `libs` collects the libraries (path, or
// the /System/ image that created them), for lean/AIRLean/Rec/Recording.lean. *complete is
// cleared when a function cannot be rebuilt: its library has no source, no path, no graphs.
static NSDictionary *fn_entry_collect(id fn, BOOL *complete, NSMutableOrderedSet *libs, NSMutableSet *texts) {
    NSDictionary *fp = get_prov(fn);
    NSMutableDictionary *e = [NSMutableDictionary dictionary];
    e[@"name"] = [(id<MTLFunction>)fn name] ?: @"";
    for (NSString *k in @[@"library_kind", @"library_path", @"library_origin", @"compile_options",
                          @"function_constants", @"stitched", @"dag", @"dag_blob", @"dag_functions"])
        if (fp[k]) e[k] = fp[k];
    // a function made from a descriptor with a specializedName: `name` is that, `function` the
    // library's function it specialises
    if ([fp[@"kernel"] isKindOfClass:[NSString class]] && ![fp[@"kernel"] isEqual:e[@"name"]]) e[@"function"] = fp[@"kernel"];
    if ([fp[@"source"] isKindOfClass:[NSString class]]) {
        NSString *src = fp[@"source"];
        put_source(e, src);
        if (texts && src.length >= 1024) [texts addObject:src];
    }
    if ([fp[@"_raw_dag"] isKindOfClass:[NSString class]]) {
        NSString *rd = fp[@"_raw_dag"];
        if (texts && rd.length >= 1024) [texts addObject:rd];
        if (e[@"dag_blob"]) (void)store_text_blob(rd);
    }
    if ([fp[@"_nested_texts"] isKindOfClass:[NSArray class]])
        for (NSString *nt in fp[@"_nested_texts"])
            if ([nt isKindOfClass:[NSString class]] && nt.length >= 1024) {
                if (texts) [texts addObject:nt];
                (void)store_text_blob(nt);
            }
    if ([fp[@"library_path"] isKindOfClass:[NSString class]]) [libs addObject:fp[@"library_path"]];
    if (fp[@"caller_image"]) [libs addObject:fp[@"caller_image"]];
    for (id l in fp[@"linked_libraries"]) [libs addObject:l];
    if (!e[@"source"] && !e[@"source_blob"] && ![fp[@"library_path"] isKindOfClass:[NSString class]]
        && !fp[@"stitched"] && !fp[@"dag_functions"])
        *complete = NO;
    return e;
}

// A library MPS builds with the private -[MTLDevice newLibraryWithDAG:functions:error:] from a
// description of how to combine `fns` (an NSString; MPS's own linked functions come from such
// libraries): the description and the functions, so that a replay can build it again the same way.
static NSDictionary *dag_prov(id dag, NSArray *fns) {
    BOOL complete = [dag isKindOfClass:[NSString class]];
    NSMutableOrderedSet *libs = [NSMutableOrderedSet orderedSet];
    NSMutableArray *entries = [NSMutableArray array];
    NSMutableSet *texts = [NSMutableSet set];
    long dgen = atomic_load_explicit(&g_gen, memory_order_acquire);
    for (id fn in fns) [entries addObject:fn_entry_collect(fn, &complete, libs, texts)];
    NSMutableDictionary *p = [@{@"library_kind": @"unknown", @"library_origin": @"dag",
                                @"linked_libraries": libs.array} mutableCopy];
    if (complete) {
        NSString *dagCopy = [(NSString *)dag copy];
        put_text(p, @"dag", dagCopy);
        p[@"_raw_dag"] = dagCopy;
        if (dagCopy.length >= 1024) [texts addObject:dagCopy];
        p[@"dag_functions"] = entries;
        if (texts.count) {
            p[@"_nested_texts"] = [texts allObjects];
            p[@"linked_blob_gen"] = @(dgen);
        }
    }
    return p;
}

// A stitching graph with its function nodes numbered, the graph's `nodes` first (n_nodes of
// them), then the output node when it is not one of them: {"name", "nodes": [{"name", "args":
// [{"input": i} | {"node": n}], "deps": [n]}], "n_nodes", "output": n, "attributes": [class
// names]}. nil when a node is of an unknown kind.
static NSDictionary *graph_dict(MTLFunctionStitchingGraph *g) {
    NSMutableArray *all = [NSMutableArray arrayWithArray:g.nodes ?: @[]];
    MTLFunctionStitchingFunctionNode *outn = g.outputNode;
    if (outn && [all indexOfObjectIdenticalTo:outn] == NSNotFound) [all addObject:outn];
    NSMutableArray *nodes = [NSMutableArray array];
    for (MTLFunctionStitchingFunctionNode *n in all) {
        NSMutableArray *args = [NSMutableArray array], *deps = [NSMutableArray array];
        for (id a in n.arguments) {
            NSUInteger i = [all indexOfObjectIdenticalTo:a];
            if ([a isKindOfClass:[MTLFunctionStitchingInputNode class]])
                [args addObject:@{@"input": @(((MTLFunctionStitchingInputNode *)a).argumentIndex)}];
            else if (i != NSNotFound) [args addObject:@{@"node": @(i)}];
            else return nil;
        }
        for (id a in n.controlDependencies) {
            NSUInteger i = [all indexOfObjectIdenticalTo:a];
            if (i == NSNotFound) return nil;
            [deps addObject:@(i)];
        }
        [nodes addObject:@{@"name": n.name ?: @"", @"args": args, @"deps": deps}];
    }
    NSMutableArray *attrs = [NSMutableArray array];
    for (id a in g.attributes) [attrs addObject:NSStringFromClass([a class])];
    return @{@"name": g.functionName ?: @"", @"nodes": nodes, @"n_nodes": @(g.nodes.count),
             @"output": outn ? @([all indexOfObjectIdenticalTo:outn]) : [NSNull null], @"attributes": attrs};
}

static NSDictionary *stitched_prov(MTLStitchedLibraryDescriptor *desc) {
    BOOL complete = YES;
    NSMutableOrderedSet *libs = [NSMutableOrderedSet orderedSet];
    NSMutableArray *fns = [NSMutableArray array], *graphs = [NSMutableArray array];
    NSMutableSet *texts = [NSMutableSet set];
    long sgen = atomic_load_explicit(&g_gen, memory_order_acquire);
    for (id fn in desc.functions) [fns addObject:fn_entry_collect(fn, &complete, libs, texts)];
    for (MTLFunctionStitchingGraph *g in desc.functionGraphs) {
        NSDictionary *gd = graph_dict(g);
        if (!gd) complete = NO;
        else [graphs addObject:gd];
    }
    NSMutableDictionary *p = [@{@"library_kind": @"unknown", @"library_origin": @"stitched",
                                @"linked_libraries": libs.array} mutableCopy];
    if (complete) {
        p[@"stitched"] = @{@"functions": fns, @"graphs": graphs};
        if (texts.count) {
            p[@"_nested_texts"] = [texts allObjects];
            p[@"linked_blob_gen"] = @(sgen);
        }
    }
    return p;
}

// A pipeline from a descriptor: its linked functions (the origin note says whether all of them
// can be rebuilt) and whether it may come from binary archives (shader validation may
// not instrument a pipeline taken from an archive).
static void pso_desc_created(id pso, MTLComputePipelineDescriptor *desc, NSString *img) {
    pso_created_base(pso, desc.computeFunction, img, NO);
    MTLLinkedFunctions *lf = desc.linkedFunctions;
    BOOL linked = lf.functions.count || lf.binaryFunctions.count || lf.privateFunctions.count || lf.groups.count;
    NSUInteger archives = desc.binaryArchives.count;
    NSArray *preloaded = desc.preloadedLibraries;
    NSMutableDictionary *popts = [NSMutableDictionary dictionary];
    BOOL hasStageIn = NO;
    @try {
        if (desc.maxTotalThreadsPerThreadgroup > 0)
            popts[@"maxTotalThreadsPerThreadgroup"] = @(desc.maxTotalThreadsPerThreadgroup);
        if (desc.threadGroupSizeIsMultipleOfThreadExecutionWidth)
            popts[@"threadGroupSizeIsMultipleOfThreadExecutionWidth"] = @YES;
        if ([desc respondsToSelector:@selector(maxCallStackDepth)] && desc.maxCallStackDepth > 1)
            popts[@"maxCallStackDepth"] = @(desc.maxCallStackDepth);
        if ([desc respondsToSelector:@selector(supportIndirectCommandBuffers)] && desc.supportIndirectCommandBuffers)
            popts[@"supportIndirectCommandBuffers"] = @YES;
        MTLStageInputOutputDescriptor *sid = desc.stageInputDescriptor;
        if (sid) {
            for (NSUInteger i = 0; i < 31; i++) {
                MTLAttributeDescriptor *ad = sid.attributes[i];
                if (ad && ad.format != MTLAttributeFormatInvalid) { hasStageIn = YES; break; }
            }
        }
    } @catch (NSException *ex) {}
    pso_capture_res_slots(pso, desc.computeFunction, desc, nil);
    if (!linked && !archives && !preloaded.count && !popts.count && !hasStageIn) return;
    NSMutableDictionary *p = [get_prov(pso) mutableCopy];
    if (popts.count) p[@"pipeline_options"] = popts;
    if (archives) p[@"binary_archives"] = @(archives);
    if (preloaded.count) {
        p[@"preloaded_libraries"] = dylib_list(preloaded);
        if (p[@"code_key"]) {
            NSString *ph = json_sha256(p[@"preloaded_libraries"]);
            p[@"code_key"] = ph && [p[@"code_key"] isKindOfClass:[NSString class]]
                ? [p[@"code_key"] stringByAppendingFormat:@"|pre:%@", ph] : [NSNull null];
        }
    }
    if (linked) {
        hook_pso_class(object_getClass(pso));   // its visible function tables
        BOOL complete = lf.binaryFunctions.count == 0;     // compiled elsewhere: nothing to rebuild
        NSMutableOrderedSet *libs = [NSMutableOrderedSet orderedSetWithArray:
            [p[@"linked_libraries"] isKindOfClass:[NSArray class]] ? p[@"linked_libraries"] : @[]];
        NSMutableArray *fns = [NSMutableArray array];
        NSMutableSet *nestedTexts = [NSMutableSet setWithArray:
            [p[@"_nested_texts"] isKindOfClass:[NSArray class]] ? p[@"_nested_texts"] : @[]];
        long lgen = atomic_load_explicit(&g_gen, memory_order_acquire);
        for (id fn in lf.functions) [fns addObject:fn_entry_collect(fn, &complete, libs, nestedTexts)];
        for (id fn in lf.privateFunctions) {
            NSMutableDictionary *e = [fn_entry_collect(fn, &complete, libs, nestedTexts) mutableCopy];
            e[@"private"] = @YES;
            [fns addObject:e];
        }
        NSMutableDictionary *groups = [NSMutableDictionary dictionary];
        for (NSString *k in lf.groups) {
            NSMutableArray *names = [NSMutableArray array];
            for (id fn in lf.groups[k]) [names addObject:[(id<MTLFunction>)fn name] ?: @""];
            groups[k] = names;
        }
        // once per pipeline in the blob store: MPS links over a hundred functions with their
        // DAGs (about 130 KB of JSON), which every launch line would repeat
        NSMutableDictionary *spec = [NSMutableDictionary dictionaryWithObject:fns forKey:@"linked_functions"];
        if (groups.count) spec[@"linked_groups"] = groups;
        NSData *j = nil;
        if (g_blobs_on) {
            @try {
                j = [NSJSONSerialization dataWithJSONObject:spec options:NSJSONWritingSortedKeys error:nil];
            } @catch (NSException *ex) {
                j = nil;
            }
        }
        NSString *bid = j ? store_blob(j.bytes, j.length) : nil;
        if (bid) {
            p[@"linked_blob"] = bid;
            p[@"linked_blob_data"] = j;
            p[@"linked_blob_gen"] = @(lgen);
        } else {
            [p addEntriesFromDictionary:spec];
            if (nestedTexts.count) p[@"linked_blob_gen"] = @(lgen);
        }
        if (nestedTexts.count) p[@"_nested_texts"] = [nestedTexts allObjects];
        // the same function linked with other functions is other code (lean/AIRLean/Rec/Recording.lean);
        // clear code_key whenever !complete (e.g. binaryFunctions not serialized into spec)
        if (p[@"code_key"]) {
            NSString *lh = complete ? (bid ?: json_sha256(spec)) : nil;
            p[@"code_key"] = lh && [p[@"code_key"] isKindOfClass:[NSString class]]
                ? [p[@"code_key"] stringByAppendingFormat:@"|linked:%@", lh] : [NSNull null];
        }
        p[@"linked_libraries"] = libs.array;
        p[@"note"] = complete ? @"linked-functions" : @"linked-functions(unsupported)";
        if (!complete) note_unsupported(@"compute pipeline with linkedFunctions that cannot be rebuilt");
    }
    if (hasStageIn) {
        NSString *prevNote = [p[@"note"] isKindOfClass:[NSString class]] ? p[@"note"] : nil;
        p[@"note"] = prevNote.length ? [prevNote stringByAppendingString:@" stage-in(unsupported)"]
                                     : @"stage-in(unsupported)";
    }
    set_prov(pso, p);
}

// --------------------------------------------------------------------------- gpuResourceID registry
// Metal 4 argument tables bind textures, samplers, acceleration structures and function tables by
// MTLResourceID (64-bit handle). Apple Silicon allocates gpuResourceIDs in separate namespaces per
// resource kind (e.g. texture #1, acceleration structure #1, and VFT #1 can all have _impl == 1),
// so each kind gets its own weak map. Entries clean themselves up on resource dealloc via RecRidTag.
enum {
    RID_TEX = 0,
    RID_SMP = 1,
    RID_ACCEL = 2,
    RID_VFT = 3,
    RID_IFT = 4,
    RID_OTHER = 5,
    RID_KIND_COUNT = 6,
};
static NSMapTable *g_rid_maps[RID_KIND_COUNT];
static const void *kRidTag = &kRidTag;
static void hook_texture_class(Class c);

@interface RecRidTag : NSObject {
@public
    uint64_t rid;
    const void *ptr;
    int kind;
}
@end
@implementation RecRidTag
- (void)dealloc {
    uint64_t r = rid;
    const void *p = ptr;
    int k = kind;
    if (!r || k < 0 || k >= RID_KIND_COUNT) return;
    __attribute__((objc_precise_lifetime)) id cur = nil;
    LOCK;
    NSMapTable *m = g_rid_maps[k];
    if (m) {
        NSNumber *key = @(r);
        cur = [m objectForKey:key];
        if (!cur || (__bridge const void *)cur == p) [m removeObjectForKey:key];
    }
    UNLOCK;
}
@end

static void register_rid_kind(id obj, int kind) {
    if (!obj || kind < 0 || kind >= RID_KIND_COUNT) return;
    if (kind == RID_TEX) hook_texture_class(object_getClass(obj));
    if (objc_getAssociatedObject(obj, kRidTag)) return;
    uint64_t rid = 0;
    @try {
        if (@available(macOS 13.0, *)) {
            if ([obj respondsToSelector:@selector(gpuResourceID)]) {
                MTLResourceID r = [(id<MTLTexture>)obj gpuResourceID];
                rid = r._impl;
            }
        }
    } @catch (NSException *ex) { return; }
    if (!rid) return;
    LOCK;
    if (!objc_getAssociatedObject(obj, kRidTag)) {
        if (!g_rid_maps[kind]) g_rid_maps[kind] = [NSMapTable strongToWeakObjectsMapTable];
        RecRidTag *tag = [RecRidTag new];
        tag->rid = rid;
        tag->ptr = (__bridge const void *)obj;
        tag->kind = kind;
        objc_setAssociatedObject(obj, kRidTag, tag, OBJC_ASSOCIATION_RETAIN);
        [g_rid_maps[kind] setObject:obj forKey:@(rid)];
    }
    UNLOCK;
}

static void register_resource_obj(id obj) {
    if (!obj) return;
    if ([obj conformsToProtocol:@protocol(MTLTexture)]) {
        register_rid_kind(obj, RID_TEX);
    } else if ([obj conformsToProtocol:@protocol(MTLSamplerState)]) {
        register_rid_kind(obj, RID_SMP);
    } else if ([obj conformsToProtocol:@protocol(MTLAccelerationStructure)]) {
        register_rid_kind(obj, RID_ACCEL);
    } else if ([obj conformsToProtocol:@protocol(MTLVisibleFunctionTable)]) {
        register_rid_kind(obj, RID_VFT);
    } else if ([obj conformsToProtocol:@protocol(MTLIntersectionFunctionTable)]) {
        register_rid_kind(obj, RID_IFT);
    } else if (![obj conformsToProtocol:@protocol(MTLBuffer)] &&
               [obj respondsToSelector:@selector(gpuResourceID)]) {
        register_rid_kind(obj, RID_OTHER);
    }
}

static id __attribute__((unused)) lookup_rid_kind(uint64_t rid, int kind) {
    if (!rid || kind < 0 || kind >= RID_KIND_COUNT) return nil;
    id obj = nil;
    LOCK;
    NSMapTable *m = g_rid_maps[kind];
    if (m) obj = [m objectForKey:@(rid)];
    UNLOCK;
    return obj;
}

// --------------------------------------------------------------------------- render pipelines
// Graphics pipeline state provenance (vertex + fragment + stage-in vertexDescriptor, or
// object + mesh + fragment for mesh pipelines, plus attachment pixel formats).
static NSDictionary *render_fn_prov(id fn, NSString *img) {
    if (!fn) return nil;
    NSMutableDictionary *p = [NSMutableDictionary dictionary];
    NSDictionary *fp = get_prov(fn);
    if (fp) [p addEntriesFromDictionary:fp];
    if (!p[@"kernel"]) {
        NSString *nm = nil;
        @try { nm = [(id<MTLFunction>)fn name]; } @catch (NSException *ex) {}
        p[@"kernel"] = nm ?: @"";
    }
    if (!p[@"library_kind"]) p[@"library_kind"] = @"unknown";
    if (!p[@"compile_options"]) p[@"compile_options"] = @{};
    if (!p[@"function_constants"]) p[@"function_constants"] = @{};
    if (img && !p[@"caller_image"]) p[@"caller_image"] = img;
    return p;
}

static NSDictionary *vertex_descriptor_dict(MTLVertexDescriptor *vd) {
    if (!vd) return nil;
    NSMutableArray *attrs = [NSMutableArray array];
    NSMutableArray *lays = [NSMutableArray array];
    @try {
        for (NSUInteger i = 0; i < 31; i++) {
            MTLVertexAttributeDescriptor *a = vd.attributes[i];
            if (!a || a.format == MTLVertexFormatInvalid) continue;
            [attrs addObject:@{
                @"index": @(i),
                @"format": @((NSUInteger)a.format),
                @"offset": @(a.offset),
                @"buffer_index": @(a.bufferIndex),
            }];
        }
        for (NSUInteger i = 0; i < 31; i++) {
            MTLVertexBufferLayoutDescriptor *l = vd.layouts[i];
            if (!l || l.stride == 0) continue;
            [lays addObject:@{
                @"buffer_index": @(i),
                @"stride": @(l.stride),
                @"step_function": @((NSUInteger)l.stepFunction),
                @"step_rate": @(l.stepRate),
            }];
        }
    } @catch (NSException *ex) {}
    if (!attrs.count && !lays.count) return nil;
    return @{@"attributes": attrs, @"layouts": lays};
}

static void render_pso_created(id pso, MTLRenderPipelineDescriptor *desc, NSString *img) {
    if (!pso || !desc) return;
    NSMutableDictionary *p = [NSMutableDictionary dictionary];
    p[@"stage"] = @"render";
    NSDictionary *vp = render_fn_prov(desc.vertexFunction, img);
    NSDictionary *fp = render_fn_prov(desc.fragmentFunction, img);
    if (vp) p[@"vertex_function"] = vp;
    if (fp) p[@"fragment_function"] = fp;
    NSDictionary *primary = vp ?: fp;
    if (primary) {
        for (NSString *k in @[@"kernel", @"library_kind", @"library_path", @"source",
                              @"compile_options", @"function_constants", @"caller_image", @"loader_image"])
            if (primary[k]) p[k] = primary[k];
    }
    NSDictionary *vd = vertex_descriptor_dict(desc.vertexDescriptor);
    if (vd) p[@"vertex_descriptor"] = vd;
    NSMutableArray *colors = [NSMutableArray array];
    @try {
        for (NSUInteger i = 0; i < 8; i++) {
            MTLRenderPipelineColorAttachmentDescriptor *ca = desc.colorAttachments[i];
            if (!ca || ca.pixelFormat == MTLPixelFormatInvalid) continue;
            [colors addObject:@{@"index": @(i), @"pixel_format": @((NSUInteger)ca.pixelFormat)}];
        }
    } @catch (NSException *ex) {}
    NSMutableDictionary *pipe = [NSMutableDictionary dictionary];
    pipe[@"color_attachments"] = colors;
    pipe[@"depth_attachment_pixel_format"] = @((NSUInteger)desc.depthAttachmentPixelFormat);
    pipe[@"stencil_attachment_pixel_format"] = @((NSUInteger)desc.stencilAttachmentPixelFormat);
    pipe[@"raster_sample_count"] = @(desc.rasterSampleCount ?: 1);
    pipe[@"rasterization_enabled"] = @(desc.isRasterizationEnabled);
    pipe[@"input_primitive_topology"] = @((NSUInteger)desc.inputPrimitiveTopology);
    p[@"pipeline"] = pipe;
    set_prov(pso, p);
}

static void mesh_pso_created(id pso, id descObj, NSString *img) {
    if (!pso || !descObj) return;
    if (@available(macOS 13.0, *)) {
        MTLMeshRenderPipelineDescriptor *desc = (MTLMeshRenderPipelineDescriptor *)descObj;
        NSMutableDictionary *p = [NSMutableDictionary dictionary];
        p[@"stage"] = @"render";
        NSDictionary *op = render_fn_prov(desc.objectFunction, img);
        NSDictionary *mp = render_fn_prov(desc.meshFunction, img);
        NSDictionary *fp = render_fn_prov(desc.fragmentFunction, img);
        if (op) p[@"object_function"] = op;
        if (mp) p[@"mesh_function"] = mp;
        if (fp) p[@"fragment_function"] = fp;
        NSDictionary *primary = mp ?: (op ?: fp);
        if (primary) {
            for (NSString *k in @[@"kernel", @"library_kind", @"library_path", @"source",
                                  @"compile_options", @"function_constants", @"caller_image", @"loader_image"])
                if (primary[k]) p[k] = primary[k];
        }
        NSMutableArray *colors = [NSMutableArray array];
        @try {
            for (NSUInteger i = 0; i < 8; i++) {
                MTLRenderPipelineColorAttachmentDescriptor *ca = desc.colorAttachments[i];
                if (!ca || ca.pixelFormat == MTLPixelFormatInvalid) continue;
                [colors addObject:@{@"index": @(i), @"pixel_format": @((NSUInteger)ca.pixelFormat)}];
            }
        } @catch (NSException *ex) {}
        NSMutableDictionary *pipe = [NSMutableDictionary dictionary];
        pipe[@"color_attachments"] = colors;
        pipe[@"depth_attachment_pixel_format"] = @((NSUInteger)desc.depthAttachmentPixelFormat);
        pipe[@"stencil_attachment_pixel_format"] = @((NSUInteger)desc.stencilAttachmentPixelFormat);
        pipe[@"raster_sample_count"] = @(desc.rasterSampleCount ?: 1);
        pipe[@"rasterization_enabled"] = @(desc.isRasterizationEnabled);
        pipe[@"payload_memory_length"] = @(desc.payloadMemoryLength);
        pipe[@"max_total_threads_per_object_threadgroup"] = @(desc.maxTotalThreadsPerObjectThreadgroup);
        pipe[@"max_total_threads_per_mesh_threadgroup"] = @(desc.maxTotalThreadsPerMeshThreadgroup);
        p[@"pipeline"] = pipe;
        set_prov(pso, p);
    }
}
// --------------------------------------------------------------------------- function tables
// Visible function tables: a table made from a pipeline
// (newVisibleFunctionTableWithDescriptor:) keeps its size and the name of the linked function
// set at each entry (setFunction:atIndex:, setFunctions:withRange:, with a handle from
// functionHandleWithFunction:). A dispatch line lists the tables bound to its encoder,
// "function_tables": [{index, size, entries: [name | null]}], when every one is known (the
// origin keeps "function-table(unsupported)": a reader that knows the field drops it). The GPU
// reads a table when the dispatch runs: an entry set before a command buffer that uses the table
// has completed writes a meta "table-changed" line {seq, table: index} for each such dispatch.
@interface RecVft : NSObject {
@public
    __weak id pso;             // the pipeline that made it
    NSMutableArray *entries;   // function name | NSNull (not set)
    BOOL unknown;              // an entry was set from a handle the recorder did not see made
    NSMutableArray *uses;      // RecVftUse: dispatches whose command buffer may not have completed
}
@end
@implementation RecVft
@end
@interface RecVftUse : NSObject {
@public
    __weak RecCB *cb;
    long seq;
    NSUInteger index;
}
@end
@implementation RecVftUse
@end
static const void *kVft = &kVft;           // a table's RecVft; a function handle's function name
static const void *kVftBind = &kVftBind;   // a RecEnc's tables: NSNumber(buffer index) -> table
static void hook_vft_class(Class c);

static void vft_created(id table, id pso, NSUInteger n) {
    if (!table) return;
    RecVft *v = [RecVft new];
    v->pso = pso;
    v->unknown = (n > 4096);
    v->entries = [NSMutableArray arrayWithCapacity:v->unknown ? 0 : n];
    if (!v->unknown) for (NSUInteger i = 0; i < n; i++) [v->entries addObject:[NSNull null]];
    v->uses = [NSMutableArray array];
    objc_setAssociatedObject(table, kVft, v, OBJC_ASSOCIATION_RETAIN);
    hook_vft_class(object_getClass(table));
    register_rid_kind(table, RID_VFT);
}

// Pre/post table mutation: emit table-changed for unfinished CBs (pre) or concurrent attaches (post).
static void vft_mutate(id table, BOOL post, NSUInteger idx, id handle) {
    RecVft *v = objc_getAssociatedObject(table, kVft);
    if (!v) return;
    id name = post ? (handle ? objc_getAssociatedObject(handle, kVft) : [NSNull null]) : nil;
    NSMutableArray *lines = [NSMutableArray array];
    LOCK;
    if (post) { if (!name || idx >= v->entries.count) v->unknown = YES; else v->entries[idx] = name; }
    for (RecVftUse *u in v->uses) {
        RecCB *cb = u->cb;
        if (post || (cb && !atomic_load(&cb->finished)))
            [lines addObject:@{@"phase": @"table-changed", @"seq": @(u->seq), @"table": @(u->index)}];
    }
    [v->uses removeAllObjects];
    UNLOCK;
    for (NSDictionary *l in lines) write_line(&g_meta, l);
}

// Clear any visible function table bound at buffer index idx (when overwritten by a buffer/bytes/RT).
static void vft_unbind(RecEnc *e, NSUInteger idx) {
    if (!e) return;
    NSMutableDictionary *b = objc_getAssociatedObject(e, kVftBind);
    if (b) {
        [b removeObjectForKey:@(idx)];
        e->tables = b.count > 0;
    }
}

// The encoder state's table at buffer index idx (nil: none). Replaces any buffer/bytes/RT slot at idx.
static void vft_bind(RecEnc *e, id table, NSUInteger idx) {
    if (!e || idx >= MAXB) return;
    e->bufs[idx] = nil;
    e->buf_uids[idx] = 0;
    e->bytes[idx] = nil;
    e->nilset[idx] = NO;
    [e->rtSlots removeIndex:idx];
    [e->rtIftSlots removeIndex:idx];
    e->rtIft = (e->rtIftSlots.count > 0);
    [e->rtAccels removeObjectForKey:@(idx)];
    NSMutableDictionary *b = objc_getAssociatedObject(e, kVftBind);
    if (!b) {
        if (!table) { e->tables = NO; return; }
        b = [NSMutableDictionary dictionary];
        objc_setAssociatedObject(e, kVftBind, b, OBJC_ASSOCIATION_RETAIN);
    }
    b[@(idx)] = table;
    e->tables = b.count > 0;
}

// d["function_tables"]: the tables bound to e for dispatch `seq`, with their entries now; left
// out when one cannot be described (made by another pipeline, an entry from a handle the
// recorder did not see made, a table reached through useResource: an argument buffer, an
// encoder whose command buffer the recorder does not track).
static void put_function_tables(NSMutableDictionary *d, RecEnc *e, long seq) {
    NSDictionary *bound = objc_getAssociatedObject(e, kVftBind);
    for (id r in e->used) if ([r conformsToProtocol:@protocol(MTLVisibleFunctionTable)]) return;
    NSMutableArray *out = [NSMutableArray array];
    BOOL complete = YES;
    LOCK;
    for (NSNumber *k in [bound.allKeys sortedArrayUsingSelector:@selector(compare:)]) {
        RecVft *v = objc_getAssociatedObject(bound[k], kVft);
        // without its command buffer a later change of an entry could not be told apart
        if (!v || v->unknown || v->pso != e->pso || !e->cb) { complete = NO; break; }
        [out addObject:@{@"index": k, @"size": @(v->entries.count), @"entries": [v->entries copy]}];
        if (v->uses.count >= 64)   // forget the dispatches that completed
            [v->uses filterUsingPredicate:[NSPredicate predicateWithBlock:^BOOL(RecVftUse *u, NSDictionary * __unused _b) {
                RecCB *cb = u->cb; return cb && !cb->finished; }]];
        RecVftUse *u = [RecVftUse new];
        u->cb = e->cb; u->seq = seq; u->index = k.unsignedIntegerValue;
        [v->uses addObject:u];
    }
    UNLOCK;
    if (complete && out.count) d[@"function_tables"] = out;
}

static void hook_pso_class(Class c) {
    CLAIM_GUARD(@"pso", c);
    HOOK(c, "newVisibleFunctionTableWithDescriptor:", ^void *(id self, MTLVisibleFunctionTableDescriptor *desc) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id))_o)(self, _s, desc);
        if (outer && r) vft_created((__bridge id)r, self, desc.functionCount);
        LEAVE; return r;
    });
    HOOK(c, "newIntersectionFunctionTableWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id))_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_IFT);
        LEAVE; return r;
    });
    HOOK(c, "functionHandleWithFunction:", ^void *(id self, id fn) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id))_o)(self, _s, fn);
        if (outer && r && [(id<MTLFunction>)fn name])
            objc_setAssociatedObject((__bridge id)r, kVft, [(id<MTLFunction>)fn name], OBJC_ASSOCIATION_RETAIN);
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithAdditionalBinaryFunctions:error:", ^void *(id self, NSArray *fns, void *err) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, void *))_o)(self, _s, fns, err);
        if (outer && r) {
            id child = (__bridge id)r;
            NSMutableDictionary *p = [get_prov(self) mutableCopy] ?: [NSMutableDictionary dictionary];
            if (fns.count) {
                p[@"note"] = @"linked-functions(unsupported)";
                p[@"code_key"] = [NSNull null];
            }
            NSDictionary *ps = pso_pipeline_stats(child);
            if (ps) p[@"pipeline_stats"] = ps;
            set_prov(child, p);
            hook_pso_class(object_getClass(child));
        }
        LEAVE; return r;
    });
}

static void hook_vft_class(Class c) {
    CLAIM_GUARD(@"function_table", c);
    HOOK(c, "setFunction:atIndex:", ^void(id self, id h, NSUInteger idx) {
        ENTER(_n);
        if (outer) vft_mutate(self, NO, 0, nil);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, h, idx);
        if (outer) vft_mutate(self, YES, idx, h);
        LEAVE;
    });
    HOOK(c, "setFunctions:withRange:", ^void(id self, const __unsafe_unretained id *hs, NSRange range) {
        ENTER(_n);
        if (outer) vft_mutate(self, NO, 0, nil);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, hs, range);
        if (outer && hs && range.length > 0 && range.location <= NSUIntegerMax - range.length)
            for (NSUInteger i = 0; i < range.length; i++) vft_mutate(self, YES, range.location + i, hs[i]);
        LEAVE;
    });
}

// --------------------------------------------------------------------------- dynamic libraries
// MTLDynamicLibrary provenance: {install_name, and the library it was made
// from (newDynamicLibrary:error:: library_kind, library_path, source, compile_options) or the
// file it was loaded from (newDynamicLibraryWithURL:error:: library_origin
// "newDynamicLibraryWithURL")}. The kernel library's MTLCompileOptions.libraries and a
// pipeline's preloadedLibraries are written as lists of these (compile_options "libraries",
// "preloaded_libraries"), {install_name, unknown: true} for one the recorder did not see made.
static NSDictionary *dylib_desc(id dyl) {
    NSDictionary *p = get_prov(dyl);
    if (p) return p;
    NSString *n = nil;
    @try { n = [(id<MTLDynamicLibrary>)dyl installName]; } @catch (NSException *ex) {}
    return @{@"install_name": n ?: @"", @"unknown": @YES};
}
static NSArray *dylib_list(NSArray *ls) {
    NSMutableArray *out = [NSMutableArray array];
    for (id l in ls) [out addObject:dylib_desc(l)];
    return out;
}

static void dylib_created(id dyl, NSDictionary *lp, NSString *path) {
    if (!dyl) return;
    NSMutableDictionary *p = [NSMutableDictionary dictionary];
    p[@"install_name"] = [(id<MTLDynamicLibrary>)dyl installName] ?: @"";
    if (path) {
        [p addEntriesFromDictionary:@{@"library_kind": @"metallib", @"library_path": path,
                                      @"library_origin": @"newDynamicLibraryWithURL"}];
        manifest_library(path);
    } else if (lp) {
        for (NSString *k in @[@"library_kind", @"library_path", @"library_origin", @"compile_options",
                              @"caller_image", @"loader_image"])
            if (lp[k]) p[k] = lp[k];
        if ([lp[@"source"] isKindOfClass:[NSString class]]) p[@"source"] = [lp[@"source"] copy];
    } else {
        p[@"unknown"] = @YES;
    }
    set_prov(dyl, p);
}

// Lazily offload long dynamic-library sources into the active .blobs segment at dispatch time
// (prevents dangling source_blob IDs across mtlrec_rotate).
static NSArray *offload_dylib_list(NSArray *ls, int depth);
static NSDictionary *offload_compile_options(NSDictionary *co, int depth) {
    if (![co isKindOfClass:[NSDictionary class]] || depth <= 0) return co;
    NSArray *libs = co[@"libraries"];
    if (![libs isKindOfClass:[NSArray class]] || !libs.count) return co;
    NSMutableDictionary *mc = [co mutableCopy];
    mc[@"libraries"] = offload_dylib_list(libs, depth - 1);
    return mc;
}
static NSArray *offload_dylib_list(NSArray *ls, int depth) {
    if (![ls isKindOfClass:[NSArray class]] || !ls.count || depth <= 0) return ls;
    NSMutableArray *out = [NSMutableArray arrayWithCapacity:ls.count];
    for (id item in ls) {
        if (![item isKindOfClass:[NSDictionary class]]) { [out addObject:item]; continue; }
        NSMutableDictionary *e = [(NSDictionary *)item mutableCopy];
        if ([e[@"source"] isKindOfClass:[NSString class]]) put_source(e, e[@"source"]);
        if ([e[@"compile_options"] isKindOfClass:[NSDictionary class]])
            e[@"compile_options"] = offload_compile_options(e[@"compile_options"], depth - 1);
        [out addObject:e];
    }
    return out;
}

static void hook_device_dylib(Class c) {
    CLAIM_GUARD(@"device_dylib", c);
    HOOK(c, "newDynamicLibrary:error:", ^void *(id self, id lib, void *err) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, void *))_o)(self, _s, lib, err);
        if (outer && r) dylib_created((__bridge id)r, get_prov(lib), nil);
        LEAVE; return r;
    });
    HOOK(c, "newDynamicLibraryWithURL:error:", ^void *(id self, NSURL *url, void *err) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, void *))_o)(self, _s, url, err);
        if (outer && r) dylib_created((__bridge id)r, nil, url.path ?: url.absoluteString);
        LEAVE; return r;
    });
}

// --------------------------------------------------------------------------- encode-time state
static NSDictionary *error_info(NSError *err) {
    if (!err) return @{};
    NSMutableDictionary *d = [NSMutableDictionary dictionary];
    d[@"domain"] = err.domain ?: @"";
    d[@"code"] = @(err.code);
    d[@"error"] = err.localizedDescription ?: @"";
    NSArray *infos = err.userInfo[MTLCommandBufferEncoderInfoErrorKey];
    if ([infos isKindOfClass:[NSArray class]] && infos.count) {
        NSMutableArray *arr = [NSMutableArray arrayWithCapacity:infos.count];
        for (id<MTLCommandBufferEncoderInfo> info in infos) {
            NSMutableDictionary *ent = [NSMutableDictionary dictionary];
            ent[@"label"] = info.label ?: @"";
            ent[@"state"] = @((NSInteger)info.errorState);
            if (info.debugSignposts.count) ent[@"signposts"] = [info.debugSignposts copy];
            [arr addObject:ent];
        }
        d[@"encoder_info"] = arr;
    }
    return d;
}
static void write_after_snaps(RecCB *st, MTLCommandBufferStatus status) {
    if (!st) return;
    LOCK;
    NSArray *afters = [st->afters copy];
    [st->afters removeAllObjects];
    UNLOCK;
    if (!g_after_on) return;
    for (NSArray *a in afters) {
        id<MTLBuffer> b = ((RecWeakBox *)a[2])->obj;
        NSUInteger off = [a[3] unsignedLongValue];
        const void *ptr = NULL;
        size_t len = 0;
        size_t align_off = off;
        int gsup = -1;
        if (a[4] != [NSNull null]) {          // private buffer, copied by our trailing blit
            id<MTLBuffer> sb = a[4];
            if (status == MTLCommandBufferStatusCompleted && sb.contents) {
                ptr = sb.contents;
                len = sb.length;
            }
        } else if (b && cpu_visible(b) && b.length >= off && b.length - off <= g_snap_max && b.contents) {
            gsup = guard_suppress_push();
            ptr = (const uint8_t *)b.contents + off;
            len = b.length - off;
        }
        if (ptr && g_blobs_on) {
            NSString *blob = store_blob_aligned(ptr, len, align_off);
            guard_suppress_pop(gsup);
            write_line(&g_after, @{@"seq": a[0], @"index": a[1], @"blob": blob ?: [NSNull null],
                                   @"status": @((NSInteger)status)});
        } else {
            id data = ptr ? [[NSData dataWithBytes:ptr length:len] base64EncodedStringWithOptions:0] : [NSNull null];
            guard_suppress_pop(gsup);
            write_line(&g_after, @{@"seq": a[0], @"index": a[1], @"data": data,
                                   @"status": @((NSInteger)status)});
        }
    }
}
static void write_gpu_snaps(RecCB *s, MTLCommandBufferStatus status);
static atomic_int g_handlers;         // completion handlers running (mtlrec_rotate waits for them)
// A new recorded command buffer (a Metal 3 one, or one begun on a Metal 4 command buffer).
static RecCB *new_cb_state(id cb) {
    (void)cb;
    RecCB *s = [RecCB new];
    s->cbid = atomic_fetch_add_explicit(&g_cbid, 1, memory_order_relaxed) + 1;
    s->touched = [NSMutableSet set];
    s->touchedUids = [NSMutableSet set];
    s->afters = [NSMutableArray array];
    s->checks = [NSMutableArray array];
    s->icbChecks = [NSMutableArray array];
    s->guardBufs = [NSMutableArray array];
    s->gsnaps = [NSMutableArray array];
    s->rsets = [NSHashTable weakObjectsHashTable];
    s->noneSeqs = [NSMutableArray array];
    return s;
}
static void cb_mark_ready(RecCB *s) {
    pthread_mutex_lock(&g_cb_init_lock);
    s->ready = YES;
    pthread_cond_broadcast(&g_cb_init_cond);
    pthread_mutex_unlock(&g_cb_init_lock);
}
static void emit_host_wait_once(RecCB *s, NSInteger st, NSDictionary *errInfo, NSString *via) {
    LOCK;
    if (!atomic_load_explicit(&s->hostSaw, memory_order_acquire)) {
        NSMutableDictionary *ev = [NSMutableDictionary dictionaryWithDictionary:errInfo ?: @{}];
        ev[@"ev"] = @"host_wait"; ev[@"cb"] = @(s->cbid); ev[@"status"] = @(st);
        if (via) ev[@"via"] = via;
        emit(ev);
        atomic_store_explicit(&s->hostSaw, YES, memory_order_release);
    }
    UNLOCK;
}
static RecCB *cb_state_q(id cb, id qobj, long qid, int unretained) {
    if (!cb) return nil;
    pthread_mutex_lock(&g_cb_init_lock);
    RecCB *s = objc_getAssociatedObject(cb, kState);
    if (s) {
        while (!s->ready) pthread_cond_wait(&g_cb_init_cond, &g_cb_init_lock);
        pthread_mutex_unlock(&g_cb_init_lock);
        return s;
    }
    s = new_cb_state(cb);
    s->qid = qid; s->queueObj = qobj; s->obj = cb; s->ready = NO;
    LOCK; objc_setAssociatedObject(cb, kState, s, OBJC_ASSOCIATION_RETAIN); [g_live_cbs addObject:s]; UNLOCK;
    pthread_mutex_unlock(&g_cb_init_lock);
    emit(@{@"ev": @"cb", @"cb": @(s->cbid), @"q": @(qid), @"unretained": @(unretained)});
    // Registered as early as possible so it runs before the app's own handlers (which may
    // recycle buffers).
    RecCB *strong = s;
    if (g_guard) {
        [(id<MTLCommandBuffer>)cb addScheduledHandler:^(id<MTLCommandBuffer> sched) {
            (void)sched;
            guard_set_cb_status(strong->cbid, (int)MTLCommandBufferStatusScheduled);
        }];
    }
    [(id<MTLCommandBuffer>)cb addCompletedHandler:^(id<MTLCommandBuffer> done) {
        RecCB *st = strong;
        atomic_fetch_add(&g_handlers, 1);
        t_depth++;     // our own status / error reads are not the program's
        if (g_guard) guard_unprotect_cb(st->cbid, (int)done.status);
        if (g_events_on) {
            LOCK; long cbid = st->cbid; UNLOCK;
            NSMutableDictionary *ev = [NSMutableDictionary dictionaryWithDictionary:error_info(done.error)];
            ev[@"ev"] = @"complete"; ev[@"cb"] = @(cbid); ev[@"status"] = @((NSInteger)done.status);
            emit(ev);
        }
        release_touched(st);
        write_gpu_snaps(st, done.status);
        write_after_snaps(st, done.status);
        cb_done(st);
        t_depth--;
        atomic_fetch_sub(&g_handlers, 1);
    }];
    cb_mark_ready(s);
    return s;
}
static RecCB *cb_state(id cb) { return cb_state_q(cb, nil, 0, -1); }
// The program learnt that a command buffer finished (waitUntilCompleted returned, it read a
// final status, or its completion handler ran): GPU work it encodes from now on is ordered
// after that command buffer.
static void host_saw_via(id cb, NSString *via) {
    RecCB *s = objc_getAssociatedObject(cb, kState);
    if (!s || atomic_load_explicit(&s->hostSaw, memory_order_acquire)) return;
    NSInteger st = (NSInteger)[(id<MTLCommandBuffer>)cb status];
    if (st < (NSInteger)MTLCommandBufferStatusCompleted) return;
    if (g_guard) guard_unprotect_cb(s->cbid, (int)st);
    emit_host_wait_once(s, st, error_info([(id<MTLCommandBuffer>)cb error]), via);
}
static void host_saw(id cb) { host_saw_via(cb, nil); }

// Pre-wait tracing: emit wait_enter right before blocking in waitUntilCompleted / waitUntilScheduled.
static void emit_wait_enter(id cb, NSString *kind) {
    if (!g_events_on) return;
    RecCB *s = objc_getAssociatedObject(cb, kState);
    long cbid = 0;
    BOOL enq = NO, comm = NO;
    if (s) {
        LOCK;
        cbid = s->cbid;
        enq = (s->enq != 0);
        comm = atomic_load(&s->committed);
        UNLOCK;
    }
    uint64_t tid = 0;
    if (pthread_threadid_np(NULL, &tid) != 0) tid = (uint64_t)(uintptr_t)pthread_self();
    emit(@{@"ev": @"wait_enter", @"cb": @(cbid), @"tid": @(tid), @"kind": kind,
           @"enqueued": @(enq), @"committed": @(comm)});
}

static RecEnc *enc_state(id enc) { return enc ? objc_getAssociatedObject(enc, kState) : nil; }

// The state of a new encoder of the recorded command buffer `cb` (a Metal 3 or Metal 4 one).
static RecEnc *new_enc_state(id enc, RecCB *cb, BOOL concurrent) {
    RecEnc *e = [RecEnc new];
    e->cb = cb;
    e->used = [NSHashTable hashTableWithOptions:NSPointerFunctionsWeakMemory | NSPointerFunctionsObjectPointerPersonality];
    e->usedUsage = [NSMutableDictionary dictionary];
    e->usedHeaps = [NSHashTable hashTableWithOptions:NSPointerFunctionsWeakMemory | NSPointerFunctionsObjectPointerPersonality];
    e->everBound = [NSHashTable weakObjectsHashTable];
    e->noneSeqs = [NSMutableArray array];
    e->concurrent = concurrent;
    for (int i = 0; i < MAXB; i++) e->strides[i] = NOSTRIDE;
    LOCK; e->eid = ++g_objid; UNLOCK;
    objc_setAssociatedObject(enc, kState, e, OBJC_ASSOCIATION_RETAIN);
    return e;
}
// dispatchType: 0 serial, 1 concurrent, -1 not a compute encoder
static void encoder_created(id enc, id cb, BOOL compute, NSInteger dispatchType) {
    if (!enc) return;
    RecEnc *e = new_enc_state(enc, cb_state(cb), dispatchType == MTLDispatchTypeConcurrent);
    if (e->concurrent) e->group = [NSMutableArray array];
    emit(@{@"ev": @"enc", @"enc": @(e->eid), @"cb": @(e->cb ? e->cb->cbid : 0),
           @"kind": compute ? @"compute" : @"blit",
           @"concurrent": @(dispatchType == MTLDispatchTypeConcurrent)});
    if (compute) {
        if (g_encoder_status) {
            @try {
                if (![(id<MTLCommandEncoder>)enc label].length) {
                    [(id<MTLCommandEncoder>)enc setLabel:[NSString stringWithFormat:@"airlean:enc:%ld", e->eid]];
                }
            } @catch (NSException *ex) {}
        }
        hook_compute_encoder_class(object_getClass(enc));
    } else hook_blit_encoder_class(object_getClass(enc));
}
static RecEnc *enc_busy_in(id enc, const char *sel) {
    RecEnc *e = enc_state(enc);
    if (!e) return nil;
    uint64_t me = 0;
    if (pthread_threadid_np(NULL, &me) != 0 || me == 0) me = (uint64_t)(uintptr_t)pthread_self();
    if (!me) me = 1;
    if (!os_unfair_lock_trylock(&e->busy_lock)) {
        // another thread holds it; it names itself in `busy` right after taking it
        uint64_t other = atomic_load_explicit(&e->busy, memory_order_acquire);
        for (int k = 0; k < 100000 && (other == 0 || other == me); k++)
            other = atomic_load_explicit(&e->busy, memory_order_acquire);
        if (other == me) other = 0;
        const char *osel = atomic_load_explicit(&e->busy_sel, memory_order_acquire);
        LOCK;
        BOOL first = !e->raced;
        e->raced = YES;
        UNLOCK;
        if (first)
            emit(@{@"ev": @"concurrent", @"enc": @(e->eid), @"cb": @(e->cb ? e->cb->cbid : 0),
                   @"sel": @(sel), @"other_sel": @(osel ?: "?"), @"tid": @(me), @"other_tid": @(other)});
        os_unfair_lock_lock(&e->busy_lock);
    }
    atomic_store_explicit(&e->busy_sel, sel, memory_order_release);
    atomic_store_explicit(&e->busy, me, memory_order_release);
    return e;
}
static void enc_event(id enc, NSString *ev, NSDictionary *extra) {
    RecEnc *e = enc_state(enc);
    if (!e) return;
    NSMutableDictionary *d = [NSMutableDictionary dictionaryWithDictionary:extra ?: @{}];
    d[@"ev"] = ev;
    d[@"enc"] = @(e->eid);
    d[@"cb"] = @(e->cb ? e->cb->cbid : 0);
    emit(d);
}

static void register_buffer(id<MTLBuffer> b);
static uint64_t buf_pend_key_existing(id buf);
static void set_buf(id enc, id buf, NSUInteger off, NSUInteger stride, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e || idx >= MAXB) return;
    e->bufs[idx] = buf; e->offs[idx] = off; e->strides[idx] = stride; e->bytes[idx] = nil;
    e->nilset[idx] = buf == nil;
    vft_unbind(e, idx);
    [e->rtSlots removeIndex:idx];
    [e->rtIftSlots removeIndex:idx];
    e->rtIft = (e->rtIftSlots.count > 0);
    [e->rtAccels removeObjectForKey:@(idx)];
    if (buf) {
        register_buffer(buf);
        e->buf_uids[idx] = buf_pend_key_existing(buf);
        [e->everBound addObject:buf];
    } else {
        e->buf_uids[idx] = 0;
    }
}
static void set_bytes(id enc, const void *p, NSUInteger len, NSUInteger stride, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e || idx >= MAXB) return;
    e->bufs[idx] = nil; e->buf_uids[idx] = 0; e->strides[idx] = stride;
    e->bytes[idx] = (p && len && len <= g_snap_max) ? [NSData dataWithBytes:p length:len] : [NSData data];
    e->nilset[idx] = NO;
    vft_unbind(e, idx);
    [e->rtSlots removeIndex:idx];
    [e->rtIftSlots removeIndex:idx];
    e->rtIft = (e->rtIftSlots.count > 0);
    [e->rtAccels removeObjectForKey:@(idx)];
}
static const void *kAccelDesc = &kAccelDesc; // associated NSDictionary geometry capture on MTLAccelerationStructure
static id<MTLBuffer> lookup_gpu_address(uint64_t v, uint64_t *base);

static NSString *snap_rt_buf_b64(id<MTLBuffer> buf, NSUInteger off, NSUInteger maxLen) {
    if (!buf || buf.storageMode == MTLStorageModePrivate) return nil;
    NSUInteger blen = buf.length;
    if (off > blen) return nil;
    NSUInteger avail = blen - off;
    NSUInteger n = (maxLen > 0 && maxLen < avail) ? maxLen : avail;
    if (n == 0 || n > (16u * 1024u * 1024u)) return nil;
    int gsup = guard_suppress_push();
    const void *p = buf.contents;
    NSData *data = p ? [NSData dataWithBytes:(const uint8_t *)p + off length:n] : nil;
    guard_suppress_pop(gsup);
    if (!data) return nil;
    return [data base64EncodedStringWithOptions:0];
}

static NSUInteger rt_attr_format_size(MTLAttributeFormat fmt) {
    switch (fmt) {
        case MTLAttributeFormatFloat:  return 4;
        case MTLAttributeFormatFloat2: return 8;
        case MTLAttributeFormatFloat3: return 12;
        case MTLAttributeFormatFloat4: return 16;
        case MTLAttributeFormatHalf:   return 2;
        case MTLAttributeFormatHalf2:  return 4;
        case MTLAttributeFormatHalf3:  return 6;
        case MTLAttributeFormatHalf4:  return 8;
        default: return 0;
    }
}

static NSDictionary *capture_triangle_geom(
    id<MTLBuffer> vbuf, NSUInteger voff, NSUInteger triCount,
    MTLAttributeFormat vfmt, NSUInteger rawStride,
    id<MTLBuffer> ibuf, NSUInteger ioff, MTLIndexType itype,
    id<MTLBuffer> xbuf, NSUInteger xoff, NSInteger xlayout,
    BOOL opaque, NSString *geomType, BOOL isMotion, NSUInteger kfCount)
{
    NSUInteger vfmtSize = rt_attr_format_size(vfmt);
    NSUInteger stride = rawStride ? rawStride : vfmtSize;
    if (stride == 0 || vfmtSize == 0) return @{@"kind": @"unsupported_geom"};
    NSString *ib64 = nil;
    NSUInteger vBytes = 0;
    if (ibuf) {
        NSUInteger idxElem = (itype == MTLIndexTypeUInt16) ? 2 : 4;
        if (triCount > (16u * 1024u * 1024u) / (3u * idxElem)) return @{@"kind": @"private_buf"};
        NSUInteger iBytes = triCount * 3 * idxElem;
        ib64 = triCount > 0 ? snap_rt_buf_b64(ibuf, ioff, iBytes) : @"";
        if (!ib64 && triCount > 0) return @{@"kind": @"private_buf"};
        // Snapshot remaining vertex buffer from voff (bounded to 16 MiB)
        vBytes = 0;
    } else {
        if (triCount > 0 && (stride > (16u * 1024u * 1024u) / 3u || triCount > (16u * 1024u * 1024u) / (3u * stride)))
            return @{@"kind": @"private_buf"};
        vBytes = triCount * 3 * stride;
    }
    NSString *vb64 = triCount > 0 ? snap_rt_buf_b64(vbuf, voff, vBytes) : @"";
    if (!vb64 && triCount > 0) return @{@"kind": @"private_buf"};
    NSMutableDictionary *g = [@{
        @"geom_type": geomType,
        @"triangle_count": @(triCount),
        @"vertex_stride": @(stride),
        @"vertex_format": @((NSUInteger)vfmt),
        @"vertex_b64": vb64 ?: @"",
        @"opaque": @(opaque),
    } mutableCopy];
    if (ibuf) {
        g[@"index_type"] = @((NSUInteger)itype);
        g[@"index_b64"] = ib64 ?: @"";
    }
    if (xbuf) {
        NSString *xb64 = snap_rt_buf_b64(xbuf, xoff, 48);
        if (!xb64) return @{@"kind": @"private_buf"};
        g[@"transform_b64"] = xb64;
        if (xlayout != 0) g[@"transform_layout"] = @(xlayout);
    }
    if (isMotion) {
        g[@"motion"] = @YES;
        g[@"keyframe_count"] = @(kfCount);
        g[@"captured_keyframe"] = @(0);
    }
    return g;
}

static NSDictionary *capture_bbox_geom(
    id<MTLBuffer> bbuf, NSUInteger boff, NSUInteger bbCount, NSUInteger rawStride,
    BOOL opaque, NSString *geomType, BOOL isMotion, NSUInteger kfCount)
{
    NSUInteger stride = rawStride ? rawStride : 24;
    if (stride < 24) return @{@"kind": @"unsupported_geom"};
    if (bbCount > (16u * 1024u * 1024u) / stride) return @{@"kind": @"private_buf"};
    NSUInteger nBytes = bbCount * stride;
    NSString *bbb64 = bbCount > 0 ? snap_rt_buf_b64(bbuf, boff, nBytes) : @"";
    if (!bbb64 && bbCount > 0) return @{@"kind": @"private_buf"};
    NSMutableDictionary *g = [@{
        @"geom_type": geomType,
        @"bounding_box_count": @(bbCount),
        @"bounding_box_stride": @(stride),
        @"bounding_box_b64": bbb64 ?: @"",
        @"opaque": @(opaque),
    } mutableCopy];
    if (isMotion) {
        g[@"motion"] = @YES;
        g[@"keyframe_count"] = @(kfCount);
        g[@"captured_keyframe"] = @(0);
    }
    return g;
}

static NSDictionary *capture_curve_geom(
    id<MTLBuffer> cpBuf, NSUInteger cpOff, NSUInteger cpCount, MTLAttributeFormat cpFmt, NSUInteger rawCpStride,
    id<MTLBuffer> radBuf, NSUInteger radOff, MTLAttributeFormat radFmt, NSUInteger rawRadStride,
    id<MTLBuffer> idxBuf, NSUInteger idxOff, MTLIndexType idxType,
    NSUInteger segCount, NSUInteger segCpCount,
    NSInteger curveType, NSInteger curveBasis, NSInteger curveEndCaps,
    BOOL opaque, NSString *geomType, BOOL isMotion, NSUInteger kfCount)
{
    NSUInteger cpFmtSize = rt_attr_format_size(cpFmt);
    NSUInteger cpStride = rawCpStride ? rawCpStride : cpFmtSize;
    NSUInteger radFmtSize = rt_attr_format_size(radFmt);
    NSUInteger radStride = rawRadStride ? rawRadStride : radFmtSize;
    NSUInteger idxElem = (idxType == MTLIndexTypeUInt16) ? 2 : 4;
    NSMutableDictionary *g = [@{
        @"geom_type": geomType,
        @"control_point_count": @(cpCount),
        @"control_point_stride": @(cpStride),
        @"control_point_format": @((NSUInteger)cpFmt),
        @"control_point_buffer_length": @(cpBuf ? cpBuf.length : 0),
        @"radius_format": @((NSUInteger)radFmt),
        @"radius_stride": @(radStride),
        @"radius_buffer_length": @(radBuf ? radBuf.length : 0),
        @"index_type": @((NSUInteger)idxType),
        @"segment_count": @(segCount),
        @"segment_control_point_count": @(segCpCount),
        @"curve_type": @(curveType),
        @"curve_basis": @(curveBasis),
        @"curve_end_caps": @(curveEndCaps),
        @"opaque": @(opaque),
    } mutableCopy];
    BOOL anyPrivate = NO;
    if (cpCount > 0 && cpStride > 0 && cpCount <= (16u * 1024u * 1024u) / cpStride) {
        NSString *cpb64 = snap_rt_buf_b64(cpBuf, cpOff, cpCount * cpStride);
        if (cpb64) g[@"control_point_b64"] = cpb64;
        else anyPrivate = YES;
    } else if (cpCount == 0) {
        g[@"control_point_b64"] = @"";
    }
    if (cpCount > 0 && radStride > 0 && cpCount <= (16u * 1024u * 1024u) / radStride) {
        NSString *rb64 = snap_rt_buf_b64(radBuf, radOff, cpCount * radStride);
        if (rb64) g[@"radius_b64"] = rb64;
        else anyPrivate = YES;
    } else if (cpCount == 0) {
        g[@"radius_b64"] = @"";
    }
    if (segCount > 0 && segCount <= (16u * 1024u * 1024u) / idxElem) {
        NSString *ib64 = snap_rt_buf_b64(idxBuf, idxOff, segCount * idxElem);
        if (ib64) g[@"index_b64"] = ib64;
        else anyPrivate = YES;
    } else if (segCount == 0) {
        g[@"index_b64"] = @"";
    }
    if (anyPrivate) g[@"private_buf"] = @YES;
    if (isMotion) {
        g[@"motion"] = @YES;
        g[@"keyframe_count"] = @(kfCount);
        g[@"captured_keyframe"] = @(0);
    }
    return g;
}

static NSDictionary *capture_accel_desc(id desc) {
    if (!desc) return nil;
    if ([desc isKindOfClass:[MTLPrimitiveAccelerationStructureDescriptor class]]) {
        MTLPrimitiveAccelerationStructureDescriptor *pd = (MTLPrimitiveAccelerationStructureDescriptor *)desc;
        NSMutableArray *geoms = [NSMutableArray array];
        BOOL hasMotion = NO;
        if (@available(macOS 12.0, *)) {
            if (pd.motionKeyframeCount > 1) hasMotion = YES;
        }
        for (MTLAccelerationStructureGeometryDescriptor *gd in pd.geometryDescriptors) {
            NSDictionary *g = nil;
            if ([gd isKindOfClass:[MTLAccelerationStructureTriangleGeometryDescriptor class]]) {
                MTLAccelerationStructureTriangleGeometryDescriptor *tg =
                    (MTLAccelerationStructureTriangleGeometryDescriptor *)gd;
                id<MTLBuffer> xbuf = nil;
                NSUInteger xoff = 0;
                NSInteger xlayout = 0;
                if (@available(macOS 13.0, *)) {
                    xbuf = tg.transformationMatrixBuffer;
                    xoff = tg.transformationMatrixBufferOffset;
                }
                if (@available(macOS 15.0, *)) {
                    xlayout = (NSInteger)tg.transformationMatrixLayout;
                }
                g = capture_triangle_geom(
                    tg.vertexBuffer, tg.vertexBufferOffset, tg.triangleCount,
                    tg.vertexFormat, tg.vertexStride,
                    tg.indexBuffer, tg.indexBufferOffset, tg.indexType,
                    xbuf, xoff, xlayout, tg.opaque, @"triangle", NO, 1);
            } else if ([gd isKindOfClass:[MTLAccelerationStructureBoundingBoxGeometryDescriptor class]]) {
                MTLAccelerationStructureBoundingBoxGeometryDescriptor *bg =
                    (MTLAccelerationStructureBoundingBoxGeometryDescriptor *)gd;
                g = capture_bbox_geom(
                    bg.boundingBoxBuffer, bg.boundingBoxBufferOffset,
                    bg.boundingBoxCount, bg.boundingBoxStride,
                    bg.opaque, @"bounding_box", NO, 1);
            } else {
                if (@available(macOS 12.0, *)) {
                    if ([gd isKindOfClass:[MTLAccelerationStructureMotionTriangleGeometryDescriptor class]]) {
                        hasMotion = YES;
                        MTLAccelerationStructureMotionTriangleGeometryDescriptor *mtg =
                            (MTLAccelerationStructureMotionTriangleGeometryDescriptor *)gd;
                        NSArray<MTLMotionKeyframeData *> *kfs = mtg.vertexBuffers;
                        MTLMotionKeyframeData *kf0 = kfs.count > 0 ? kfs[0] : nil;
                        if (!kf0 && mtg.triangleCount > 0) return @{@"kind": @"unsupported_geom"};
                        id<MTLBuffer> xbuf = nil;
                        NSUInteger xoff = 0;
                        NSInteger xlayout = 0;
                        MTLAttributeFormat vfmt = MTLAttributeFormatFloat3;
                        if (@available(macOS 13.0, *)) {
                            vfmt = mtg.vertexFormat;
                            xbuf = mtg.transformationMatrixBuffer;
                            xoff = mtg.transformationMatrixBufferOffset;
                        }
                        if (@available(macOS 15.0, *)) {
                            xlayout = (NSInteger)mtg.transformationMatrixLayout;
                        }
                        g = capture_triangle_geom(
                            kf0 ? kf0.buffer : nil, kf0 ? kf0.offset : 0, mtg.triangleCount,
                            vfmt, mtg.vertexStride,
                            mtg.indexBuffer, mtg.indexBufferOffset, mtg.indexType,
                            xbuf, xoff, xlayout, mtg.opaque, @"motion_triangle", YES, kfs.count);
                    } else if ([gd isKindOfClass:[MTLAccelerationStructureMotionBoundingBoxGeometryDescriptor class]]) {
                        hasMotion = YES;
                        MTLAccelerationStructureMotionBoundingBoxGeometryDescriptor *mbg =
                            (MTLAccelerationStructureMotionBoundingBoxGeometryDescriptor *)gd;
                        NSArray<MTLMotionKeyframeData *> *kfs = mbg.boundingBoxBuffers;
                        MTLMotionKeyframeData *kf0 = kfs.count > 0 ? kfs[0] : nil;
                        if (!kf0 && mbg.boundingBoxCount > 0) return @{@"kind": @"unsupported_geom"};
                        g = capture_bbox_geom(
                            kf0 ? kf0.buffer : nil, kf0 ? kf0.offset : 0,
                            mbg.boundingBoxCount, mbg.boundingBoxStride,
                            mbg.opaque, @"motion_bounding_box", YES, kfs.count);
                    }
                }
                if (!g) {
                    if (@available(macOS 14.0, *)) {
                        if ([gd isKindOfClass:[MTLAccelerationStructureCurveGeometryDescriptor class]]) {
                            MTLAccelerationStructureCurveGeometryDescriptor *cg =
                                (MTLAccelerationStructureCurveGeometryDescriptor *)gd;
                            g = capture_curve_geom(
                                cg.controlPointBuffer, cg.controlPointBufferOffset,
                                cg.controlPointCount, cg.controlPointFormat, cg.controlPointStride,
                                cg.radiusBuffer, cg.radiusBufferOffset, cg.radiusFormat, cg.radiusStride,
                                cg.indexBuffer, cg.indexBufferOffset, cg.indexType,
                                cg.segmentCount, cg.segmentControlPointCount,
                                (NSInteger)cg.curveType, (NSInteger)cg.curveBasis, (NSInteger)cg.curveEndCaps,
                                cg.opaque, @"curve", NO, 1);
                        } else if ([gd isKindOfClass:[MTLAccelerationStructureMotionCurveGeometryDescriptor class]]) {
                            hasMotion = YES;
                            MTLAccelerationStructureMotionCurveGeometryDescriptor *mcg =
                                (MTLAccelerationStructureMotionCurveGeometryDescriptor *)gd;
                            NSArray<MTLMotionKeyframeData *> *cpKfs = mcg.controlPointBuffers;
                            NSArray<MTLMotionKeyframeData *> *radKfs = mcg.radiusBuffers;
                            MTLMotionKeyframeData *cp0 = cpKfs.count > 0 ? cpKfs[0] : nil;
                            MTLMotionKeyframeData *rad0 = radKfs.count > 0 ? radKfs[0] : nil;
                            g = capture_curve_geom(
                                cp0 ? cp0.buffer : nil, cp0 ? cp0.offset : 0,
                                mcg.controlPointCount, mcg.controlPointFormat, mcg.controlPointStride,
                                rad0 ? rad0.buffer : nil, rad0 ? rad0.offset : 0, mcg.radiusFormat, mcg.radiusStride,
                                mcg.indexBuffer, mcg.indexBufferOffset, mcg.indexType,
                                mcg.segmentCount, mcg.segmentControlPointCount,
                                (NSInteger)mcg.curveType, (NSInteger)mcg.curveBasis, (NSInteger)mcg.curveEndCaps,
                                mcg.opaque, @"motion_curve", YES, cpKfs.count);
                        }
                    }
                }
            }
            if (!g) return @{@"kind": @"unsupported_geom"};
            if (g[@"kind"]) return g; // propagate @"private_buf" or @"unsupported_geom" error sentinel
            [geoms addObject:g];
        }
        NSMutableDictionary *prim = [@{@"kind": @"primitive", @"geometries": geoms} mutableCopy];
        if (hasMotion) {
            prim[@"motion"] = @YES;
            if (@available(macOS 12.0, *)) {
                prim[@"motion_keyframe_count"] = @(pd.motionKeyframeCount);
                prim[@"motion_start_time"] = float_value(pd.motionStartTime);
                prim[@"motion_end_time"] = float_value(pd.motionEndTime);
                prim[@"motion_start_border_mode"] = @((NSUInteger)pd.motionStartBorderMode);
                prim[@"motion_end_border_mode"] = @((NSUInteger)pd.motionEndBorderMode);
            }
        }
        return prim;
    }
    if ([desc isKindOfClass:[MTLInstanceAccelerationStructureDescriptor class]]) {
        MTLInstanceAccelerationStructureDescriptor *idsc = (MTLInstanceAccelerationStructureDescriptor *)desc;
        NSUInteger ic = idsc.instanceCount;
        NSUInteger itype = 0;
        if (@available(macOS 12.0, *)) itype = (NSUInteger)idsc.instanceDescriptorType;
        NSUInteger defStride = 0;
        if (itype == 0) defStride = sizeof(MTLAccelerationStructureInstanceDescriptor);
        else if (itype == 1) defStride = 68; // sizeof(MTLAccelerationStructureUserIDInstanceDescriptor)
        else if (itype == 2) defStride = 44; // sizeof(MTLAccelerationStructureMotionInstanceDescriptor)
        else return @{@"kind": @"unsupported_instance_type"};
        NSUInteger stride = idsc.instanceDescriptorStride ? idsc.instanceDescriptorStride : defStride;
        if (stride < defStride) return @{@"kind": @"unsupported_instance_type"};
        if (ic > (16u * 1024u * 1024u) / stride) return @{@"kind": @"private_buf"};
        NSString *instb64 = ic > 0 ? snap_rt_buf_b64(idsc.instanceDescriptorBuffer,
                                                     idsc.instanceDescriptorBufferOffset, ic * stride) : @"";
        if (!instb64 && ic > 0) return @{@"kind": @"private_buf"};
        NSMutableArray *blases = [NSMutableArray array];
        LOCK;
        for (id child in idsc.instancedAccelerationStructures) {
            NSDictionary *cd = objc_getAssociatedObject(child, kAccelDesc);
            [blases addObject:cd ?: @{@"kind": @"unknown"}];
        }
        UNLOCK;
        NSMutableDictionary *out = [@{
            @"kind": @"instance",
            @"instance_count": @(ic),
            @"instance_stride": @(stride),
            @"instance_type": @(itype),
            @"instances_b64": instb64 ?: @"",
            @"blases": blases,
        } mutableCopy];
        if (@available(macOS 15.0, *)) {
            if (idsc.instanceTransformationMatrixLayout != MTLMatrixLayoutColumnMajor) {
                out[@"matrix_layout"] = @((NSInteger)idsc.instanceTransformationMatrixLayout);
            }
        }
        if (itype == 2) {
            out[@"motion"] = @YES;
            if (@available(macOS 12.0, *)) {
                NSUInteger mtCount = idsc.motionTransformCount;
                NSUInteger mtType = 0;
                NSUInteger mtStride = sizeof(MTLPackedFloat4x3);
                if (@available(macOS 15.0, *)) {
                    mtType = (NSUInteger)idsc.motionTransformType;
                    NSUInteger elemSz = (mtType == MTLTransformTypeComponent)
                        ? sizeof(MTLComponentTransform) : sizeof(MTLPackedFloat4x3);
                    mtStride = idsc.motionTransformStride ? idsc.motionTransformStride : elemSz;
                }
                if (mtCount > 0 && (mtStride == 0 || mtCount > (16u * 1024u * 1024u) / mtStride)) {
                    return @{@"kind": @"private_buf"};
                }
                NSString *mtb64 = mtCount > 0 ? snap_rt_buf_b64(
                    idsc.motionTransformBuffer, idsc.motionTransformBufferOffset, mtCount * mtStride) : @"";
                if (!mtb64 && mtCount > 0) return @{@"kind": @"private_buf"};
                out[@"motion_transform_count"] = @(mtCount);
                out[@"motion_transform_stride"] = @(mtStride);
                out[@"motion_transform_type"] = @(mtType);
                out[@"motion_transforms_b64"] = mtb64 ?: @"";
            }
        }
        return out;
    }
#if defined(__MAC_26_0) && !defined(AIRLEAN_DISABLE_MTL4)
    if (@available(macOS 26.0, *)) {
        if ([desc isKindOfClass:[MTL4PrimitiveAccelerationStructureDescriptor class]]) {
            MTL4PrimitiveAccelerationStructureDescriptor *pd = (MTL4PrimitiveAccelerationStructureDescriptor *)desc;
            NSMutableArray *geoms = [NSMutableArray array];
            for (MTL4AccelerationStructureGeometryDescriptor *gd in pd.geometryDescriptors) {
                if (![gd isKindOfClass:[MTL4AccelerationStructureTriangleGeometryDescriptor class]]) {
                    return @{@"kind": @"unsupported_geom"};
                }
                MTL4AccelerationStructureTriangleGeometryDescriptor *tg =
                    (MTL4AccelerationStructureTriangleGeometryDescriptor *)gd;
                NSUInteger triCount = tg.triangleCount;
                MTLAttributeFormat vfmt = tg.vertexFormat;
                NSUInteger vfmtSize = rt_attr_format_size(vfmt);
                NSUInteger stride = tg.vertexStride ? tg.vertexStride : vfmtSize;
                if (stride == 0 || vfmtSize == 0) return @{@"kind": @"unsupported_geom"};
                MTL4BufferRange vr = tg.vertexBuffer;
                MTL4BufferRange ir = tg.indexBuffer;
                MTL4BufferRange xr = tg.transformationMatrixBuffer;
                uint64_t vbase = 0, ibase = 0, xbase = 0;
                id<MTLBuffer> vbuf = vr.bufferAddress ? lookup_gpu_address(vr.bufferAddress, &vbase) : nil;
                id<MTLBuffer> ibuf = ir.bufferAddress ? lookup_gpu_address(ir.bufferAddress, &ibase) : nil;
                NSString *ib64 = nil;
                NSUInteger vBytes = 0;
                if (ir.bufferAddress) {
                    if (!ibuf) return @{@"kind": @"private_buf"};
                    NSUInteger idxElem = (tg.indexType == MTLIndexTypeUInt16) ? 2 : 4;
                    if (triCount > (16u * 1024u * 1024u) / (3u * idxElem)) return @{@"kind": @"private_buf"};
                    NSUInteger iBytes = triCount * 3 * idxElem;
                    ib64 = triCount > 0 ? snap_rt_buf_b64(ibuf, (NSUInteger)(ir.bufferAddress - ibase), iBytes) : @"";
                    if (!ib64 && triCount > 0) return @{@"kind": @"private_buf"};
                    vBytes = (vr.length != UINT64_MAX && vr.length > 0) ? (NSUInteger)vr.length : 0;
                } else {
                    if (stride > (16u * 1024u * 1024u) / 3u || triCount > (16u * 1024u * 1024u) / (3u * stride))
                        return @{@"kind": @"private_buf"};
                    vBytes = triCount * 3 * stride;
                }
                NSString *vb64 = triCount > 0
                    ? (vbuf ? snap_rt_buf_b64(vbuf, (NSUInteger)(vr.bufferAddress - vbase), vBytes) : nil)
                    : @"";
                if (!vb64 && triCount > 0) return @{@"kind": @"private_buf"};
                NSMutableDictionary *g = [@{
                    @"triangle_count": @(triCount),
                    @"vertex_stride": @(stride),
                    @"vertex_format": @((NSUInteger)vfmt),
                    @"vertex_b64": vb64 ?: @"",
                    @"opaque": @(tg.opaque),
                } mutableCopy];
                if (ir.bufferAddress) {
                    g[@"index_type"] = @((NSUInteger)tg.indexType);
                    g[@"index_b64"] = ib64 ?: @"";
                }
                if (xr.bufferAddress) {
                    if (tg.transformationMatrixLayout != MTLMatrixLayoutColumnMajor) {
                        return @{@"kind": @"unsupported_geom"};
                    }
                    id<MTLBuffer> xbuf = lookup_gpu_address(xr.bufferAddress, &xbase);
                    NSString *xb64 = xbuf ? snap_rt_buf_b64(xbuf, (NSUInteger)(xr.bufferAddress - xbase), 48) : nil;
                    if (!xb64) return @{@"kind": @"private_buf"};
                    g[@"transform_b64"] = xb64;
                }
                [geoms addObject:g];
            }
            return @{@"kind": @"primitive", @"geometries": geoms};
        }
    }
#endif
    return @{@"kind": @"unsupported_desc"};
}

static void record_accel_build(id accel, id desc) {
    if (!accel || !desc) return;
    register_rid_kind(accel, RID_ACCEL);
    NSDictionary *d = capture_accel_desc(desc);
    if (!d) return;
    LOCK;
    objc_setAssociatedObject(accel, kAccelDesc, d, OBJC_ASSOCIATION_RETAIN);
    UNLOCK;
}

static void hook_accel_encoder_class(Class c) {
    CLAIM_GUARD(@"accel_enc", c);
    HOOK(c, "buildAccelerationStructure:descriptor:scratchBuffer:scratchBufferOffset:",
         ^void(id self, id accel, id desc, id scratch, NSUInteger off) {
        ENTER(_n);
        if (outer) record_accel_build(accel, desc);
        ((void (*)(id, SEL, id, id, id, NSUInteger))_o)(self, _s, accel, desc, scratch, off);
        LEAVE;
    });
    HOOK(c, "refitAccelerationStructure:descriptor:destination:scratchBuffer:scratchBufferOffset:",
         ^void(id self, id src, id desc, id dst, id scratch, NSUInteger off) {
        ENTER(_n);
        if (outer) record_accel_build(dst ?: src, desc);
        ((void (*)(id, SEL, id, id, id, id, NSUInteger))_o)(self, _s, src, desc, dst, scratch, off);
        LEAVE;
    });
    HOOK(c, "refitAccelerationStructure:descriptor:destination:scratchBuffer:scratchBufferOffset:options:",
         ^void(id self, id src, id desc, id dst, id scratch, NSUInteger off, NSUInteger opts) {
        ENTER(_n);
        if (outer) record_accel_build(dst ?: src, desc);
        ((void (*)(id, SEL, id, id, id, id, NSUInteger, NSUInteger))_o)(self, _s, src, desc, dst, scratch, off, opts);
        LEAVE;
    });
    static const char *const copySels[] = {
        "copyAccelerationStructure:toAccelerationStructure:",
        "copyAndCompactAccelerationStructure:toAccelerationStructure:",
    };
    for (size_t i = 0; i < 2; i++) {
        HOOK(c, copySels[i], ^void(id self, id src, id dst) {
            ENTER(_n);
            if (outer && src && dst) {
                register_rid_kind(src, RID_ACCEL);
                register_rid_kind(dst, RID_ACCEL);
                LOCK; objc_setAssociatedObject(dst, kAccelDesc, objc_getAssociatedObject(src, kAccelDesc), OBJC_ASSOCIATION_RETAIN); UNLOCK;
            }
            ((void (*)(id, SEL, id, id))_o)(self, _s, src, dst);
            LEAVE;
        });
    }
}

static void rt_bind_accel(id enc, id obj, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e || idx >= MAXB) return;
    e->bufs[idx] = nil; e->buf_uids[idx] = 0; e->bytes[idx] = nil; e->nilset[idx] = NO;
    vft_unbind(e, idx);
    [e->rtIftSlots removeIndex:idx];
    e->rtIft = (e->rtIftSlots.count > 0);
    if (obj) {
        if (!e->rtSlots) e->rtSlots = [NSMutableIndexSet indexSet];
        [e->rtSlots addIndex:idx];
        LOCK;
        NSDictionary *cd = objc_getAssociatedObject(obj, kAccelDesc);
        UNLOCK;
        if (cd) {
            if (!e->rtAccels) e->rtAccels = [NSMutableDictionary dictionary];
            e->rtAccels[@(idx)] = cd;
        } else {
            [e->rtAccels removeObjectForKey:@(idx)];
        }
    } else {
        [e->rtSlots removeIndex:idx];
        [e->rtAccels removeObjectForKey:@(idx)];
    }
}

static void rt_bind(id enc, id obj, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e || idx >= MAXB) return;
    e->bufs[idx] = nil; e->buf_uids[idx] = 0; e->bytes[idx] = nil; e->nilset[idx] = NO;
    vft_unbind(e, idx);
    [e->rtAccels removeObjectForKey:@(idx)];
    if (obj) {
        if (!e->rtSlots) e->rtSlots = [NSMutableIndexSet indexSet];
        [e->rtSlots addIndex:idx];
        if (!e->rtIftSlots) e->rtIftSlots = [NSMutableIndexSet indexSet];
        [e->rtIftSlots addIndex:idx];
        e->rtIft = YES;
    } else {
        [e->rtSlots removeIndex:idx];
        [e->rtIftSlots removeIndex:idx];
        e->rtIft = (e->rtIftSlots.count > 0);
    }
}

static NSArray *size3(MTLSize s) { return @[@(s.width), @(s.height), @(s.depth)]; }

// --------------------------------------------------------------------------- buffer registry
// gpuAddress -> live MTLBuffer, so that 8-byte GPU pointers passed by value (setBytes blobs,
// small argument buffers) can be mapped back to the buffer they point into.  A tag object
// associated with each buffer removes its entry when the buffer is deallocated. The entry holds
// the buffer weakly: a lookup on another thread never revives a buffer being deallocated.
@interface RecBufRef : NSObject { @public __weak id buf; const void *ptr; NSUInteger len; long uid; BOOL dead; } @end
@implementation RecBufRef
@end
typedef struct {
    uint64_t addr;
    uint64_t end;
    uint64_t sub_max_end;
    long uid;
    const void *ptr;
    void *ref;                  // CFBridgingRetain(RecBufRef *), released on compaction
} BufRegEntry;
static BufRegEntry *g_bufreg = NULL;
static size_t g_bufreg_n = 0, g_bufreg_cap = 0, g_bufreg_dead = 0;
static BOOL g_bufreg_dirty = NO;
static _Atomic uint64_t g_va_lo = 0, g_va_hi = 0;  // bounds of registered buffer GPU addresses
static NSMutableDictionary *g_extents;  // NSNumber(MTLBuffer ptr) -> @[refcount, nbytes, uid, addr, len]
static NSMutableDictionary *g_ranges;   // NSNumber(MTLBuffer ptr) -> NSMutableArray of @[lo, hi, uid, addr, len]
static _Atomic size_t g_extents_count;  // lockless fast-path count for g_extents
static _Atomic size_t g_ranges_count;   // lockless fast-path count for g_ranges
static void range_extent(id<MTLBuffer> b, NSUInteger off, NSUInteger alloc, NSMutableDictionary *bb);
static void bufreg_compact_dead(void);
@interface RecBufTag : NSObject { @public uint64_t addr; const void *ptr; long uid; _Atomic long gen; _Atomic BOOL nocopy; RecBufRef *ref; } @end
static void buffer_released(long uid, const void *ptr, NSString *how);
@implementation RecBufTag
- (void)dealloc {
    if (uid > 0) guard_invalidate_uid((uint64_t)uid);
    buffer_released(uid, ptr, @"free");   // inside the buffer's dealloc: the exact moment
    LOCK;
    if (ptr) {
        NSNumber *k = @((uintptr_t)ptr);
        NSArray *ex = g_extents[k];
        if (ex && (ex.count < 3 || [ex[2] longValue] == 0 || [ex[2] longValue] == uid)) {
            [g_extents removeObjectForKey:k];
            atomic_store_explicit(&g_extents_count, g_extents.count, memory_order_release);
        }
        NSMutableArray *rs = g_ranges[k];
        if (rs) {
            for (NSInteger ri = (NSInteger)rs.count - 1; ri >= 0; ri--) {
                NSArray *ent = rs[(NSUInteger)ri];
                if (ent.count < 3 || [ent[2] longValue] == 0 || [ent[2] longValue] == uid) [rs removeObjectAtIndex:(NSUInteger)ri];
            }
            if (!rs.count) [g_ranges removeObjectForKey:k];
            atomic_store_explicit(&g_ranges_count, g_ranges.count, memory_order_release);
        }
    }
    if (ref && !ref->dead) {
        ref->dead = YES;
        g_bufreg_dead++;
        if (g_bufreg_dead * 2 >= g_bufreg_n && g_bufreg_n >= 64) bufreg_compact_dead();
    }
    UNLOCK;
}
@end
// Called under LOCK: look up the live buffer metadata for a raw MTLBuffer pointer without
// dereferencing it, so stale extent/range entries cannot survive buffer address reuse.
static long bufreg_live_meta_locked(unsigned long long buf, uint64_t *outAddr, NSUInteger *outLen) {
    const void *p = (const void *)(uintptr_t)buf;
    long bestUid = 0;
    uint64_t bestAddr = 0;
    NSUInteger bestLen = 0;
    for (size_t i = 0; i < g_bufreg_n; i++) {
        BufRegEntry *e = &g_bufreg[i];
        if (e->ptr != p) continue;
        RecBufRef *r = (__bridge RecBufRef *)e->ref;
        if (r && !r->dead && r->buf != nil && e->uid > bestUid) {
            bestUid = e->uid;
            bestAddr = e->addr;
            bestLen = r->len;
        }
    }
    if (outAddr) *outAddr = bestAddr;
    if (outLen) *outLen = bestLen;
    return bestUid;
}
static const void *kTag = &kTag;
static BOOL extent_matches_buf_locked(id<MTLBuffer> b, NSArray *entry, NSUInteger uidIdx) {
    if (!entry || entry.count < uidIdx + 3) return YES;
    long uid = [entry[uidIdx] longValue];
    if (!uid) return YES;
    RecBufTag *t = objc_getAssociatedObject(b, kTag);
    if (!t || t->uid != uid) return NO;
    uint64_t addr = [entry[uidIdx + 1] unsignedLongLongValue];
    NSUInteger len = (NSUInteger)[entry[uidIdx + 2] unsignedLongLongValue];
    return (!addr || t->addr == addr) && (!len || b.length == len);
}
static int bufreg_cmp(const void *a, const void *b) {
    const BufRegEntry *x = (const BufRegEntry *)a, *y = (const BufRegEntry *)b;
    if (x->addr != y->addr) return x->addr < y->addr ? -1 : 1;
    if (x->end != y->end) return x->end > y->end ? -1 : 1;
    if (x->uid != y->uid) return x->uid > y->uid ? -1 : 1;
    if (x->ptr != y->ptr) return x->ptr < y->ptr ? -1 : 1;
    return 0;
}
static uint64_t bufreg_build_tree(size_t lo, size_t hi) {
    size_t m = lo + (hi - lo) / 2;
    uint64_t mx = g_bufreg[m].end;
    if (m > lo) {
        uint64_t lm = bufreg_build_tree(lo, m - 1);
        if (lm > mx) mx = lm;
    }
    if (m < hi) {
        uint64_t rm = bufreg_build_tree(m + 1, hi);
        if (rm > mx) mx = rm;
    }
    g_bufreg[m].sub_max_end = mx;
    return mx;
}
// Called under LOCK: release dead RecBufRef entries in place and tighten VA bounds.
static void bufreg_compact_dead(void) {
    size_t w = 0;
    uint64_t lo = 0, hi = 0;
    for (size_t i = 0; i < g_bufreg_n; i++) {
        RecBufRef *r = (__bridge RecBufRef *)g_bufreg[i].ref;
        if (!r || r->dead) {
            if (g_bufreg[i].ref) CFRelease(g_bufreg[i].ref);
            continue;
        }
        if (w != i) g_bufreg[w] = g_bufreg[i];
        if (!lo || g_bufreg[w].addr < lo) lo = g_bufreg[w].addr;
        if (g_bufreg[w].end > hi) hi = g_bufreg[w].end;
        w++;
    }
    g_bufreg_n = w;
    g_bufreg_dead = 0;
    g_bufreg_dirty = YES;
    atomic_store_explicit(&g_va_lo, lo, memory_order_release);
    atomic_store_explicit(&g_va_hi, hi, memory_order_release);
}
// Called under LOCK: compact dead entries, sort by addr, and build augmented max-end tree.
static void bufreg_rebuild(void) {
    bufreg_compact_dead();
    if (g_bufreg_n > 1) qsort(g_bufreg, g_bufreg_n, sizeof(BufRegEntry), bufreg_cmp);
    if (g_bufreg_n > 0) bufreg_build_tree(0, g_bufreg_n - 1);
    g_bufreg_dirty = NO;
}
// Called under LOCK: append a live buffer interval and mark the tree dirty.
static void bufreg_add(uint64_t addr, NSUInteger len, long uid, const void *ptr, RecBufRef *r) {
    if (g_bufreg_dead > 0 && (g_bufreg_n == g_bufreg_cap || (g_bufreg_dead * 2 >= g_bufreg_n && g_bufreg_n >= 64))) {
        bufreg_compact_dead();
    }
    if (g_bufreg_n == g_bufreg_cap) {
        size_t ncap = g_bufreg_cap ? g_bufreg_cap * 2 : 64;
        BufRegEntry *nb = (BufRegEntry *)realloc(g_bufreg, ncap * sizeof(BufRegEntry));
        if (!nb) return;
        g_bufreg = nb;
        g_bufreg_cap = ncap;
    }
    uint64_t end = (len <= UINT64_MAX - addr) ? (addr + (uint64_t)len) : UINT64_MAX;
    g_bufreg[g_bufreg_n++] = (BufRegEntry){
        .addr = addr, .end = end, .sub_max_end = end, .uid = uid, .ptr = ptr,
        .ref = (__bridge_retained void *)r,
    };
    g_bufreg_dirty = YES;
    uint64_t lo = atomic_load_explicit(&g_va_lo, memory_order_relaxed);
    uint64_t hi = atomic_load_explicit(&g_va_hi, memory_order_relaxed);
    if (!lo || addr < lo) atomic_store_explicit(&g_va_lo, addr, memory_order_release);
    if (end > hi) atomic_store_explicit(&g_va_hi, end, memory_order_release);
}
static void bufreg_query_rec(size_t lo, size_t hi, uint64_t v,
                             NSMutableArray *outBufs, uint64_t *outBases, long *outUids,
                             size_t *outCount, size_t maxOut) {
    if (*outCount >= maxOut) return;
    size_t m = lo + (hi - lo) / 2;
    if (g_bufreg[m].sub_max_end <= v) return;
    if (m > lo) bufreg_query_rec(lo, m - 1, v, outBufs, outBases, outUids, outCount, maxOut);
    if (*outCount < maxOut && g_bufreg[m].addr <= v && v < g_bufreg[m].end) {
        RecBufRef *r = (__bridge RecBufRef *)g_bufreg[m].ref;
        if (r && !r->dead) {
            id<MTLBuffer> b = r->buf;
            if (b) {
                [outBufs addObject:b];
                if (outBases) outBases[*outCount] = g_bufreg[m].addr;
                if (outUids) outUids[*outCount] = g_bufreg[m].uid;
                (*outCount)++;
            }
        }
    }
    if (*outCount < maxOut && m < hi && g_bufreg[m].addr <= v) {
        bufreg_query_rec(m + 1, hi, v, outBufs, outBases, outUids, outCount, maxOut);
    }
}
static BOOL guard_buf_info(id buf, uint64_t *outUid) {
    RecBufTag *tag = objc_getAssociatedObject(buf, kTag);
    if (!tag) return NO;
    uintptr_t p = (uintptr_t)[(id<MTLBuffer>)buf contents];
    size_t len = (size_t)[(id<MTLBuffer>)buf length];
    if (!p || !len) return NO;
    if (atomic_load_explicit(&tag->nocopy, memory_order_acquire) &&
        (((p & (g_pagesize - 1)) != 0) || ((len & (g_pagesize - 1)) != 0))) return NO;
    if (outUid) *outUid = (uint64_t)tag->uid;
    return YES;
}
static NSString *buf_id(id b);
static void register_buffer_ex(id<MTLBuffer> b, BOOL nocopy) {
    if (!b) return;
    long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
    RecBufTag *t = objc_getAssociatedObject(b, kTag);
    if (t && nocopy) atomic_store_explicit(&t->nocopy, YES, memory_order_release);
    if (t && atomic_load_explicit(&t->gen, memory_order_acquire) == gen) return;   // registered, and its "buffer" event is in this file
    if (!t) {
        uint64_t addr = 0;
        @try { addr = b.gpuAddress; } @catch (NSException *e) { return; }
        if (!addr) return;
        NSUInteger len = b.length;
        LOCK;
        t = objc_getAssociatedObject(b, kTag);  // another thread may have registered it meanwhile
        BOOL fresh = !t;
        if (fresh) {
            t = [RecBufTag new];
            t->addr = addr; t->ptr = (__bridge const void *)b; t->uid = ++g_objid;
            atomic_init(&t->gen, -1);
            atomic_init(&t->nocopy, nocopy);
            RecBufRef *r = [RecBufRef new];
            r->buf = b; r->ptr = t->ptr; r->len = len; r->uid = t->uid; r->dead = NO;
            t->ref = r;
            objc_setAssociatedObject(b, kTag, t, OBJC_ASSOCIATION_RETAIN);
            bufreg_add(addr, len, t->uid, t->ptr, r);
        } else if (nocopy) {
            atomic_store_explicit(&t->nocopy, YES, memory_order_release);
        }
        UNLOCK;
        if (fresh) hook_buffer_class(object_getClass(b));
    }
    gen = atomic_load_explicit(&g_gen, memory_order_acquire);
    long cur = atomic_load_explicit(&t->gen, memory_order_acquire);
    while (cur < gen) {
        if (atomic_compare_exchange_weak_explicit(&t->gen, &cur, gen,
                                                  memory_order_acq_rel, memory_order_acquire)) {
            if (g_events_on) {
                // hazardTrackingMode of a heap-allocated buffer is its heap's mode
                NSInteger hz = 0, sm = 0;
                id<MTLHeap> h = nil;
                NSUInteger hoff = 0;
                BOOL alias = NO;
                NSInteger htype = 0;
                @try {
                    hz = (NSInteger)b.hazardTrackingMode;
                    sm = (NSInteger)b.storageMode;
                    h = b.heap;
                    if (h) {
                        hoff = b.heapOffset;
                        alias = b.isAliasable;
                        htype = (NSInteger)h.type;
                    }
                } @catch (NSException *e) {}
                BOOL heap = (h != nil);
                NSMutableDictionary *ev = [@{
                    @"ev": @"buffer", @"buf": buf_id(b), @"uid": @(t->uid), @"len": @(b.length),
                    @"gpu_addr": @(t->addr), @"storage": @(sm), @"heap": @(heap), @"hazard_raw": @(hz),
                    // Default (0) means tracked for a buffer and untracked for a heap's resources
                    @"hazard": (hz == MTLHazardTrackingModeUntracked ||
                                (hz == MTLHazardTrackingModeDefault && heap)) ? @"untracked" : @"tracked"
                } mutableCopy];
                if (h) {
                    ev[@"heap_uid"] = @(obj_uid(h));
                    ev[@"heap_type"] = @(htype);
                    ev[@"heap_offset"] = @(hoff);
                    ev[@"aliasable"] = @(alias);
                }
                emit(ev);
            }
            return;
        }
    }
}
static void register_buffer(id<MTLBuffer> b) { register_buffer_ex(b, NO); }
static uint64_t buf_pend_key_existing(id buf) {
    if (!buf) return 0;
    RecBufTag *t = objc_getAssociatedObject(buf, kTag);
    if (t && t->uid > 0) return (uint64_t)t->uid;
    NSNumber *n = objc_getAssociatedObject(buf, kObjId);
    if (n && n.longValue > 0) return (uint64_t)n.longValue;
    return 0;
}
static uint64_t buf_pend_key(id buf) {
    if (!buf) return 0;
    if ([buf conformsToProtocol:@protocol(MTLBuffer)]) {
        RecBufTag *t = objc_getAssociatedObject(buf, kTag);
        if (!t) {
            register_buffer(buf);
            t = objc_getAssociatedObject(buf, kTag);
        }
        if (t && t->uid > 0) return (uint64_t)t->uid;
    }
    long u = obj_uid(buf);
    return u > 0 ? (uint64_t)u : (PEND_RAW_BIT | (uint64_t)(uintptr_t)(__bridge void *)buf);
}
// Metal API lifetime: a buffer was freed (how "free"), marked aliasable ("aliasable"), or made
// purgeable ("volatile", "empty") while command buffers that use it (bound, blitted, made
// resident) had not completed. Writes a "release" event {uid, how, pending: [[cb, live status,
// committed]]} naming them, with each one's status read now; none when no such command buffer exists.
static BOOL mtl4_cb_completed(RecCB *s) {
    if (!s) return NO;
    if (atomic_load(&s->finished) || atomic_load_explicit(&s->hostSaw, memory_order_acquire)) return YES;
    LOCK; id<MTLSharedEvent> ev = s->doneEv; uint64_t val = s->doneVal; UNLOCK;
    if (!ev || !val) return NO;
    BOOL prev_ours = t_ours, done = NO; t_depth++; t_ours = YES;
    @try { done = ([ev signaledValue] >= val); } @catch (NSException *ex) {}
    t_ours = prev_ours; t_depth--;
    return done;
}
static void mtl4_unprotect_completed(void) {
    if (!g_guard || !g_live_cbs) return;
    LOCK; NSArray *live = g_live_cbs.allObjects; UNLOCK;
    for (RecCB *s in live)
        if (s->isMtl4 && atomic_load(&s->committed) && mtl4_cb_completed(s))
            guard_unprotect_cb(s->cbid, (int)MTLCommandBufferStatusCompleted);
}
static void buffer_released(long uid, const void *ptr, NSString *how) {
    (void)ptr;
    if (!g_events_on || !g_live_cbs) return;
    NSNumber *ukey = @(uid);
    NSMutableArray *pending = [NSMutableArray array];
    t_depth++;                            // our status reads are not the program's
    LOCK;
    NSArray *live = g_live_cbs.allObjects;
    UNLOCK;
    for (RecCB *s in live) {
        LOCK;
        BOOL uses = !s->released && [s->touchedUids containsObject:ukey];
        BOOL committed = s->committed;
        UNLOCK;
        if (!uses) continue;
        NSInteger st;
        if (s->isMtl4) {
            st = mtl4_cb_completed(s) ? (NSInteger)MTLCommandBufferStatusCompleted
                                      : (committed ? (NSInteger)MTLCommandBufferStatusCommitted
                                                   : (NSInteger)MTLCommandBufferStatusNotEnqueued);
        } else if (s->isIO) {
            id cb = s->obj;
            if (atomic_load(&s->finished)) {
                st = (NSInteger)MTLCommandBufferStatusCompleted;
            } else if (cb && [cb respondsToSelector:@selector(status)]) {
                NSInteger ios = (NSInteger)[(id<MTLIOCommandBuffer>)cb status];
                st = (ios == MTLIOStatusComplete || ios == MTLIOStatusCancelled)
                    ? (NSInteger)MTLCommandBufferStatusCompleted
                    : (ios == MTLIOStatusError ? (NSInteger)MTLCommandBufferStatusError
                                               : (committed ? (NSInteger)MTLCommandBufferStatusCommitted
                                                            : (NSInteger)MTLCommandBufferStatusNotEnqueued));
            } else {
                st = -1;
            }
        } else {
            id cb = s->obj;
            st = (cb && [cb respondsToSelector:@selector(status)])
                ? (NSInteger)[(id<MTLCommandBuffer>)cb status] : -1;
        }
        [pending addObject:@[@(s->cbid), @(st), @(committed)]];
    }
    t_depth--;
    if (pending.count) emit(@{@"ev": @"release", @"uid": @(uid), @"how": how, @"pending": pending});
    else if ([how isEqualToString:@"free"]) emit(@{@"ev": @"buffer_free", @"uid": @(uid)});
}

// [buffer_id, uid] of a buffer for the ordering trace (registers it first)
static NSArray *bref(id b) {
    if (!b) return @[[NSNull null], @0];
    if (![b conformsToProtocol:@protocol(MTLBuffer)]) return @[buf_id(b), @0];
    register_buffer(b);
    RecBufTag *t = objc_getAssociatedObject(b, kTag);
    return @[buf_id(b), @(t ? t->uid : 0)];
}
// Returns all registered live buffers whose GPU address range contains v (O(log N + K)).
static size_t lookup_gpu_addresses(uint64_t v, NSMutableArray *outBufs, uint64_t *outBases,
                                   long *outUids, size_t maxOut) {
    uint64_t lo = atomic_load_explicit(&g_va_lo, memory_order_acquire);
    uint64_t hi = atomic_load_explicit(&g_va_hi, memory_order_acquire);
    if (v < 0x100000000ull || !lo || v < lo || v >= hi) return 0;   // cheap reject (data)
    size_t count = 0;
    LOCK;
    if (g_bufreg_dirty) bufreg_rebuild();
    if (g_bufreg_n > 0) bufreg_query_rec(0, g_bufreg_n - 1, v, outBufs, outBases, outUids, &count, maxOut);
    UNLOCK;
    return count;
}
// Returns the highest-priority registered live buffer containing GPU address v, or nil.
static id<MTLBuffer> lookup_gpu_address(uint64_t v, uint64_t *base) {
    NSMutableArray *matches = [NSMutableArray arrayWithCapacity:4];
    uint64_t bases[16];
    long uids[16];
    size_t n = lookup_gpu_addresses(v, matches, bases, uids, 16);
    if (!n) return nil;
    size_t best = 0;
    if (n > 1) {
        int bestScore = -1;
        long bestUid = -1;
        for (size_t i = 0; i < n; i++) {
            id<MTLBuffer> mb = matches[i];
            BOOL aliasable = NO;
            @try { aliasable = mb.isAliasable; } @catch (NSException *ex) {}
            int score = aliasable ? 0 : 1;
            if (score > bestScore || (score == bestScore && uids[i] > bestUid)) {
                best = i; bestScore = score; bestUid = uids[i];
            }
        }
    }
    if (base) *base = bases[best];
    return matches[best];
}

static NSString *buf_id(id b) {
    return [NSString stringWithFormat:@"0x%lx", (unsigned long)(uintptr_t)(__bridge void *)b];
}

// 64-bit hash of snapshot bytes, for the re-check at commit (a few GB/s).
static uint64_t snap_hash(const uint8_t *p, size_t n) {
    uint64_t h = 0x9e3779b97f4a7c15ull ^ n;
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        uint64_t w;
        memcpy(&w, p + i, 8);
        h = (h ^ w) * 0xff51afd7ed558ccdull;
        h ^= h >> 29;
    }
    for (; i < n; i++) h = (h ^ p[i]) * 0x100000001b3ull;
    return h ^ (h >> 32);
}

#define SCAN_BUFFER_MAX 4096   // scan the first bytes of bound buffers for embedded GPU pointers

// --------------------------------------------------------------------------- GPU-side snapshots
// A binding whose bytes are not final when its dispatch is encoded (pending GPU work, an
// unsatisfied event wait, an enqueued command buffer ahead: is_dirty, t_waitpend; or a private
// buffer) is copied on the GPU instead: a copy kernel dispatched into the
// application's own compute encoder right before the application's dispatch is ordered after
// exactly the work that dispatch is ordered after (same encoder, so the same fences, events,
// command buffer order and hazard tracking), and in a serial encoder before it, so it reads the
// bytes the dispatch reads. The copy only reads the application's buffer and writes a staging
// buffer of the recorder; the application's pipeline and the buffer indices the copy uses are
// set back from the tracked encoder state. The staging buffer is written to gpu.jsonl by the
// completion handler and released. The copies count against the snapshot budget like CPU
// snapshots; staging memory in flight is capped (inflight_cap). Also for the commands of an
// indirect command buffer, before their executeCommandsInBuffer (execute_icb); not for textures
// and not for Metal 4 encoders. Also for the 12 argument bytes of an indirect dispatch whose
// arguments are not final at encode time (t_ind, "indirect_args" on the dispatch line).
#define COPY_SRC 28            // the copy kernel's buffer indices: 28 (source), 29, 30
static NSString *const kCopySrc =
    @"#include <metal_stdlib>\n"
     "using namespace metal;\n"
     "kernel void mtlrec_copy(device const uchar *src [[buffer(28)]], device uchar *dst [[buffer(29)]],\n"
     "                        constant uint2 &a [[buffer(30)]], uint i [[thread_position_in_grid]]) {\n"
     "    uint lo = i * 16;\n"                  // a.x: bytes; a.y: src is 16-byte aligned
     "    if (lo >= a.x) return;\n"
     "    uint hi = min(lo + 16, a.x);\n"
     "    if (a.y && hi - lo == 16) { *(device uint4 *)(dst + lo) = *(device const uint4 *)(src + lo); return; }\n"
     "    for (uint k = lo; k < hi; k++) dst[k] = src[k];\n"
     "}\n"
     // Metal 4 (no setBytes): the word count is word 8 of the staging buffer (mtl4_copy)
     "kernel void mtlrec_copy4(device const uint *src [[buffer(0)]], device uint *st [[buffer(1)]],\n"
     "                         uint i [[thread_position_in_grid]]) { if (i < st[8]) st[i] = src[i]; }\n"
     "kernel void mtlrec_copy4_bytes(device const uchar *src [[buffer(0)]], device uchar *dst [[buffer(1)]],\n"
     "                               device const uint2 *meta [[buffer(2)]], uint i [[thread_position_in_grid]]) {\n"
     "    uint lo = i * 16, n = meta->x;\n"
     "    if (lo >= n) return;\n"
     "    uint hi = min(lo + 16, n);\n"
     "    if (meta->y && hi - lo == 16) { *(device uint4 *)(dst + lo) = *(device const uint4 *)(src + lo); return; }\n"
     "    for (uint k = lo; k < hi; k++) dst[k] = src[k];\n"
     "}\n";
static NSMutableArray *g_copy_psos;   // @[device, kernel name, pipeline | NSNull]

static id<MTLComputePipelineState> copy_pipeline_named(id<MTLDevice> dev, NSString *name) {
    LOCK;
    for (NSArray *a in g_copy_psos)
        if (a[0] == dev && [a[1] isEqual:name]) { id p = a[2]; UNLOCK; return p == [NSNull null] ? nil : p; }
    UNLOCK;
    NSError *err = nil;
    id<MTLLibrary> lib = [dev newLibraryWithSource:kCopySrc options:nil error:&err];
    id<MTLFunction> fn = [lib newFunctionWithName:name];
    id<MTLComputePipelineState> p = fn ? [dev newComputePipelineStateWithFunction:fn error:&err] : nil;
    if (!p) fprintf(stderr, "[mtlrec] GPU snapshots off: the copy kernel did not build (%s)\n",
                    err.localizedDescription.UTF8String ?: "?");
    LOCK; [g_copy_psos addObject:@[dev, name, p ?: (id)[NSNull null]]]; UNLOCK;
    return p;
}
static id<MTLComputePipelineState> copy_pipeline(id<MTLDevice> dev) { return copy_pipeline_named(dev, @"mtlrec_copy"); }

// Staging memory the GPU snapshots may hold at once: an eighth of the device's recommended
// working set, between 1 and 4 GiB (a llama.cpp graph copies its 17 MB tensor buffer before
// each of its 110 dispatches of one command buffer).
static unsigned long long inflight_cap(id<MTLDevice> dev) {
    unsigned long long w = 0;
    @try { w = dev.recommendedMaxWorkingSetSize / 8; } @catch (NSException *e) {}
    return MAX(1ull << 30, MIN(4ull << 30, w));
}

static BOOL enc_rt_clobbers_copy(RecEnc *e) {
    if (!e || !e->rtSlots) return NO;
    for (NSUInteger i = COPY_SRC; i < COPY_SRC + 3; i++)
        if ([e->rtSlots containsIndex:i]) return YES;
    return NO;
}

// Plan a GPU snapshot of bytes [start, start + n) of `b` for the dispatch being recorded.
// NO when there is none to plan into (a Metal 4 dispatch, GPU snapshots off) or over the
// staging cap; YES when this copy is planned (once per dispatch).
static BOOL plan_gpu_snapshot(id<MTLBuffer> b, NSUInteger start, NSUInteger n) {
    RecEnc *e = enc_state(t_enc);
    if (!g_gpu_on || !t_copies || !e || !e->cb || !b || !n || n > (1ull << 31)) return NO;
    NSUInteger blen = b.length;
    if (n > blen || start > blen - n) return NO;
    if (!e->mtl4 && enc_rt_clobbers_copy(e)) return NO;
    for (NSArray *p in t_copies)
        if (p[0] == b && [p[1] unsignedLongValue] == start && [p[2] unsignedLongValue] == n) return YES;
    LOCK;
    if (!g_gpu_inflight_max) g_gpu_inflight_max = inflight_cap(b.device);
    unsigned long long next_inflight = 0;
    BOOL ok = !__builtin_add_overflow(g_gpu_inflight, (unsigned long long)n, &next_inflight)
              && next_inflight <= g_gpu_inflight_max;
    if (ok) g_gpu_inflight = next_inflight;   // the budget counts what it stores (write_gpu_snaps)
    UNLOCK;
    if (ok) [t_copies addObject:@[b, @(start), @(n)]];
    return ok;
}

static void restore_encoder(id<MTLComputeCommandEncoder> enc, RecEnc *e) {
    static const uint8_t kEmptyByte = 0;
    if (e->pso) [enc setComputePipelineState:e->pso];
    NSDictionary *vfts = objc_getAssociatedObject(e, kVftBind);
    for (int i = COPY_SRC; i < COPY_SRC + 3; i++) {
        NSUInteger s = e->strides[i];
        NSData *by = e->bytes[i];
        id b = e->bufs[i];
        id vft = vfts[@(i)];
        if (vft) [enc setVisibleFunctionTable:vft atBufferIndex:(NSUInteger)i];
        else if (by && s == NOSTRIDE) [enc setBytes:(by.bytes ?: &kEmptyByte) length:by.length atIndex:(NSUInteger)i];
        else if (by) [enc setBytes:(by.bytes ?: &kEmptyByte) length:by.length attributeStride:s atIndex:(NSUInteger)i];
        else if (b && s == NOSTRIDE) [enc setBuffer:b offset:e->offs[i] atIndex:(NSUInteger)i];
        else if (b) [enc setBuffer:b offset:e->offs[i] attributeStride:s atIndex:(NSUInteger)i];
        else [enc setBuffer:nil offset:0 atIndex:(NSUInteger)i];
    }
}

// Encode the copies planned for dispatch `seq` (t_copies) into the application's encoder, right
// before its dispatch, and queue them on the command buffer for its completion handler. seq
// NSNull: a copy of no dispatch, whose gpu.jsonl line has the fields `extra` (execute_icb_pending).
static BOOL encode_gpu_snapshots(id<MTLComputeCommandEncoder> enc, RecEnc *e, id seq, NSDictionary *extra) {
    NSArray *plans = t_copies;
    t_copies = nil;
    if (!plans.count) return NO;
    if (enc_rt_clobbers_copy(e)) {
        unsigned long long lost = 0;
        for (NSArray *p in plans) lost += [p[2] unsignedLongLongValue];
        LOCK; g_gpu_inflight -= lost; UNLOCK;
        return NO;
    }
    BOOL prev_ours = t_ours;
    t_depth++;          // the hooks pass our calls through: not recorded, not in the events
    t_ours = YES;
    id<MTLDevice> dev = enc.device;
    id<MTLComputePipelineState> pso = nil;
    NSMutableArray *done = [NSMutableArray array];
    unsigned long long lost = 0;
    @try {
        pso = copy_pipeline(dev);
        if (pso) [enc setComputePipelineState:pso];
        NSUInteger tg = pso ? MIN((NSUInteger)256, pso.maxTotalThreadsPerThreadgroup) : 0;
        for (NSArray *p in plans) {
            id<MTLBuffer> b = p[0];
            NSUInteger start = [p[1] unsignedLongValue], n = [p[2] unsignedLongValue];
            if (!b || !pso || !tg) continue;
            NSUInteger blen = b.length;
            if (n > blen || start > blen - n) continue;
            id<MTLBuffer> st = stage_acquire(dev, n);
            if (!st) continue;
            uint64_t ga = 0;
            @try { ga = b.gpuAddress; } @catch (NSException *ex) {}
            uint32_t arg[2] = {(uint32_t)n, ga && (ga + start) % 16 == 0};
            [enc setBuffer:b offset:start atIndex:COPY_SRC];
            [enc setBuffer:st offset:0 atIndex:COPY_SRC + 1];
            [enc setBytes:arg length:sizeof arg atIndex:COPY_SRC + 2];
            [enc dispatchThreadgroups:MTLSizeMake(((n + 15) / 16 + tg - 1) / tg, 1, 1)
                threadsPerThreadgroup:MTLSizeMake(tg, 1, 1)];
            [done addObject:@[seq, buf_id(b), @(start), st, @(n), (t_icb_group ?: e->group) ?: (id)[NSNull null],
                              extra ?: (id)[NSNull null], [NSNull null]]];
        }
    } @catch (NSException *ex) {         // never into the program; the copies encoded stay
        fprintf(stderr, "[mtlrec] a GPU snapshot could not be encoded: %s\n", ex.reason.UTF8String ?: "?");
    } @finally {
        // Concurrent encoder: the program's dispatch must not write what any already-encoded copy still reads.
        @try {
            if (done.count && e->concurrent) [enc memoryBarrierWithScope:MTLBarrierScopeBuffers];
        } @catch (NSException *ex) {}
        @try {
            if (pso) restore_encoder(enc, e);
        } @catch (NSException *ex) {}
        t_ours = prev_ours;
        t_depth--;
    }
    for (NSArray *p in plans) lost += [p[2] unsignedLongLongValue];     // planned, not encoded
    for (NSArray *g in done) lost -= [g[4] unsignedLongLongValue];
    LOCK;
    g_gpu_inflight -= lost;
    [e->cb->gsnaps addObjectsFromArray:done];
    UNLOCK;
    return done.count > 0;
}

static void drop_gpu_snaps(NSArray *gs) {
    unsigned long long n = 0;
    for (NSArray *g in gs) n += [g[4] unsignedLongLongValue];
    if (!n) return;
    LOCK; g_gpu_inflight -= n; UNLOCK;
}

// Completion handler: one gpu.jsonl line per copy of the command buffer ({seq, buffer, start,
// len, blob, status}; blob null unless the command buffer completed and the bytes were stored;
// a copy of no dispatch has no seq and the fields its entry names), then the staging is released.
// In a concurrent encoder the copy and its dispatch run unordered with the other dispatches
// since the encoder's last buffer barrier, before and after it (the copy's own barrier orders
// only those before it ahead of the dispatch, not ahead of the copy): what they write may differ
// between the copy and the dispatch. Their seqs are "unordered" (-1: a command not seen).
static void write_gpu_snaps(RecCB *s, MTLCommandBufferStatus status) {
    LOCK;
    NSArray *gs = [s->gsnaps copy];
    [s->gsnaps removeAllObjects];
    m4_gsnaps_clear_locked(s);
    NSMutableArray *groups = [NSMutableArray array];      // encoding has ended: the groups are whole
    for (NSArray *g in gs) {
        NSMutableArray *u = [NSMutableArray array];
        if (g[5] != [NSNull null])
            for (NSNumber *q in g[5]) if (![q isEqual:g[0]]) [u addObject:q];
        [groups addObject:u];
    }
    UNLOCK;
    for (NSUInteger i = 0; i < gs.count; i++) @autoreleasepool {
        NSArray *g = gs[i];
        id<MTLBuffer> st = g[3];
        NSString *blob = nil;
        if (status == MTLCommandBufferStatusCompleted && st.contents) {
            blob = store_blob_aligned(st.contents, [g[4] unsignedLongValue], [g[2] unsignedLongValue]);
            stage_release(st);
        }
        NSMutableDictionary *l = [NSMutableDictionary dictionaryWithDictionary:
            @{@"buffer": g[1], @"start": g[2], @"len": g[4], @"blob": blob ?: (id)[NSNull null],
              @"status": @((NSInteger)status)}];
        if (g[0] != [NSNull null]) l[@"seq"] = g[0];
        if (g[6] != [NSNull null]) [l addEntriesFromDictionary:g[6]];
        if ([groups[i] count]) l[@"unordered"] = groups[i];
        write_line(&g_gpu, l);
    }
    drop_gpu_snaps(gs);
}

// One BufferBinding dict (+ raw snapshot bytes for pointer scanning). A valid snapshot of CPU
// memory is queued on `cb` for the re-check at commit (recheck_snapshots).
static NSMutableDictionary *binding_dict(id<MTLBuffer> b, NSInteger index, NSUInteger off, NSData **raw,
                                         RecCB *cb, long seq) {
    NSUInteger alloc = b.length;
    NSUInteger len = alloc > off ? alloc - off : 0;
    NSMutableDictionary *bb = [NSMutableDictionary dictionary];
    bb[@"index"] = @(index);
    bb[@"length"] = @(len);
    bb[@"offset"] = @(off);
    bb[@"buffer_id"] = buf_id(b);
    bb[@"alloc_length"] = @(alloc);
    bb[@"logical_length"] = [NSNull null];
    // Tensor extent registered by the recorded program for the op being encoded (a read-only
    // input's storage occupies [0, nbytes) of its MTLBuffer; the rest is allocator slack).
    bb[@"extent"] = [NSNull null];
    bb[@"extent_src"] = [NSNull null];
    if (atomic_load_explicit(&g_extents_count, memory_order_acquire) > 0) {
        LOCK;
        NSArray *ex = g_extents ? g_extents[@((uintptr_t)(__bridge void *)b)] : nil;
        if (ex && extent_matches_buf_locked(b, ex, 2) && [ex[1] unsignedLongLongValue] <= alloc) {
            bb[@"extent"] = @[@0, ex[1]];
            bb[@"extent_src"] = @"torch-input";
        }
        UNLOCK;
    }
    if (bb[@"extent"] == [NSNull null]) range_extent(b, off, alloc, bb);
    uint64_t ga = 0;
    @try { ga = b.gpuAddress; } @catch (NSException *e) {}
    bb[@"gpu_address"] = ga ? @(ga + off) : (id)[NSNull null];
    @try {
        id<MTLHeap> h = b.heap;
        if (h) {
            bb[@"heap_id"] = @(obj_uid(h));
            bb[@"heap_offset"] = @(b.heapOffset);
            bb[@"heap_size"] = @(h.size);
            bb[@"heap_type"] = (h.type == MTLHeapTypePlacement) ? @"placement" : @"automatic";
        }
    } @catch (NSException *e) {}
    id blob = [NSNull null];
    BOOL valid = NO;
    NSData *bytes = nil;
    // Kernels may address bytes before the binding offset (a negative-stride view binds its
    // last element and reads backwards, e.g. MLX copies of x[::-1]). The hardware bound is the
    // whole MTLBuffer, so when it fits the cap snapshot [0, alloc) and emit it as
    // data_before = [0, off) + data = [off, alloc). Otherwise fall back to [off, alloc).
    NSUInteger start = (off > 0 && off <= alloc && alloc <= g_snap_max) ? 0 : off;
    // Over the cap: snapshot a window [off, off + cap) instead of nothing. Libraries that put
    // many tensors in one large MTLBuffer (ggml) bind each tensor at its offset; the kernel
    // reads from there. The loader sees len(data) < length: the bytes after the window are
    // unknown (generated, tainted in the interpreter), the window itself is exact.
    NSUInteger slen = len;
    if (len > g_snap_max && g_snap_window) slen = g_snap_max;
    if (g_snapshot && !t_nosnap && off <= alloc && slen <= g_snap_max) {
        BOOL dirty = is_dirty(b) || t_waitpend;
        NSData *whole = nil;
        NSUInteger wlen = (off - start) + slen;  // start <= off
        BOOL cpu = cpu_visible(b), priv = b.storageMode == MTLStorageModePrivate;
        BOOL cpuok = cpu ? !dirty : priv && g_snap_private && !dirty;
        BOOL gpu = (cpu || priv) && (!cpuok || g_gpu_snap == 2) && plan_gpu_snapshot(b, start, wlen);
        if (gpu && !cpuok) {
            // The GPU copy is the snapshot (gpu.jsonl); the CPU bytes serve the pointer scan only.
            bb[@"snap"] = @"gpu";
            if (cpu) {
                int gsup = guard_suppress_push();
                bytes = [NSData dataWithBytes:(uint8_t *)b.contents + off length:MIN(slen, SCAN_BUFFER_MAX)];
                guard_suppress_pop(gsup);
            }
        } else if (cpu) {
            int gsup = guard_suppress_push();
            whole = [NSData dataWithBytes:(uint8_t *)b.contents + start length:wlen];
            guard_suppress_pop(gsup);
            valid = !dirty;
        } else if (g_snap_private && !dirty && b.storageMode == MTLStorageModePrivate) {
            whole = private_snapshot(b, start, wlen);
            valid = whole != nil;
        }
        if (whole) {
            NSUInteger k = off - start;
            bytes = k ? [whole subdataWithRange:NSMakeRange(k, slen)] : whole;
            // A window of a buffer that pending GPU work touches is not emitted: it would only
            // be generated data in the interpreter. The blob holds bytes [start, start + wlen)
            // of the buffer: data from the offset, data_before [0, off) when start is 0.
            NSString *id = (slen == len || valid) ? store_blob_aligned(whole.bytes, wlen, start) : nil;
            if (id) blob = @{@"id": id, @"start": @(start), @"len": @(wlen)};
            else valid = NO;
            if (valid && cb) {
                NSObject *hval = @(snap_hash(whole.bytes, wlen));
                NSArray *c = @[@(seq), wbox(b), @(start), @(wlen), hval, buf_id(b)];
                LOCK; [cb->checks addObject:c]; UNLOCK;
            }
        }
    }
    bb[@"data"] = [NSNull null];
    bb[@"data_before"] = [NSNull null];
    if (blob != [NSNull null]) bb[@"blob"] = blob;
    bb[@"data_valid"] = @(valid);
    if (raw) *raw = bytes;
    return bb;
}

// The dedupe signature of a launch: two launches with the same one have the same
// launch signature in the Lean recording/pipeline reader, so the analysis takes a skipped launch as
// represented by a recorded one (see tests/test_recorder_and_api.py). Its parts: kernel, code (code_key:
// source or library, function constants, linked functions), dispatch kind, grid and
// threadgroup size, threadgroup memory, setBytes data, each buffer binding's length, offset and
// PyTorch input extent, the bound textures' descriptions (TEX_SIG_KEYS) and the
// "(unsupported)" words of its origin (what the analysis cannot model). GPU pointers stored in memory and useResource: are not in it; record_dispatch_state
// never skips a signature whose recorded launch had any, nor a launch whose indirect arguments
// are known only from its own GPU copy. nil (never skip) when the code is unknown.
#define TEX_SIG_KEYS (@[@"type", @"pixel_format", @"width", @"height", @"depth", @"mipmap_levels", \
    @"array_length", @"buffer_offset", @"bytes_per_row"])
static NSString *dedupe_signature(RecEnc *e, NSDictionary *prov, NSString *kind, MTLSize grid, MTLSize tpt,
                                  NSString *origin, NSArray *ftables) {
    if (e->used.count > 0) return nil;
    NSString *code = prov[@"code_key"];
    if (![code isKindOfClass:[NSString class]]) return nil;
    NSMutableString *sig = [NSMutableString stringWithFormat:@"%@|%@|%@|%lu,%lu,%lu|%lu,%lu,%lu",
        prov[@"kernel"], code, kind, (unsigned long)grid.width, (unsigned long)grid.height,
        (unsigned long)grid.depth, (unsigned long)tpt.width, (unsigned long)tpt.height, (unsigned long)tpt.depth];
    for (NSString *w in [origin componentsSeparatedByString:@" "])
        if ([w hasSuffix:@"(unsupported)"]) [sig appendFormat:@"|%@", w];
    for (int i = 0; i < MAXB; i++) if (e->tgset[i]) [sig appendFormat:@"|t%d:%lu", i, (unsigned long)e->tgmem[i]];
    for (NSNumber *k in [e->texs.allKeys sortedArrayUsingSelector:@selector(compare:)]) {
        NSDictionary *t = e->texs[k];
        [sig appendFormat:@"|x%@", k];
        for (NSString *f in TEX_SIG_KEYS) [sig appendFormat:@",%@", t[f] ?: @""];
    }
    if (ftables.count) {
        NSString *fh = json_sha256(ftables);
        if (!fh) return nil;
        [sig appendFormat:@"|ft:%@", fh];
    }
    const void *aliasPtrs[MAXB];
    int nAlias = 0;
    for (int i = 0; i < MAXB; i++) {
        if (e->bytes[i]) {
            [sig appendFormat:@"|b%d:%@", i, [e->bytes[i] base64EncodedStringWithOptions:0]];
            if (e->strides[i] != NOSTRIDE) [sig appendFormat:@":s%lu", (unsigned long)e->strides[i]];
        } else if (e->nilset[i]) {
            [sig appendFormat:@"|n%d", i];
        } else if (e->bufs[i]) {
            id<MTLBuffer> b = e->bufs[i];
            if (!b) continue;                 // freed since the check
            const void *bp = (__bridge const void *)b;
            int aid = -1;
            for (int a = 0; a < nAlias; a++) if (aliasPtrs[a] == bp) { aid = a; break; }
            if (aid < 0 && nAlias < MAXB) { aid = nAlias; aliasPtrs[nAlias++] = bp; }
            [sig appendFormat:@"|m%d:%lu+%lu:a%d", i, (unsigned long)b.length, (unsigned long)e->offs[i], aid];
            if (e->strides[i] != NOSTRIDE) [sig appendFormat:@":s%lu", (unsigned long)e->strides[i]];
            BOOL has_ext = NO;
            if (atomic_load_explicit(&g_extents_count, memory_order_acquire) > 0) {
                LOCK;
                NSArray *ex = g_extents ? g_extents[@((uintptr_t)(__bridge void *)b)] : nil;
                if (ex && extent_matches_buf_locked(b, ex, 2) && [ex[1] unsignedLongLongValue] <= b.length) {
                    [sig appendFormat:@"e%@", ex[1]];
                    has_ext = YES;
                }
                UNLOCK;
            }
            if (!has_ext && atomic_load_explicit(&g_ranges_count, memory_order_acquire) > 0) {
                LOCK;
                NSArray *rs = g_ranges ? g_ranges[@((uintptr_t)(__bridge void *)b)] : nil;
                for (NSArray *r in [rs reverseObjectEnumerator]) {
                    if (!extent_matches_buf_locked(b, r, 2)) continue;
                    unsigned long long lo = [r[0] unsignedLongLongValue], hi = [r[1] unsignedLongLongValue];
                    if (lo <= e->offs[i] && e->offs[i] < hi && hi <= b.length) {
                        [sig appendFormat:@"a%llu:%llu", lo, hi];
                        break;
                    }
                }
                UNLOCK;
            }
        }
    }
    return sig;
}

// Precise, conservative MTLResidencySet commit-state model:
// Allocations are buffered in pendingAdd / pendingRemove / pendingRemoveAll until commit
// applies them to `committed`. A residency set makes its committed allocations (and their
// heap-allocated resources) resident for a dispatch when requested globally (`requestResidency`
// without `endResidency`), attached to the dispatch's command buffer (`useResidencySet:`), or
// attached to the dispatch's queue (`addResidencySet:`, conservatively any queue for Metal 4).
// Any post-dispatch commit/request/attach while a CB with "none" dispatches is still open emits
// a "late-residency" meta note so promote_residency never over-promotes to DEFINITE.
@interface RecRSet : NSObject {
@public
    NSHashTable *pendingAdd;    // weak allocations added since last commit
    NSHashTable *pendingRemove; // weak allocations removed since last commit
    BOOL pendingRemoveAll;      // removeAllAllocations called since last commit
    NSHashTable *committed;     // weak allocations committed in this set
    NSHashTable *queues;        // weak command queues this set is attached to
    BOOL requested;             // requestResidency active (cleared by endResidency)
    uint64_t commitGen;         // monotonic generation per commit()
    NSMapTable *lastAddGen;     // weak allocation -> NSNumber(commitGen) of last commit that added it
}
@end
@implementation RecRSet @end

static const void *kRSet = &kRSet;         // MTLResidencySet -> RecRSet
static const void *kQRsets = &kQRsets;     // MTLCommandQueue / MTL4CommandQueue -> NSHashTable(weak RecRSet)
static const void *kHeapBufs = &kHeapBufs; // MTLHeap -> NSHashTable(weak MTLBuffer)
static uint64_t g_rset_gen;                // incremented under LOCK on any residency grant (TOCTOU guard)

static RecRSet *rset_state(id rs) {
    if (!rs) return nil;
    LOCK;
    RecRSet *s = objc_getAssociatedObject(rs, kRSet);
    if (!s) {
        s = [RecRSet new];
        s->pendingAdd = [NSHashTable weakObjectsHashTable];
        s->pendingRemove = [NSHashTable weakObjectsHashTable];
        s->committed = [NSHashTable weakObjectsHashTable];
        s->queues = [NSHashTable weakObjectsHashTable];
        s->lastAddGen = [NSMapTable weakToStrongObjectsMapTable];
        objc_setAssociatedObject(rs, kRSet, s, OBJC_ASSOCIATION_RETAIN);
        if (g_rsets) [g_rsets addObject:s];
    }
    UNLOCK;
    return s;
}

static void cb_residency_late(RecCB *cb) {
    if (!cb) return;
    LOCK;
    NSArray *seqs = cb->noneSeqs.count ? [cb->noneSeqs copy] : nil;
    [cb->noneSeqs removeAllObjects];
    UNLOCK;
    if (seqs.count) write_line(&g_meta, @{@"phase": @"note", @"what": @"late-residency", @"seqs": seqs});
}

static void global_residency_late(void) {
    if (!g_live_cbs) return;
    NSMutableArray *seqs = [NSMutableArray array];
    LOCK;
    for (RecCB *s in g_live_cbs.allObjects) {
        if (!atomic_load(&s->finished) && s->noneSeqs.count) {
            [seqs addObjectsFromArray:s->noneSeqs];
            [s->noneSeqs removeAllObjects];
        }
    }
    UNLOCK;
    if (seqs.count) write_line(&g_meta, @{@"phase": @"note", @"what": @"late-residency", @"seqs": seqs});
}

static void queue_add_rset(id q, id rs) {
    if (!q || !rs) return;
    hook_residency_set_class(object_getClass(rs));
    RecRSet *s = rset_state(rs);
    LOCK;
    NSHashTable *qs = objc_getAssociatedObject(q, kQRsets);
    if (!qs) {
        qs = [NSHashTable weakObjectsHashTable];
        objc_setAssociatedObject(q, kQRsets, qs, OBJC_ASSOCIATION_RETAIN);
    }
    [qs addObject:s];
    [s->queues addObject:q];
    g_rset_gen++;
    UNLOCK;
    global_residency_late();
}

static void queue_remove_rset(id q, id rs) {
    if (!q || !rs) return;
    RecRSet *s = objc_getAssociatedObject(rs, kRSet);
    if (!s) return;
    LOCK;
    NSHashTable *qs = objc_getAssociatedObject(q, kQRsets);
    [qs removeObject:s];
    [s->queues removeObject:q];
    UNLOCK;
}

static void cb_use_rset(id cb, id rs) {
    if (!cb || !rs) return;
    hook_residency_set_class(object_getClass(rs));
    RecRSet *s = rset_state(rs);
    RecCB *cbst = objc_getAssociatedObject(cb, kState) ?: cb_state(cb);
    if (!cbst) return;
    LOCK;
    [cbst->rsets addObject:s];
    g_rset_gen++;
    UNLOCK;
    cb_residency_late(cbst);
}

// Residency of a buffer a dispatch reaches without a binding (useResource or a
// GPU address in its bound bytes): "use" (useResource on the encoder), "bound" (bound at an
// index for an earlier dispatch of the encoder), "heap" (its heap was given to useHeap), "set"
// (it, or its heap, is committed in an active residency set), else "none".
static NSString *residency(RecEnc *e, id<MTLBuffer> r) {
    if ([e->used containsObject:r]) return @"use";
    if ([e->everBound containsObject:r]) return @"bound";
    if (!e->mtl4 && e->texBufs) {
        for (id tb in [e->texBufs objectEnumerator]) {
            if (tb == r) return @"texture";
        }
    }
    id h = r.heap;
    if (h && [e->usedHeaps containsObject:h]) return @"heap";
    BOOL in = NO;
    LOCK;
    RecCB *cb = e->cb;
    id qobj = cb ? cb->queueObj : nil;
    NSHashTable *qsets = qobj ? objc_getAssociatedObject(qobj, kQRsets) : nil;
    BOOL unknownQ = (cb == nil || cb->isMtl4 || qobj == nil);
    for (RecRSet *rs in g_rsets) {
        BOOL has = [rs->committed containsObject:r] || (h && [rs->committed containsObject:h]);
        if (!has) continue;
        if (rs->requested ||
            (cb && cb->rsets && [cb->rsets containsObject:rs]) ||
            (qsets && [qsets containsObject:rs]) ||
            (unknownQ && rs->queues.anyObject != nil)) {
            in = YES;
            break;
        }
    }
    UNLOCK;
    return in ? @"set" : @"none";
}
static void residency_late(RecEnc *e) {
    if (!e || !e->noneSeqs.count) return;
    NSArray *seqs = [e->noneSeqs copy];
    [e->noneSeqs removeAllObjects];
    if (e->cb) {
        LOCK;
        for (NSNumber *sq in seqs) [e->cb->noneSeqs removeObject:sq];
        UNLOCK;
    }
    write_line(&g_meta, @{@"phase": @"note", @"what": @"late-residency", @"seqs": seqs});
}

static void record_dispatch_state_post_touch(RecCB *cb, RecEnc *e, NSArray *bound, long seq);
static void record_dispatch_state(RecEnc *e, NSString *kind, MTLSize grid, MTLSize tpt, NSString *note);
static BOOL put_textures(NSMutableDictionary *d, RecEnc *e);
static const void *kATObj = &kATObj;  // on an encoder: the argument table the program set (mtl4_copy)
static BOOL mtl4_copy(id enc, RecEnc *e, uint64_t addr, NSUInteger words, id seq, NSDictionary *extra);
static void encode_mtl4_gpu_snapshots(id enc, RecEnc *e, id seq, NSDictionary *extra);
static void record_dispatch(id enc, NSString *kind, MTLSize grid, MTLSize tpt, NSString *note) {
    RecEnc *e = enc_state(enc);
    if (!e) { note_unsupported(@"dispatch on an encoder created outside the hooked command buffers"); return; }
    // the pool lets go of the bound buffers now: the program's thread may never drain its own
    // (a Python main thread), which would keep freed buffers alive
    @autoreleasepool {
        __attribute__((objc_precise_lifetime)) NSMutableArray *copies = g_gpu_on ? [NSMutableArray array] : nil;
        t_enc = enc;
        t_copies = copies;
        record_dispatch_state(e, kind, grid, tpt, note);
        t_enc = nil;
        t_copies = nil;
    }
}

// One dispatch from encoder-like state (a compute encoder's, or the state an indirect command
// buffer command executes with).
static void record_dispatch_state(RecEnc *e, NSString *kind, MTLSize grid, MTLSize tpt, NSString *note) {
    NSDictionary *prov = get_prov(e->pso);
    NSMutableDictionary *d = [NSMutableDictionary dictionary];
    long seq;
    cb_active(e->cb);         // before its seq: see on_sigterm
    LOCK;
    seq = atomic_fetch_add_explicit(&g_seq, 1, memory_order_acq_rel);
    [e->group addObject:@(seq)];
    UNLOCK;
    t_seq_out = seq;
    d[@"kernel"] = prov[@"kernel"] ?: @"<unknown>";
    d[@"library_kind"] = prov[@"library_kind"] ?: @"unknown";
    d[@"library_path"] = prov[@"library_path"] ?: [NSNull null];
    put_source(d, prov[@"source"]);
    d[@"compile_options"] = offload_compile_options(prov[@"compile_options"] ?: @{}, 8);
    d[@"function_constants"] = prov[@"function_constants"] ?: @{};
    // Apple code and linked functions (lean/AIRLean/Rec/Recording.lean)
    for (NSString *k in @[@"caller_image", @"loader_image", @"linked_libraries", @"linked_blob", @"linked_functions", @"linked_groups",
                          @"binary_archives", @"preloaded_libraries", @"pipeline_options", @"pipeline_stats"])
        if (prov[k]) d[k] = prov[k];
    if ([d[@"preloaded_libraries"] isKindOfClass:[NSArray class]])
        d[@"preloaded_libraries"] = offload_dylib_list(d[@"preloaded_libraries"], 8);
    ensure_linked_blob(e->pso, prov, d);
    if (!d[@"pipeline_stats"] && e->pso) {
        NSDictionary *ps = pso_pipeline_stats(e->pso);
        if (ps) d[@"pipeline_stats"] = ps;
    }
    d[@"dispatch_kind"] = kind;
    d[@"grid"] = size3(grid);
    d[@"threads_per_threadgroup"] = size3(tpt);
    NSMutableDictionary *tg = [NSMutableDictionary dictionary];
    for (int i = 0; i < MAXB; i++) if (e->tgset[i]) tg[[NSString stringWithFormat:@"%d", i]] = @(e->tgmem[i]);
    d[@"threadgroup_memory"] = tg;
    NSMutableString *origin = [NSMutableString stringWithFormat:@"rec:pid=%d", atomic_load_explicit(&g_pid, memory_order_relaxed)];
    if (t_m4) [origin appendFormat:@" %@", t_m4];
    if (note) [origin appendFormat:@" %@", note];
    if (prov[@"note"]) [origin appendFormat:@" %@", prov[@"note"]];
    if (e->textures) [origin appendString:@" textures-bound(unsupported)"];
    if (e->heaps) [origin appendString:@" useHeap(resources-not-enumerated)"];
    BOOL tables = e->tables;
    for (id r in e->used) tables |= [r conformsToProtocol:@protocol(MTLVisibleFunctionTable)];
    if (tables) [origin appendString:@" function-table(unsupported)"];
    if (e->tables) put_function_tables(d, e, seq);
    if (e->rtSlots.count) [origin appendString:@" raytracing(unsupported)"];
    if (e->rtAccels.count) {
        NSMutableArray *accelsOut = [NSMutableArray array];
        NSArray *keys = [e->rtAccels.allKeys sortedArrayUsingSelector:@selector(compare:)];
        for (NSNumber *k in keys) {
            [accelsOut addObject:@{@"index": k, @"descriptor": e->rtAccels[k]}];
        }
        d[@"acceleration_structures"] = accelsOut;
    }
    if (e->rtIft) d[@"rt_has_ift"] = @YES;
    if (e->stageIn) [origin appendString:@" stage-in(unsupported)"];
    d[@"origin"] = origin;
    // Test suites and models repeat the same launch many times: after N snapshots of a launch
    // signature, record it without data (MTLREC_DEDUPE_N). Under a byte budget (MTLREC_MAX_BYTES),
    // allocate fairly across signatures: unseen signatures (seen == 0) may use up to the full
    // budget, while repeated snapshots (seen >= 1) stop at budget >> seen so reserve remains for
    // new signatures.
    t_nosnap = NO;
    t_waitpend = g_snapshot && (waits_pending() || enqueued_ahead(e->cb));
    NSString *skipped = nil, *sig = nil;
    if ((g_dedupe_n > 0 || g_max_bytes > 0) && !t_ind && !t_ind4 && !t_icb_pend)
        sig = dedupe_signature(e, prov, kind, grid, tpt, origin, d[@"function_tables"]);
    unsigned long long estBytes = 0;
    if (g_max_bytes > 0 && g_snapshot) {
        estBytes = 512;
        for (int i = 0; i < MAXB; i++) {
            id<MTLBuffer> b = e->bufs[i];
            if (!b) continue;
            NSUInteger alloc = b.length, off = e->offs[i];
            NSUInteger len = alloc > off ? alloc - off : 0;
            if (len > g_snap_max) {
                if (g_snap_window) len = g_snap_max;
                else continue;
            }
            estBytes += (unsigned long long)len;
        }
    }
    unsigned long long reserved = 0;
    LOCK;
    NSUInteger seen = sig ? [g_sigs countForObject:sig] : 0;
    BOOL keep = (sig && [g_keepsigs containsObject:sig]) || kernel_is_kept(d[@"kernel"]);
    if (sig && keep) [g_keepsigs addObject:sig];
    if (g_max_bytes > 0) {
        unsigned long long cap = (sig && seen > 0 && !keep)
            ? (g_max_bytes >> (seen < 30 ? seen : 30))
            : g_max_bytes;
        unsigned long long used = atomic_load_explicit(&g_out_bytes, memory_order_relaxed)
                                + atomic_load_explicit(&g_budget_reserved, memory_order_relaxed);
        if (used >= cap) skipped = @"budget";
    }
    if (!skipped && g_dedupe_n > 0 && sig && seen >= (NSUInteger)g_dedupe_n && !keep)
        skipped = @"dedupe";
    if (!skipped) {
        if (sig) [g_sigs addObject:sig];
        if (estBytes > 0) {
            atomic_fetch_add_explicit(&g_budget_reserved, estBytes, memory_order_relaxed);
            reserved = estBytes;
        }
    }
    UNLOCK;
    t_nosnap = skipped != nil;
    NSMutableArray *bufs = [NSMutableArray array], *byts = [NSMutableArray array], *nils = [NSMutableArray array];
    NSMutableArray *res = [NSMutableArray array], *fix = [NSMutableArray array];
    RecCB *cb = e->cb;
    NSMutableArray *bound = [NSMutableArray array];       // @[index, buffer, offset]
    NSMutableDictionary *boundRaw = [NSMutableDictionary dictionary]; // @(index) -> NSData
    NSMutableDictionary *resRaw = [NSMutableDictionary dictionary];   // buf_id -> NSData
    NSMutableSet *known = [NSMutableSet set];             // buffer ids already recorded
    NSMutableArray *scan = [NSMutableArray array];        // @[@"bytes"|@"buffer", index, NSData]
    NSMutableArray *unscannedPriv = [NSMutableArray array];
    NSMutableArray *unscannedPrivRes = [NSMutableArray array];
    NSMutableArray *freedUids = nil; // @[index, @(uid)] for weak bindings already deallocated
    for (int i = 0; i < MAXB; i++) {
        if (e->bytes[i]) {
            NSMutableDictionary *bd = [@{@"index": @(i), @"data": [e->bytes[i] base64EncodedStringWithOptions:0]} mutableCopy];
            if (e->strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(e->strides[i]);
            [byts addObject:bd];
            [scan addObject:@[@"bytes", @(i), e->bytes[i]]];
            continue;
        }
        if (e->nilset[i]) { [nils addObject:@(i)]; continue; }
        id<MTLBuffer> b = e->bufs[i];
        if (!b) {
            if (e->buf_uids[i] != 0) {
                if (!freedUids) freedUids = [NSMutableArray array];
                [freedUids addObject:@[@(i), @(e->buf_uids[i])]];
            }
            continue;
        }
        NSData *raw = nil;
        NSMutableDictionary *bd = binding_dict(b, i, e->offs[i], &raw, cb, seq);
        if (e->strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(e->strides[i]);
        [bufs addObject:bd];
        [bound addObject:@[@(i), b, @(e->offs[i])]];
        [known addObject:buf_id(b)];
        // argument buffers sit at the binding offset (tinygrad master binds one large buffer
        // of per-kernel argument blocks): scan the first SCAN_BUFFER_MAX bytes
        if (raw.length) {
            boundRaw[@(i)] = raw.length <= SCAN_BUFFER_MAX ? raw : [raw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)];
            [scan addObject:@[@"buffer", @(i), boundRaw[@(i)]]];
        }
        else if (!skipped && b.storageMode == MTLStorageModePrivate && b.length >= 8)
            [unscannedPriv addObject:@(i)];
    }
    // Resources made resident explicitly (useResource:) and not bound at an index.
    NSMutableArray *extra = [NSMutableArray array];
    for (id r in e->used)
        if ([r conformsToProtocol:@protocol(MTLBuffer)] && ![known containsObject:buf_id(r)]) {
            [known addObject:buf_id(r)];   // once, even if also found by the pointer scan
            [extra addObject:r];
        }
    // GPU pointers passed by value (bounded BFS up to depth 3 across indirect resource buffers).
    // scan entries: @[@"bytes"|"buffer"|"resource", index_or_bufid, NSData, @(depth)]
    static const int MAX_PTR_DEPTH = 3;
    static const NSUInteger MAX_PTR_EXTRA = 256;
    NSUInteger ptrExtra = 0;
    LOCK;
    uint64_t rsetGen = g_rset_gen;
    UNLOCK;
    NSMutableArray *queue = [NSMutableArray arrayWithCapacity:scan.count];
    for (NSArray *sc in scan) [queue addObject:@[sc[0], sc[1], sc[2], @0]];
    NSMutableDictionary *resDicts = [NSMutableDictionary dictionary]; // buf_id -> binding_dict
    NSMutableSet *aliasCovered = [NSMutableSet set];                  // aliased buf_ids whose primary is resident
    NSMutableSet *uncoveredPrimary = [NSMutableSet set];              // buf_ids matched without a resident primary
    // Also snapshot and enqueue explicitly-resident (useResource:) buffers for depth-1 pointer scan.
    for (id<MTLBuffer> r in extra) {
        NSData *rraw = nil;
        NSMutableDictionary *bd = binding_dict(r, -1, 0, &rraw, cb, seq);
        NSString *rid = buf_id(r);
        resDicts[rid] = bd;
        if (rraw.length) {
            NSData *slice = rraw.length <= SCAN_BUFFER_MAX ? rraw :
                            [rraw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)];
            resRaw[rid] = slice;
            [queue addObject:@[@"resource", rid, slice, @1]];
        } else if (!skipped && r.storageMode == MTLStorageModePrivate && r.length >= 8) {
            [unscannedPrivRes addObject:rid];
        }
    }
    for (NSUInteger qi = 0; qi < queue.count; qi++) {
        NSArray *sc = queue[qi];
        NSString *skind = sc[0];
        id holder = sc[1];
        NSData *raw = sc[2];
        int depth = [sc[3] intValue];
        const uint8_t *p = raw.bytes;
        for (NSUInteger off = 0; off + 8 <= raw.length; off += 8) {
            uint64_t v; memcpy(&v, p + off, 8);
            NSMutableArray *matches = [NSMutableArray arrayWithCapacity:4];
            uint64_t bases[16];
            long uids[16];
            size_t nm = lookup_gpu_addresses(v, matches, bases, uids, 16);
            if (!nm) continue;
            size_t best = 0;
            BOOL bestResident = NO;
            if (nm > 1) {
                int bestScore = -1;
                long bestUid = -1;
                for (size_t mi = 0; mi < nm; mi++) {
                    id<MTLBuffer> mb = matches[mi];
                    BOOL isRes = ![residency(e, mb) isEqualToString:@"none"];
                    BOOL aliasable = NO;
                    @try { aliasable = mb.isAliasable; } @catch (NSException *ex) {}
                    int score = (isRes ? 4 : 0) + (aliasable ? 0 : 2);
                    if (score > bestScore || (score == bestScore && uids[mi] > bestUid)) {
                        best = mi; bestScore = score; bestUid = uids[mi]; bestResident = isRes;
                    }
                }
            } else {
                bestResident = ![residency(e, matches[0]) isEqualToString:@"none"];
            }
            // Register primary target matches[best] first so an alias never displaces it at MAX_PTR_EXTRA.
            for (size_t step = 0; step < nm; step++) {
                size_t mi = (step == 0) ? best : (step <= best ? step - 1 : step);
                id<MTLBuffer> mt = matches[mi];
                NSString *mtid = buf_id(mt);
                if (![known containsObject:mtid] && ptrExtra < MAX_PTR_EXTRA) {
                    [known addObject:mtid];
                    [extra addObject:mt];
                    ptrExtra++;
                    if (depth + 1 < MAX_PTR_DEPTH) {
                        NSData *traw = nil;
                        NSMutableDictionary *bd = binding_dict(mt, -1, 0, &traw, cb, seq);
                        resDicts[mtid] = bd;
                        if (traw.length) {
                            NSData *slice = traw.length <= SCAN_BUFFER_MAX ? traw :
                                            [traw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)];
                            resRaw[mtid] = slice;
                            [queue addObject:@[@"resource", mtid, slice, @(depth + 1)]];
                        } else if (!skipped && mt.storageMode == MTLStorageModePrivate && mt.length >= 8) {
                            [unscannedPrivRes addObject:mtid];
                        }
                    }
                }
            }
            id<MTLBuffer> t = matches[best];
            uint64_t base = bases[best];
            NSString *tid = buf_id(t);
            if (![known containsObject:tid]) continue;
            NSMutableDictionary *fx;
            if ([skind isEqualToString:@"resource"]) {
                fx = [@{@"in": @"resource", @"buffer": holder, @"offset": @(off),
                        @"target": tid, @"target_offset": @(v - base)} mutableCopy];
            } else {
                fx = [@{@"in": skind, @"index": holder, @"offset": @(off),
                        @"target": tid, @"target_offset": @(v - base)} mutableCopy];
            }
            if (!bestResident) {
                for (size_t mi = 0; mi < nm; mi++) [uncoveredPrimary addObject:buf_id(matches[mi])];
            }
            if (nm > 1) {
                NSMutableArray *aliases = [NSMutableArray arrayWithCapacity:nm - 1];
                for (size_t mi = 0; mi < nm; mi++) {
                    if (mi == best) continue;
                    NSString *aid = buf_id(matches[mi]);
                    if (![known containsObject:aid]) continue;
                    [aliases addObject:@{@"target": aid, @"target_offset": @(v - bases[mi])}];
                    if (bestResident) [aliasCovered addObject:aid];
                }
                if (aliases.count) fx[@"aliases"] = aliases;
            }
            [fix addObject:fx];
        }
    }
    BOOL none = NO;
    for (id<MTLBuffer> r in extra) {
        NSString *rid = buf_id(r);
        NSMutableDictionary *bd = resDicts[rid] ?: binding_dict(r, -1, 0, NULL, cb, seq);
        NSString *rs = residency(e, r);
        if ([rs isEqualToString:@"none"] && [aliasCovered containsObject:rid] && ![uncoveredPrimary containsObject:rid]) {
            rs = @"alias";
        }
        bd[@"resident"] = rs;
        none = none || [rs isEqualToString:@"none"];
        [res addObject:bd];
        [bound addObject:@[@(-1), r, @0]];
    }
    if (none) {
        BOOL lateNow = NO;
        LOCK;
        if (g_rset_gen != rsetGen) {
            lateNow = YES;
        } else {
            [e->noneSeqs addObject:@(seq)];
            if (e->cb) [e->cb->noneSeqs addObject:@(seq)];
        }
        UNLOCK;
        if (lateNow) write_line(&g_meta, @{@"phase": @"note", @"what": @"late-residency", @"seqs": @[@(seq)]});
    }
    // Include backing MTLBuffers of bound buffer-backed textures in resources (for Stage B
    // texture-backed buffer views) and in `bound` (so the dispatch event lists their uid).
    NSArray *tbKeys = e->texBufs ? [[[e->texBufs keyEnumerator] allObjects] sortedArrayUsingSelector:@selector(compare:)] : nil;
    for (NSNumber *k in tbKeys) {
        id<MTLBuffer> tb = [e->texBufs objectForKey:k];
        if (!tb) continue;
        BOOL tseen = NO;
        for (NSArray *a in bound) if (a[1] == tb) { tseen = YES; break; }
        if (!tseen) {
            NSMutableDictionary *bd = binding_dict(tb, -1, 0, NULL, cb, seq);
            bd[@"resident"] = @"texture";
            [res addObject:bd];
            [bound addObject:@[@(-1), tb, @0]];
        }
    }
    BOOL anyIcb = NO;
    collect_icb_pso_fixups(e, cb, seq, bound, boundRaw, resRaw, d, &anyIcb);
    // a signature whose launch reaches memory through GPU pointers, useResource: or ICB handles is never
    // skipped (where the pointers lead is not part of it, see dedupe_signature)
    if (sig && !skipped && (fix.count || res.count || anyIcb)) { LOCK; [g_keepsigs addObject:sig]; UNLOCK; }
    d[@"buffers"] = bufs;
    if (nils.count) d[@"nil_buffers"] = nils;
    d[@"bytes_args"] = byts;
    d[@"resources"] = res;
    d[@"pointer_fixups"] = fix;
    if (unscannedPriv.count) d[@"private_unscanned_buffers"] = unscannedPriv;
    if (unscannedPrivRes.count) d[@"private_unscanned_resources"] = unscannedPrivRes;
    if (skipped) d[@"skipped"] = skipped;
    (void)put_textures(d, e);
    d[@"seq"] = @(seq);
    d[@"command_buffer"] = @(cb ? cb->cbid : 0);
    d[@"fmt"] = @(atoi(MTLREC_FORMAT_VERSION));    // the major version
    if (t_ind) {
        // Arguments the GPU may still write: copied on the GPU like a binding;
        // the reader takes the grid from that copy (recording.apply_gpu_snapshots)
        d[@"indirect_args"] = @{@"buffer": buf_id(t_ind), @"offset": @(t_ind_off)};
        NSUInteger ilen = [(id<MTLBuffer>)t_ind length];
        if (g_snapshot && !t_nosnap && ilen >= 12 && t_ind_off <= ilen - 12)
            plan_gpu_snapshot(t_ind, t_ind_off, 12);
    } else if (t_ind4) {
        // Metal 4: copied on the GPU too (mtl4_copy), 24 bytes for dispatchThreadsWithIndirectBuffer:
        // (threads per grid, then per threadgroup: "len" 24)
        uint64_t base = 0;
        id<MTLBuffer> b = lookup_gpu_address(t_ind4, &base);
        if (b) {
            NSMutableDictionary *a = [@{@"buffer": buf_id(b), @"offset": @(t_ind4 - base)} mutableCopy];
            if (t_ind4_threads) a[@"len"] = @24;
            d[@"indirect_args"] = a;
            if (g_snapshot && !t_nosnap) mtl4_copy(t_enc, e, t_ind4, t_ind4_threads ? 6 : 3, @(seq), nil);
        }
    }
    if (t_icb_pend) d[@"icb_range_pending"] = @{@"call": @(t_icb_call), @"cmd": @(t_icb_cmd)};
    if (g_encoder_status && t_enc && [t_enc respondsToSelector:@selector(insertDebugSignpost:)]) {
        @try {
            [(id<MTLCommandEncoder>)t_enc insertDebugSignpost:[NSString stringWithFormat:@"airlean:seq:%ld", seq]];
        } @catch (NSException *ex) {}
    }
    if (t_copies) {
        RecEnc *te = enc_state(t_enc);
        if (te && te->mtl4) encode_mtl4_gpu_snapshots(t_enc, te, @(seq), nil);
        else encode_gpu_snapshots(t_enc, te, @(seq), nil);   // e: an ICB command's state
    }
    write_line(&g_out, d);
    if (reserved > 0) atomic_fetch_sub_explicit(&g_budget_reserved, reserved, memory_order_relaxed);
    if (g_events_on) {
        NSMutableArray *refs = [NSMutableArray array];
        for (NSArray *a in bound) [refs addObject:bref(a[1])];
        if (freedUids) {
            for (NSArray *fu in freedUids) {
                uint64_t fuid = [fu[1] unsignedLongLongValue];
                [refs addObject:@[[NSString stringWithFormat:@"freed_%llu", (unsigned long long)fuid], @(fuid)]];
            }
        }
        if (e->texObjs && e->texObjs.count) {
            NSMutableSet *seenTex = [NSMutableSet set];
            NSArray *toKeys = [[[e->texObjs keyEnumerator] allObjects] sortedArrayUsingSelector:@selector(compare:)];
            for (NSNumber *k in toKeys) {
                id rt = [e->texObjs objectForKey:k];
                if (!rt) continue;
                NSNumber *uk = @(obj_uid(rt));
                if ([seenTex containsObject:uk]) continue;
                [seenTex addObject:uk];
                [refs addObject:tex_ref(rt)];
            }
        }
        NSMutableDictionary *pso = [NSMutableDictionary dictionary];
        @try {
            id<MTLComputePipelineState> p = e->pso;
            if (p) {
                pso[@"max_threads"] = @(p.maxTotalThreadsPerThreadgroup);
                pso[@"exec_width"] = @(p.threadExecutionWidth);
                pso[@"static_tg"] = @(p.staticThreadgroupMemoryLength);
            }
        } @catch (NSException *ex) {}
        NSMutableDictionary *ev = [@{@"ev": @"dispatch", @"seq": @(seq), @"enc": @(e->eid),
                                     @"cb": @(cb ? cb->cbid : 0), @"bufs": refs, @"pso": pso} mutableCopy];
        if (t_icb_call) ev[@"icb_call"] = @(t_icb_call);
        if (t_icb_pend) ev[@"icb_pending"] = @[@(t_icb_cmd), @(t_icb_cmd + 1)];
        emit(ev);
    }
    if (cb) {
        record_dispatch_state_post_touch(cb, e, bound, seq);
        if (freedUids) {
            NSMutableArray *freshFreed = [NSMutableArray array];
            LOCK;
            BOOL c_committed = cb->committed;
            if (!cb->released) {
                for (NSArray *fu in freedUids) {
                    if (![cb->touchedUids containsObject:fu[1]]) {
                        [cb->touchedUids addObject:fu[1]];
                        [freshFreed addObject:fu[1]];
                    }
                }
            }
            UNLOCK;
            if (g_events_on && freshFreed.count) {
                NSInteger st;
                if (cb->isMtl4) {
                    st = atomic_load(&cb->finished) ? (NSInteger)MTLCommandBufferStatusCompleted
                        : (c_committed ? (NSInteger)MTLCommandBufferStatusCommitted
                                       : (NSInteger)MTLCommandBufferStatusNotEnqueued);
                } else {
                    id cbo = cb->obj;
                    t_depth++;
                    st = (cbo && [cbo respondsToSelector:@selector(status)])
                        ? (NSInteger)[(id<MTLCommandBuffer>)cbo status] : -1;
                    t_depth--;
                }
                for (NSNumber *fuid in freshFreed) {
                    emit(@{@"ev": @"release", @"uid": fuid, @"how": @"free",
                           @"pending": @[@[@(cb->cbid), @(st), @(c_committed)]]});
                }
            }
        }
    }
}

// --------------------------------------------------------------------------- device hooks

static void touch_heap_buffers(RecCB *cb, NSArray *heaps) {
    if (!cb || !heaps.count) return;
    NSMutableArray *hits = [NSMutableArray array];
    LOCK;
    for (size_t i = 0; i < g_bufreg_n; i++) {
        RecBufRef *r = (__bridge RecBufRef *)g_bufreg[i].ref;
        if (!r || r->dead) continue;
        id<MTLBuffer> b = r->buf;
        if (b) [hits addObject:b];
    }
    UNLOCK;
    for (id<MTLBuffer> b in hits) {
        id<MTLHeap> h = nil;
        @try { h = b.heap; } @catch (NSException *ex) {}
        if (h && [heaps containsObject:h]) touch(cb, b);
    }
}

static id texture_buffer(id<MTLTexture> t);
static id<MTLTexture> texture_buffer_owner(id<MTLTexture> t);
static void touch_indirect_writes(RecCB *cb, RecEnc *e) {
    if (!cb || !e) return;
    NSMutableArray *heaps = [NSMutableArray array];
    if (e->used.count) {
        for (id r in e->used.allObjects) {
            if ([r conformsToProtocol:@protocol(MTLBuffer)]) touch(cb, r);
            else if ([r conformsToProtocol:@protocol(MTLTexture)]) {
                id tb = texture_buffer((id<MTLTexture>)r);
                if (tb) touch(cb, tb);
            }
        }
    }
    if (e->usedHeaps.count) [heaps addObjectsFromArray:e->usedHeaps.allObjects];
    NSMutableArray *rsetObjs = [NSMutableArray array];
    LOCK;
    id qobj = cb->queueObj;
    NSHashTable *qsets = qobj ? objc_getAssociatedObject(qobj, kQRsets) : nil;
    BOOL unknownQ = (cb->isMtl4 || qobj == nil);
    for (RecRSet *rs in g_rsets) {
        if (rs->requested ||
            (cb->rsets && [cb->rsets containsObject:rs]) ||
            (qsets && [qsets containsObject:rs]) ||
            (unknownQ && rs->queues.anyObject != nil)) {
            [rsetObjs addObject:rs];
        }
    }
    UNLOCK;
    for (RecRSet *rs in rsetObjs) {
        NSArray *allocs = nil;
        LOCK;
        if (rs->committed.count) allocs = [rs->committed.allObjects copy];
        UNLOCK;
        for (id a in allocs) {
            if ([a conformsToProtocol:@protocol(MTLBuffer)]) touch(cb, a);
            else if ([a conformsToProtocol:@protocol(MTLHeap)]) [heaps addObject:a];
            else if ([a conformsToProtocol:@protocol(MTLTexture)]) {
                id tb = texture_buffer((id<MTLTexture>)a);
                if (tb) touch(cb, tb);
            }
        }
    }
    if (heaps.count) touch_heap_buffers(cb, heaps);
}

static void record_dispatch_state_post_touch(RecCB *cb, RecEnc *e, NSArray *bound, long seq) {
    if (!cb) return;
    for (NSArray *a in bound) {
        touch(cb, a[1]);
        if (g_after_on && [a[0] integerValue] >= 0) {
            LOCK; [cb->afters addObject:@[@(seq), a[0], wbox(a[1]), a[2], [NSNull null]]]; UNLOCK;
        }
    }
    touch_indirect_writes(cb, e);
}
typedef void *(*IMP_o)(id, SEL);
typedef void *(*IMP_oo)(id, SEL, id);
typedef void *(*IMP_oe)(id, SEL, id, void *);
typedef void *(*IMP_ooe)(id, SEL, id, id, void *);

static void hook_device_mtl4(Class c);
static void hook_device_dylib(Class c);
static void hook_device_class(Class c) {
    CLAIM_GUARD(@"device", c);
    hook_device_dylib(c);

    HOOK(c, "newLibraryWithSource:options:error:", ^void *(id self, NSString *src, MTLCompileOptions *o, void *err) {
        ENTER(_n); CALLER;
        NSString *srcCopy = outer ? ([src copy] ?: @"") : nil;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_ooe)_o)(self, _s, src, o, ep);
        if (outer) {
            if (r) lib_created((__bridge id)r, @{@"library_kind": @"source", @"source": srcCopy,
                                                 @"compile_options": compile_options_dict(o)}, _img);
            else record_build_failure(@"library", @"newLibraryWithSource:options:error:", nil, nil, _img,
                                      err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithSource:options:completionHandler:", ^void(id self, NSString *src, MTLCompileOptions *o, MTLNewLibraryCompletionHandler h) {
        ENTER(_n); CALLER;
        NSDictionary *p = outer ? @{@"library_kind": @"source", @"source": [src copy] ?: @"", @"compile_options": compile_options_dict(o)} : nil;
        MTLNewLibraryCompletionHandler w = ^(id<MTLLibrary> lib, NSError *e) {
            t_depth++;
            if (lib) lib_created(lib, p, _img);
            else record_build_failure(@"library", @"newLibraryWithSource:options:completionHandler:", nil, nil, _img, e);
            t_depth--;
            AS_PROGRAM(h(lib, e));
        };
        ((void (*)(id, SEL, id, id, id))_o)(self, _s, src, o, outer ? w : h);
        LEAVE;
    });
    HOOK(c, "newLibraryWithURL:error:", ^void *(id self, NSURL *url, void *err) {
        ENTER(_n); CALLER;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_oe)_o)(self, _s, url, ep);
        if (outer) {
            NSString *lp = url.path ?: url.absoluteString;
            if (r) lib_created((__bridge id)r, @{@"library_kind": @"metallib", @"library_path": lp}, _img);
            else record_build_failure(@"library", @"newLibraryWithURL:error:", nil, lp, _img,
                                      err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithFile:error:", ^void *(id self, NSString *path, void *err) {
        ENTER(_n); CALLER;
        NSString *pathCopy = outer ? ([path copy] ?: @"") : nil;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_oe)_o)(self, _s, path, ep);
        if (outer) {
            if (r) lib_created((__bridge id)r, @{@"library_kind": @"metallib", @"library_path": pathCopy}, _img);
            else record_build_failure(@"library", @"newLibraryWithFile:error:", nil, pathCopy, _img,
                                      err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithData:error:", ^void *(id self, id data, void *err) {
        ENTER(_n); CALLER;
        NSString *loader = outer ? loader_image(__builtin_return_address(0)) : nil;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_oe)_o)(self, _s, data, ep);
        if (outer) {
            if (r) {
                NSString *p = nil;
                if ([data isKindOfClass:[NSData class]]) p = save_lib_data((NSData *)data);
                NSMutableDictionary *prov = [@{@"library_kind": @"metallib", @"library_path": p ?: [NSNull null],
                                               @"library_origin": @"newLibraryWithData"} mutableCopy];
                if (loader) prov[@"loader_image"] = loader;
                lib_created((__bridge id)r, prov, _img);
            } else {
                record_build_failure(@"library", @"newLibraryWithData:error:", nil, nil, loader ?: _img,
                                     err ? err_from_out(err) : local_err);
            }
        }
        LEAVE; return r;
    });
    HOOK(c, "newDefaultLibrary", ^void *(id self) {
        ENTER(_n); CALLER;
        void *r = ((IMP_o)_o)(self, _s);
        if (outer && r) {
            NSString *p = [[NSBundle mainBundle] pathForResource:@"default" ofType:@"metallib"];
            lib_created((__bridge id)r, @{@"library_kind": @"metallib", @"library_path": p ?: [NSNull null]}, _img);
        }
        LEAVE; return r;
    });
    HOOK(c, "newDefaultLibraryWithBundle:error:", ^void *(id self, NSBundle *bundle, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, bundle, err);
        if (outer && r) {
            NSString *p = [bundle pathForResource:@"default" ofType:@"metallib"];
            lib_created((__bridge id)r, @{@"library_kind": @"metallib", @"library_path": p ?: [NSNull null]}, _img);
        }
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithStitchedDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) lib_created((__bridge id)r, stitched_prov(desc), _img);
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithDAG:functions:error:", ^void *(id self, id dag, NSArray *fns, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_ooe)_o)(self, _s, dag, fns, err);
        if (outer && r) lib_created((__bridge id)r, dag_prov(dag, fns), _img);
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithStitchedDescriptor:completionHandler:", ^void(id self, id desc, MTLNewLibraryCompletionHandler h) {
        ENTER(_n); CALLER;
        NSDictionary *p = outer ? stitched_prov(desc) : nil;
        MTLNewLibraryCompletionHandler w = ^(id<MTLLibrary> lib, NSError *e) {
            t_depth++;
            if (lib) lib_created(lib, p, _img);
            t_depth--;
            AS_PROGRAM(h(lib, e));
        };
        ((void (*)(id, SEL, id, id))_o)(self, _s, desc, outer ? w : h);
        LEAVE;
    });

    // ---- compute pipelines
    HOOK(c, "newComputePipelineStateWithFunction:error:", ^void *(id self, id fn, void *err) {
        ENTER(_n); CALLER;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_oe)_o)(self, _s, fn, ep);
        if (outer) {
            if (r) pso_created((__bridge id)r, fn, _img);
            else pso_failed(@"newComputePipelineStateWithFunction:error:", fn, _img,
                            err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithFunction:options:reflection:error:", ^void *(id self, id fn, NSUInteger opt, void *refl, void *err) {
        ENTER(_n); CALLER;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((void *(*)(id, SEL, id, NSUInteger, void *, void *))_o)(self, _s, fn, opt, refl, ep);
        if (outer) {
            if (r) {
                id p = (__bridge id)r;
                pso_created(p, fn, _img);
                if (refl) {
                    id rf = *(__unsafe_unretained id *)refl;
                    if ([rf isKindOfClass:[MTLComputePipelineReflection class]])
                        pso_capture_res_slots(p, fn, nil, (MTLComputePipelineReflection *)rf);
                }
            }
            else pso_failed(@"newComputePipelineStateWithFunction:options:reflection:error:", fn, _img,
                            err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:options:reflection:error:", ^void *(id self, MTLComputePipelineDescriptor *desc, NSUInteger opt, void *refl, void *err) {
        ENTER(_n); CALLER;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((void *(*)(id, SEL, id, NSUInteger, void *, void *))_o)(self, _s, desc, opt, refl, ep);
        if (outer) {
            if (r) {
                id p = (__bridge id)r;
                pso_desc_created(p, desc, _img);
                if (refl) {
                    id rf = *(__unsafe_unretained id *)refl;
                    if ([rf isKindOfClass:[MTLComputePipelineReflection class]])
                        pso_capture_res_slots(p, desc.computeFunction, desc, (MTLComputePipelineReflection *)rf);
                }
            }
            else pso_failed(@"newComputePipelineStateWithDescriptor:options:reflection:error:", desc.computeFunction, _img,
                            err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithFunction:completionHandler:", ^void(id self, id fn, MTLNewComputePipelineStateCompletionHandler h) {
        ENTER(_n); CALLER;
        MTLNewComputePipelineStateCompletionHandler w = ^(id<MTLComputePipelineState> p, NSError *e) {
            t_depth++;
            if (p) pso_created(p, fn, _img);
            else pso_failed(@"newComputePipelineStateWithFunction:completionHandler:", fn, _img, e);
            t_depth--;
            AS_PROGRAM(h(p, e));
        };
        ((void (*)(id, SEL, id, id))_o)(self, _s, fn, outer ? w : h);
        LEAVE;
    });
    HOOK(c, "newComputePipelineStateWithFunction:options:completionHandler:", ^void(id self, id fn, NSUInteger opt, MTLNewComputePipelineStateWithReflectionCompletionHandler h) {
        ENTER(_n); CALLER;
        MTLNewComputePipelineStateWithReflectionCompletionHandler w = ^(id<MTLComputePipelineState> p, MTLComputePipelineReflection *rf, NSError *e) {
            t_depth++;
            if (p) {
                pso_created(p, fn, _img);
                if (rf) pso_capture_res_slots(p, fn, nil, rf);
            }
            else pso_failed(@"newComputePipelineStateWithFunction:options:completionHandler:", fn, _img, e);
            t_depth--;
            AS_PROGRAM(h(p, rf, e));
        };
        ((void (*)(id, SEL, id, NSUInteger, id))_o)(self, _s, fn, opt, outer ? w : h);
        LEAVE;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:options:completionHandler:", ^void(id self, MTLComputePipelineDescriptor *desc, NSUInteger opt, MTLNewComputePipelineStateWithReflectionCompletionHandler h) {
        ENTER(_n); CALLER;
        MTLComputePipelineDescriptor *dc = outer ? [desc copy] : nil;  // the program may change desc before h runs
        MTLNewComputePipelineStateWithReflectionCompletionHandler w = ^(id<MTLComputePipelineState> p, MTLComputePipelineReflection *rf, NSError *e) {
            t_depth++;
            if (p) {
                pso_desc_created(p, dc, _img);
                if (rf) pso_capture_res_slots(p, dc.computeFunction, dc, rf);
            }
            else pso_failed(@"newComputePipelineStateWithDescriptor:options:completionHandler:", dc.computeFunction, _img, e);
            t_depth--;
            AS_PROGRAM(h(p, rf, e));
        };
        ((void (*)(id, SEL, id, NSUInteger, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE;
    });

    // ---- render & mesh pipelines
    HOOK(c, "newRenderPipelineStateWithDescriptor:error:", ^void *(id self, MTLRenderPipelineDescriptor *desc, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) render_pso_created((__bridge id)r, desc, _img);
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:options:reflection:error:", ^void *(id self, MTLRenderPipelineDescriptor *desc, NSUInteger opt, void *refl, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, NSUInteger, void *, void *))_o)(self, _s, desc, opt, refl, err);
        if (outer && r) render_pso_created((__bridge id)r, desc, _img);
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:completionHandler:", ^void(id self, MTLRenderPipelineDescriptor *desc, MTLNewRenderPipelineStateCompletionHandler h) {
        ENTER(_n); CALLER;
        MTLRenderPipelineDescriptor *dc = outer ? [desc copy] : nil;
        MTLNewRenderPipelineStateCompletionHandler w = ^(id<MTLRenderPipelineState> p, NSError *e) {
            t_depth++;
            if (p) render_pso_created(p, dc, _img);
            t_depth--;
            AS_PROGRAM(h(p, e));
        };
        ((void (*)(id, SEL, id, id))_o)(self, _s, desc, outer ? w : h);
        LEAVE;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:options:completionHandler:", ^void(id self, MTLRenderPipelineDescriptor *desc, NSUInteger opt, MTLNewRenderPipelineStateWithReflectionCompletionHandler h) {
        ENTER(_n); CALLER;
        MTLRenderPipelineDescriptor *dc = outer ? [desc copy] : nil;
        MTLNewRenderPipelineStateWithReflectionCompletionHandler w = ^(id<MTLRenderPipelineState> p, MTLRenderPipelineReflection *rf, NSError *e) {
            t_depth++;
            if (p) render_pso_created(p, dc, _img);
            t_depth--;
            AS_PROGRAM(h(p, rf, e));
        };
        ((void (*)(id, SEL, id, NSUInteger, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE;
    });
    HOOK(c, "newRenderPipelineStateWithMeshDescriptor:options:reflection:error:", ^void *(id self, id desc, NSUInteger opt, void *refl, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, NSUInteger, void *, void *))_o)(self, _s, desc, opt, refl, err);
        if (outer && r) mesh_pso_created((__bridge id)r, desc, _img);
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithMeshDescriptor:options:completionHandler:", ^void(id self, id desc, NSUInteger opt, MTLNewRenderPipelineStateWithReflectionCompletionHandler h) {
        ENTER(_n); CALLER;
        id dc = outer ? [desc copy] : nil;
        MTLNewRenderPipelineStateWithReflectionCompletionHandler w = ^(id<MTLRenderPipelineState> p, MTLRenderPipelineReflection *rf, NSError *e) {
            t_depth++;
            if (p) mesh_pso_created(p, dc, _img);
            t_depth--;
            AS_PROGRAM(h(p, rf, e));
        };
        ((void (*)(id, SEL, id, NSUInteger, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE;
    });

    // ---- buffers (registry for GPU-pointer resolution) and heaps
    HOOK(c, "newBufferWithLength:options:", ^void *(id self, NSUInteger len, NSUInteger opt) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, len, opt);
        if (outer && r) register_buffer((__bridge id)r);
        LEAVE; return r;
    });
    HOOK(c, "newBufferWithBytes:length:options:", ^void *(id self, const void *p, NSUInteger len, NSUInteger opt) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, opt);
        if (outer && r) register_buffer((__bridge id)r);
        LEAVE; return r;
    });
    HOOK(c, "newBufferWithBytesNoCopy:length:options:deallocator:", ^void *(id self, void *p, NSUInteger len, NSUInteger opt, id dealloc) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, void *, NSUInteger, NSUInteger, id))_o)(self, _s, p, len, opt, dealloc);
        if (outer && r) register_buffer_ex((__bridge id)r, YES);
        LEAVE; return r;
    });
    HOOK(c, "newIndirectCommandBufferWithDescriptor:maxCommandCount:options:", ^void *(id self, id desc, NSUInteger n, NSUInteger opt) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, desc, n, opt);
        if (outer && r) icb_created((__bridge id)r, desc, n, opt);
        LEAVE; return r;
    });
    HOOK(c, "newArgumentEncoderWithArguments:", ^void *(id self, id args) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, args);
        if (r) hook_argenc_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newArgumentEncoderWithBufferBinding:", ^void *(id self, id binding) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, binding);
        if (r) hook_argenc_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newHeapWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (r) hook_heap_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newTextureWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newTextureWithDescriptor:iosurface:plane:", ^void *(id self, id desc, void *surf, NSUInteger plane) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, void *, NSUInteger))_o)(self, _s, desc, surf, plane);
        if (outer && r) {
            id tex = (__bridge id)r;
            register_rid_kind(tex, RID_TEX);
            if (surf) {
                iosurf_resolve_plane_fns();
                IOSurfaceRef sref = (IOSurfaceRef)surf;
                size_t pw = g_iosurf_plane_w ? g_iosurf_plane_w(sref, plane) : 0;
                size_t ph = g_iosurf_plane_h ? g_iosurf_plane_h(sref, plane) : 0;
                size_t pbpr = g_iosurf_plane_bpr ? g_iosurf_plane_bpr(sref, plane) : 0;
                NSDictionary *ioMeta = @{
                    @"iosurface_plane": @(plane),
                    @"plane_width": @(pw),
                    @"plane_height": @(ph),
                    @"plane_bytes_per_row": @(pbpr),
                };
                LOCK;
                objc_setAssociatedObject(tex, kTexIOSurfaceMeta, ioMeta, OBJC_ASSOCIATION_RETAIN);
                UNLOCK;
            }
        }
        LEAVE; return r;
    });
    HOOK(c, "newSharedTextureWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newSharedTextureWithHandle:", ^void *(id self, id h) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, h);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newSamplerStateWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_SMP);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithSize:", ^void *(id self, NSUInteger sz) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, sz);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "newResidencySetWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (r) {
            id rs = (__bridge id)r;
            hook_residency_set_class(object_getClass(rs));
            if (outer) (void)rset_state(rs);
        }
        LEAVE; return r;
    });

    // ---- queues
    HOOK(c, "newCommandQueue", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (r) hook_queue_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newCommandQueueWithMaxCommandBufferCount:", ^void *(id self, NSUInteger n) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, n);
        if (r) hook_queue_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newCommandQueueWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (r) hook_queue_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });

    // ---- IO command queues: their loads write memory outside the command buffers above
    HOOK(c, "newIOCommandQueueWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (r) {
            id q = (__bridge id)r;
            BOOL serial = NO;
            @try { serial = ([(MTLIOCommandQueueDescriptor *)desc type] == MTLIOCommandQueueTypeSerial); }
            @catch (NSException *ex) {}
            objc_setAssociatedObject(q, kIOQueueSerial, @(serial), OBJC_ASSOCIATION_RETAIN);
            hook_ioqueue_class(object_getClass(q));
        }
        LEAVE; return r;
    });

    hook_device_mtl4(c);
}

// --------------------------------------------------------------------------- library hooks
static NSDictionary *fcv_snapshot(id cv) {
    if (!cv) return nil;
    LOCK;
    NSDictionary *d = objc_getAssociatedObject(cv, kConst);
    NSDictionary *snap = d ? [d copy] : nil;
    UNLOCK;
    return snap;
}
static void hook_library_class(Class c) {
    CLAIM_GUARD(@"library", c);
    HOOK(c, "newFunctionWithName:", ^void *(id self, NSString *name) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, name);
        if (outer) {
            if (r) fn_created((__bridge id)r, self, name, nil);
            else fn_failed(@"newFunctionWithName:", self, name, nil);
        }
        LEAVE; return r;
    });
    HOOK(c, "newFunctionWithName:constantValues:error:", ^void *(id self, NSString *name, id cv, void *err) {
        ENTER(_n);
        NSDictionary *consts = outer ? fcv_snapshot(cv) : nil;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_ooe)_o)(self, _s, name, cv, ep);
        if (outer) {
            if (r) fn_created((__bridge id)r, self, name, consts);
            else fn_failed(@"newFunctionWithName:constantValues:error:", self, name,
                           err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newFunctionWithName:constantValues:completionHandler:", ^void(id self, NSString *name, id cv, void (^h)(id<MTLFunction>, NSError *)) {
        ENTER(_n);
        NSDictionary *consts = outer ? fcv_snapshot(cv) : nil;
        id lib = self;
        void (^w)(id<MTLFunction>, NSError *) = ^(id<MTLFunction> f, NSError *e) {
            if (f) fn_created(f, lib, name, consts);
            else fn_failed(@"newFunctionWithName:constantValues:completionHandler:", lib, name, e);
            AS_PROGRAM(h(f, e));
        };
        ((void (*)(id, SEL, id, id, id))_o)(self, _s, name, cv, outer ? w : h);
        LEAVE;
    });
    static const char *const descErrSels[] = {"newFunctionWithDescriptor:error:", "newIntersectionFunctionWithDescriptor:error:"};
    for (size_t i = 0; i < 2; i++) {
        HOOK(c, descErrSels[i], ^void *(id self, MTLFunctionDescriptor *desc, void *err) {
            ENTER(_n);
            NSDictionary *consts = outer ? fcv_snapshot(desc.constantValues) : nil;
            NSError * __autoreleasing local_err = nil;
            void *ep = (outer && !err) ? (void *)&local_err : err;
            void *r = ((IMP_oe)_o)(self, _s, desc, ep);
            if (outer) {
                if (r) fn_created((__bridge id)r, self, desc.name, consts);
                else fn_failed(@(_n), self, desc.name, err ? err_from_out(err) : local_err);
            }
            LEAVE; return r;
        });
    }
    static const char *const descCompSels[] = {"newFunctionWithDescriptor:completionHandler:", "newIntersectionFunctionWithDescriptor:completionHandler:"};
    for (size_t i = 0; i < 2; i++) {
        HOOK(c, descCompSels[i], ^void(id self, MTLFunctionDescriptor *desc, void (^h)(id<MTLFunction>, NSError *)) {
            ENTER(_n);
            NSDictionary *consts = outer ? fcv_snapshot(desc.constantValues) : nil;
            NSString *name = desc.name, *api = @(_n);
            id lib = self;
            void (^w)(id<MTLFunction>, NSError *) = ^(id<MTLFunction> f, NSError *e) {
                t_depth++;
                if (f) fn_created(f, lib, name, consts); else fn_failed(api, lib, name, e);
                t_depth--;
                AS_PROGRAM(h(f, e));
            };
            ((void (*)(id, SEL, id, id))_o)(self, _s, desc, outer ? w : h);
            LEAVE;
        });
    }
}

// --------------------------------------------------------------------------- function constants
static void fcv_put(id cv, NSString *key, NSDictionary *entry) {
    LOCK;
    NSMutableDictionary *d = objc_getAssociatedObject(cv, kConst);
    if (!d) { d = [NSMutableDictionary dictionary]; objc_setAssociatedObject(cv, kConst, d, OBJC_ASSOCIATION_RETAIN); }
    d[key] = entry;
    UNLOCK;
}
static void hook_fcv_class(Class c) {
    CLAIM_GUARD(@"fcv", c);
    // MTLFunctionDescriptor.constantValues is a copy property: carry the recorded values over.
    HOOK(c, "copyWithZone:", ^void *(id self, void *zone) {
        void *r = ((void *(*)(id, SEL, void *))_o)(self, _s, zone);
        LOCK;
        NSDictionary *d = objc_getAssociatedObject(self, kConst);
        if (r && d) objc_setAssociatedObject((__bridge id)r, kConst, [d mutableCopy], OBJC_ASSOCIATION_RETAIN);
        UNLOCK;
        return r;
    });
    HOOK(c, "reset", ^void(id self) {
        ENTER(_n);
        if (outer) {
            LOCK;
            NSMutableDictionary *d = objc_getAssociatedObject(self, kConst);
            [d removeAllObjects];
            UNLOCK;
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "setConstantValue:type:atIndex:", ^void(id self, const void *v, NSUInteger dt, NSUInteger idx) {
        ENTER(_n);
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, v, dt, idx);
        if (outer && v && idx < 65536) fcv_put(self, [NSString stringWithFormat:@"%lu", (unsigned long)idx], const_entry(v, dt, nil));
        LEAVE;
    });
    HOOK(c, "setConstantValue:type:withName:", ^void(id self, const void *v, NSUInteger dt, NSString *name) {
        ENTER(_n);
        ((void (*)(id, SEL, const void *, NSUInteger, id))_o)(self, _s, v, dt, name);
        if (outer && v && name) fcv_put(self, [@"name:" stringByAppendingString:name], const_entry(v, dt, name));
        LEAVE;
    });
    HOOK(c, "setConstantValues:type:withRange:", ^void(id self, const void *v, NSUInteger dt, NSRange rg) {
        ENTER(_n);
        ((void (*)(id, SEL, const void *, NSUInteger, NSRange))_o)(self, _s, v, dt, rg);
        if (outer && v && rg.location < 65536 && rg.length <= 65536 - rg.location) {
            size_t sz = dt_size(dtinfo(dt));
            for (NSUInteger i = 0; i < rg.length && sz; i++)
                fcv_put(self, [NSString stringWithFormat:@"%lu", (unsigned long)(rg.location + i)],
                        const_entry((const uint8_t *)v + i * sz, dt, nil));
        }
        LEAVE;
    });
}

// --------------------------------------------------------------------------- heaps
static void hook_buffer_class(Class c) {
    CLAIM_GUARD(@"buffer", c);
    HOOK(c, "setPurgeableState:", ^NSUInteger(id self, NSUInteger st) {
        ENTER(_n);
        if (outer && (st == MTLPurgeableStateVolatile || st == MTLPurgeableStateEmpty)) {
            RecBufTag *t = objc_getAssociatedObject(self, kTag);
            if (t) buffer_released(t->uid, t->ptr, st == MTLPurgeableStateEmpty ? @"empty" : @"volatile");
        }
        NSUInteger r = ((NSUInteger (*)(id, SEL, NSUInteger))_o)(self, _s, st);
        if (outer && g_events_on) {
            RecBufTag *t = objc_getAssociatedObject(self, kTag);
            if (!t) {
                register_buffer(self);
                t = objc_getAssociatedObject(self, kTag);
            }
            if (t) emit(@{@"ev": @"purgeable", @"uid": @(t->uid), @"state": @(st), @"purgeable_prev": @(r)});
        }
        LEAVE;
        return r;
    });
    HOOK(c, "makeAliasable", ^void(id self) {
        ENTER(_n);
        if (outer && g_events_on) {
            register_buffer(self);
            RecBufTag *t = objc_getAssociatedObject(self, kTag);
            if (t) {
                id<MTLHeap> h = nil;
                @try { h = [(id<MTLBuffer>)self heap]; } @catch (NSException *ex) {}
                emit(@{@"ev": @"aliasable", @"uid": @(t->uid), @"heap_uid": @(h ? obj_uid(h) : 0)});
                buffer_released(t->uid, t->ptr, @"aliasable");
            }
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "newTextureWithDescriptor:offset:bytesPerRow:",
         ^void *(id self, id desc, NSUInteger off, NSUInteger bpr) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, desc, off, bpr);
        if (outer && r) {
            register_buffer(self);
            register_rid_kind((__bridge id)r, RID_TEX);
        }
        LEAVE; return r;
    });
    HOOK(c, "newTensorWithDescriptor:offset:error:", ^void *(id self, id desc, NSUInteger off, void *err) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger, void *))_o)(self, _s, desc, off, err);
        if (outer && r) {
            register_buffer(self);
            register_rid_kind((__bridge id)r, RID_OTHER);
        }
        LEAVE; return r;
    });
}

static void hook_texture_class(Class c) {
    CLAIM_GUARD(@"texture", c);
    HOOK(c, "newTextureViewWithPixelFormat:", ^void *(id self, MTLPixelFormat pf) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, MTLPixelFormat))_o)(self, _s, pf);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newTextureViewWithPixelFormat:textureType:levels:slices:",
         ^void *(id self, MTLPixelFormat pf, MTLTextureType tt, NSRange lv, NSRange sl) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, MTLPixelFormat, MTLTextureType, NSRange, NSRange))_o)(
            self, _s, pf, tt, lv, sl);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newTextureViewWithPixelFormat:textureType:levels:slices:swizzle:",
         ^void *(id self, MTLPixelFormat pf, MTLTextureType tt, NSRange lv, NSRange sl, MTLTextureSwizzleChannels sw) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, MTLPixelFormat, MTLTextureType, NSRange, NSRange, MTLTextureSwizzleChannels))_o)(
            self, _s, pf, tt, lv, sl, sw);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newTextureViewWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
}

static void heap_track_buffer(id heap, id buf) {
    if (!heap || !buf) return;
    LOCK;
    NSHashTable *hb = objc_getAssociatedObject(heap, kHeapBufs);
    if (!hb) {
        hb = [NSHashTable weakObjectsHashTable];
        objc_setAssociatedObject(heap, kHeapBufs, hb, OBJC_ASSOCIATION_RETAIN);
    }
    [hb addObject:buf];
    UNLOCK;
}

static void hook_heap_class(Class c) {
    CLAIM_GUARD(@"heap", c);
    HOOK(c, "newBufferWithLength:options:", ^void *(id self, NSUInteger len, NSUInteger opt) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, len, opt);
        if (outer && r) {
            id b = (__bridge id)r;
            heap_track_buffer(self, b);
            register_buffer(b);
        }
        LEAVE; return r;
    });
    HOOK(c, "newBufferWithLength:options:offset:", ^void *(id self, NSUInteger len, NSUInteger opt, NSUInteger off) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, len, opt, off);
        if (outer && r) {
            id b = (__bridge id)r;
            heap_track_buffer(self, b);
            register_buffer(b);
        }
        LEAVE; return r;
    });
    HOOK(c, "newTextureWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newTextureWithDescriptor:offset:", ^void *(id self, id desc, NSUInteger off) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger))_o)(self, _s, desc, off);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithSize:", ^void *(id self, NSUInteger sz) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, sz);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithSize:offset:", ^void *(id self, NSUInteger sz, NSUInteger off) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, sz, off);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithDescriptor:offset:", ^void *(id self, id desc, NSUInteger off) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger))_o)(self, _s, desc, off);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "setPurgeableState:", ^NSUInteger(id self, NSUInteger st) {
        ENTER(_n);
        if (outer && (st == MTLPurgeableStateVolatile || st == MTLPurgeableStateEmpty)) {
            NSString *how = (st == MTLPurgeableStateEmpty) ? @"empty" : @"volatile";
            NSMutableArray *bufs = [NSMutableArray array];
            NSMutableArray *allBufs = [NSMutableArray array];
            LOCK;
            NSHashTable *hb = objc_getAssociatedObject(self, kHeapBufs);
            if (hb) [bufs addObjectsFromArray:hb.allObjects];
            for (size_t i = 0; i < g_bufreg_n; i++) {
                RecBufRef *ref = (__bridge RecBufRef *)g_bufreg[i].ref;
                if (!ref || ref->dead) continue;
                id<MTLBuffer> b = ref->buf;
                if (b) [allBufs addObject:b];
            }
            UNLOCK;
            for (id<MTLBuffer> b in allBufs) {
                id<MTLHeap> h = nil;
                @try { h = b.heap; } @catch (NSException *ex) {}
                if (h == self && [bufs indexOfObjectIdenticalTo:b] == NSNotFound)
                    [bufs addObject:b];
            }
            for (id<MTLBuffer> b in bufs) {
                RecBufTag *t = objc_getAssociatedObject(b, kTag);
                if (t) buffer_released(t->uid, t->ptr, how);
            }
        }
        NSUInteger r = ((NSUInteger (*)(id, SEL, NSUInteger))_o)(self, _s, st);
        if (outer && g_events_on) {
            emit(@{@"ev": @"purgeable", @"heap_uid": @(obj_uid(self)), @"state": @(st), @"purgeable_prev": @(r)});
        }
        LEAVE;
        return r;
    });
}

// MTLResidencySet: track exact add/remove/removeAll/commit and requestResidency/endResidency
static void hook_residency_set_class(Class c) {
    CLAIM_GUARD(@"residency-set", c);
    HOOK(c, "addAllocation:", ^void(id self, id a) {
        ENTER(_n);
        if (outer && a) {
            if ([a conformsToProtocol:@protocol(MTLBuffer)]) register_buffer(a);
            else register_resource_obj(a);
            RecRSet *s = rset_state(self);
            LOCK;
            [s->pendingAdd addObject:a];
            [s->pendingRemove removeObject:a];
            UNLOCK;
        }
        ((void (*)(id, SEL, id))_o)(self, _s, a);
        LEAVE;
    });
    HOOK(c, "addAllocations:count:", ^void(id self, const __unsafe_unretained id *as, NSUInteger n) {
        ENTER(_n);
        if (outer && as && n) {
            for (NSUInteger i = 0; i < n; i++) {
                if (!as[i]) continue;
                if ([as[i] conformsToProtocol:@protocol(MTLBuffer)]) register_buffer(as[i]);
                else register_resource_obj(as[i]);
            }
            RecRSet *s = rset_state(self);
            LOCK;
            for (NSUInteger i = 0; i < n; i++)
                if (as[i]) { [s->pendingAdd addObject:as[i]]; [s->pendingRemove removeObject:as[i]]; }
            UNLOCK;
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, as, n);
        LEAVE;
    });
    HOOK(c, "removeAllocation:", ^void(id self, id a) {
        ENTER(_n);
        if (outer && a) {
            RecRSet *s = rset_state(self);
            LOCK;
            [s->pendingRemove addObject:a];
            [s->pendingAdd removeObject:a];
            UNLOCK;
        }
        ((void (*)(id, SEL, id))_o)(self, _s, a);
        LEAVE;
    });
    HOOK(c, "removeAllocations:count:", ^void(id self, const __unsafe_unretained id *as, NSUInteger n) {
        ENTER(_n);
        if (outer && as && n) {
            RecRSet *s = rset_state(self);
            LOCK;
            for (NSUInteger i = 0; i < n; i++)
                if (as[i]) { [s->pendingRemove addObject:as[i]]; [s->pendingAdd removeObject:as[i]]; }
            UNLOCK;
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, as, n);
        LEAVE;
    });
    HOOK(c, "removeAllAllocations", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecRSet *s = rset_state(self);
            LOCK;
            s->pendingRemoveAll = YES;
            [s->pendingAdd removeAllObjects];
            [s->pendingRemove removeAllObjects];
            UNLOCK;
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "commit", ^void(id self) {
        ENTER(_n);
        NSHashTable *toRemove = nil;
        uint64_t myGen = 0;
        if (outer) {
            RecRSet *s = rset_state(self);
            BOOL added = NO;
            LOCK;
            myGen = ++s->commitGen;
            BOOL doRemoveAll = s->pendingRemoveAll;
            s->pendingRemoveAll = NO;
            NSArray *removes = s->pendingRemove.allObjects;
            [s->pendingRemove removeAllObjects];
            NSArray *adds = s->pendingAdd.allObjects;
            [s->pendingAdd removeAllObjects];
            if (doRemoveAll || removes.count) {
                toRemove = [NSHashTable weakObjectsHashTable];
                if (doRemoveAll) {
                    for (id x in s->committed.allObjects) [toRemove addObject:x];
                }
                for (id x in removes) [toRemove addObject:x];
                for (id x in adds) [toRemove removeObject:x];
            }
            if (adds.count) {
                added = YES;
                g_rset_gen++;
                NSNumber *genNum = @(myGen);
                for (id x in adds) {
                    [s->committed addObject:x];
                    [s->lastAddGen setObject:genNum forKey:x];
                }
            }
            UNLOCK;
            if (added) global_residency_late();
        }
        ((void (*)(id, SEL))_o)(self, _s);
        if (outer && toRemove.count) {
            RecRSet *s = rset_state(self);
            LOCK;
            for (id x in toRemove.allObjects) {
                NSNumber *ag = [s->lastAddGen objectForKey:x];
                if (![s->pendingAdd containsObject:x] && (!ag || ag.unsignedLongLongValue < myGen))
                    [s->committed removeObject:x];
            }
            UNLOCK;
        }
        LEAVE;
    });
    HOOK(c, "requestResidency", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecRSet *s = rset_state(self);
            LOCK; s->requested = YES; g_rset_gen++; UNLOCK;
            global_residency_late();
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "endResidency", ^void(id self) {
        ENTER(_n);
        ((void (*)(id, SEL))_o)(self, _s);
        if (outer) {
            RecRSet *s = rset_state(self);
            LOCK; s->requested = NO; UNLOCK;
        }
        LEAVE;
    });
}

// --------------------------------------------------------------------------- queue / command buffer
static void hook_queue_class(Class c) {
    CLAIM_GUARD(@"queue", c);
    HOOK(c, "commandBuffer", ^void *(id self) {
        ENTER(_n);
        void *r = NULL;
        if (outer && g_encoder_status && [self respondsToSelector:@selector(commandBufferWithDescriptor:)]) {
            MTLCommandBufferDescriptor *desc = [MTLCommandBufferDescriptor new];
            desc.retainedReferences = YES;
            desc.errorOptions = MTLCommandBufferErrorOptionEncoderExecutionStatus;
            t_depth++;
            __autoreleasing id cb = [(id<MTLCommandQueue>)self commandBufferWithDescriptor:desc];
            t_depth--;
            if (cb) r = (__bridge void *)cb;
        }
        if (!r) r = ((IMP_o)_o)(self, _s);
        if (r) hook_cb_class(object_getClass((__bridge id)r));
        if (r && outer) cb_state_q((__bridge id)r, self, obj_uid(self), 0);
        LEAVE; return r;
    });
    HOOK(c, "commandBufferWithUnretainedReferences", ^void *(id self) {
        ENTER(_n);
        void *r = NULL;
        if (outer && g_encoder_status && [self respondsToSelector:@selector(commandBufferWithDescriptor:)]) {
            MTLCommandBufferDescriptor *desc = [MTLCommandBufferDescriptor new];
            desc.retainedReferences = NO;
            desc.errorOptions = MTLCommandBufferErrorOptionEncoderExecutionStatus;
            t_depth++;
            __autoreleasing id cb = [(id<MTLCommandQueue>)self commandBufferWithDescriptor:desc];
            t_depth--;
            if (cb) r = (__bridge void *)cb;
        }
        if (!r) r = ((IMP_o)_o)(self, _s);
        if (r) hook_cb_class(object_getClass((__bridge id)r));
        if (r && outer) cb_state_q((__bridge id)r, self, obj_uid(self), 1);
        LEAVE; return r;
    });
    HOOK(c, "commandBufferWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        id use_desc = desc;
        if (outer && g_encoder_status && [desc isKindOfClass:[MTLCommandBufferDescriptor class]]) {
            MTLCommandBufferDescriptor *cp = [(MTLCommandBufferDescriptor *)desc copy];
            cp.errorOptions |= MTLCommandBufferErrorOptionEncoderExecutionStatus;
            use_desc = cp;
        }
        void *r = ((IMP_oo)_o)(self, _s, use_desc);
        if (r) hook_cb_class(object_getClass((__bridge id)r));
        if (r && outer) {
            int unret = 0;
            @try { unret = ![(MTLCommandBufferDescriptor *)use_desc retainedReferences]; } @catch (NSException *e) {}
            cb_state_q((__bridge id)r, self, obj_uid(self), unret);
        }
        LEAVE; return r;
    });
    HOOK(c, "addResidencySet:", ^void(id self, id rs) {
        ENTER(_n);
        if (outer && rs) queue_add_rset(self, rs);
        ((void (*)(id, SEL, id))_o)(self, _s, rs);
        LEAVE;
    });
    HOOK(c, "addResidencySets:count:", ^void(id self, const __unsafe_unretained id *rss, NSUInteger n) {
        ENTER(_n);
        if (outer && rss) for (NSUInteger i = 0; i < n; i++) if (rss[i]) queue_add_rset(self, rss[i]);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rss, n);
        LEAVE;
    });
    HOOK(c, "removeResidencySet:", ^void(id self, id rs) {
        ENTER(_n);
        ((void (*)(id, SEL, id))_o)(self, _s, rs);
        if (outer && rs) queue_remove_rset(self, rs);
        LEAVE;
    });
    HOOK(c, "removeResidencySets:count:", ^void(id self, const __unsafe_unretained id *rss, NSUInteger n) {
        ENTER(_n);
        NSMutableArray *rsets = nil;
        if (outer && rss && n) {
            rsets = [NSMutableArray arrayWithCapacity:n];
            for (NSUInteger i = 0; i < n; i++) if (rss[i]) [rsets addObject:rss[i]];
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rss, n);
        for (id rs in rsets) queue_remove_rset(self, rs);
        LEAVE;
    });
    HOOK(c, "updateBufferMappings:heap:operations:count:", ^void(id self, id buf, id heap, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && buf) {
            register_buffer(buf);
            if (g_events_on)
                emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"buffer",
                       @"buf": bref(buf), @"heap_uid": @(heap ? obj_uid(heap) : 0), @"count": @(n)});
        }
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, buf, heap, ops, n);
        LEAVE;
    });
    HOOK(c, "copyBufferMappingsFromBuffer:toBuffer:operations:count:", ^void(id self, id src, id dst, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && (src || dst)) {
            if (src) register_buffer(src);
            if (dst) register_buffer(dst);
            if (g_events_on)
                emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"buffer_copy",
                       @"src": bref(src), @"dst": bref(dst), @"count": @(n)});
        }
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, src, dst, ops, n);
        LEAVE;
    });
    HOOK(c, "updateTextureMappings:heap:operations:count:", ^void(id self, id tex, id heap, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && tex && g_events_on)
            emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"texture",
                   @"tex": tex_ref(tex), @"heap_uid": @(heap ? obj_uid(heap) : 0), @"count": @(n)});
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, tex, heap, ops, n);
        LEAVE;
    });
    HOOK(c, "copyTextureMappingsFromTexture:toTexture:operations:count:", ^void(id self, id src, id dst, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && (src || dst) && g_events_on)
            emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"texture_copy",
                   @"src": tex_ref(src), @"dst": tex_ref(dst), @"count": @(n)});
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, src, dst, ops, n);
        LEAVE;
    });
}

// The program may still write a shared buffer after encoding a dispatch and before committing
// its command buffer; the GPU reads the bytes of commit time. And a command buffer encoded after
// the dispatch may be committed (or enqueued) before it, or run on another queue: GPU work that
// runs first and writes the buffer. A valid CPU snapshot whose bytes changed by commit, or whose
// memory such a command buffer touched (pending, or any with an opaque_encoder), gets a meta line
// {"phase": "invalid", "seq", "buffer", "why"} (the dispatch line is already written;
// lean/AIRLean/Rec/Recording.lean applies it).
static BOOL pending_in(NSData *ps, id<MTLBuffer> b) {
    uint64_t r[4];
    mem_ranges(b, r);
    uint64_t key = buf_pend_key_existing(b);
    const Pending *e = ps.bytes;
    for (size_t i = 0; i < ps.length / sizeof *e; i++)
        if ((key != 0 && e[i].key == key) || overlaps(e[i].r, r) || overlaps(e[i].r + 2, r + 2)) return YES;
    return NO;
}
static uint64_t icb_current_gen(id icb);
static void recheck_snapshots(RecCB *s) {
    NSMutableArray *first = [NSMutableArray array];   // command buffers that may run before s
    NSMutableData *ahead = [NSMutableData data];      // the Pending entries they touched
    LOCK;
    if (!s->pos) s->pos = ++g_enqn;
    NSArray *cs = [s->checks copy];
    [s->checks removeAllObjects];
    NSArray *ics = [s->icbChecks copy];
    [s->icbChecks removeAllObjects];
    BOOL all = g_pend_lost;
    BOOL uncomm = NO;
    for (RecCB *o in (cs.count || ics.count) ? g_live_cbs.allObjects : @[])
        if (o != s && !o->released && o->pos && (o->qid != s->qid || !o->qid || o->pos < s->pos)) {
            [first addObject:o];
            if (!atomic_load(&o->committed)) uncomm = YES;
            all |= o->opaque || uncomm;
        }
    for (size_t i = 0; i < g_npend && first.count && !all; i++) {
        PendingKey pk = {g_pend[i].key, {g_pend[i].r[0], g_pend[i].r[1], g_pend[i].r[2], g_pend[i].r[3]}};
        NSData *dk = [NSData dataWithBytes:&pk length:sizeof pk];
        for (RecCB *o in first)
            if ([o->touched containsObject:dk]) {
                [ahead appendBytes:&g_pend[i] length:sizeof g_pend[i]];
                break;
            }
    }
    UNLOCK;
    BOOL waitPend = (cs.count || ics.count) ? waits_pending() : NO;
    for (NSArray *c in cs) @autoreleasepool {
        id<MTLBuffer> b = ((RecWeakBox *)c[1])->obj;
        NSUInteger start = [c[2] unsignedLongValue], len = [c[3] unsignedLongValue];
        NSString *why = nil;
        NSString *bname = c.count >= 6 ? c[5] : (b ? buf_id(b) : @"");
        if (all) {
            why = @"GPU work committed before";
        } else if (waitPend) {
            why = @"unsatisfied event wait before commit";
        } else if (!b) {
            why = @"freed before commit";
        } else if (pending_in(ahead, b)) {
            why = @"GPU work committed before";
        } else if (c[4] != (id)[NSNull null]) {
            uint64_t want = [c[4] unsignedLongLongValue];
            if (cpu_visible(b)) {
                int gsup = guard_suppress_push();
                const uint8_t *p = b.contents;
                NSUInteger blen = b.length;
                BOOL mismatch = (!p || start > blen || len > blen - start || snap_hash(p + start, len) != want);
                guard_suppress_pop(gsup);
                if (mismatch) why = @"changed before commit";
            } else if (b.storageMode == MTLStorageModePrivate && g_snap_private) {
                NSUInteger blen = b.length;
                NSData *now = (start <= blen && len <= blen - start) ? private_snapshot(b, start, len) : nil;
                if (!now || now.length != len || snap_hash(now.bytes, len) != want)
                    why = @"changed before commit";
            }
        }
        if (why) write_line(&g_meta, @{@"phase": @"invalid", @"seq": c[0], @"buffer": bname, @"why": why});
    }
    for (NSArray *ic in ics) @autoreleasepool {
        id icb = ic[0];
        uint64_t wantGen = [ic[1] unsignedLongLongValue];
        NSArray *seqs = ic[2];
        if (uncomm || waitPend || icb_current_gen(icb) != wantGen) {
            for (NSNumber *sq in seqs)
                write_line(&g_meta, @{@"phase": @"invalid", @"seq": sq, @"buffer": @"*icb*",
                                      @"why": @"ICB mutated before commit"});
        }
    }
    write_line(&g_meta, @{@"phase": @"cb-checked", @"cb": @(s->cbid)});
}

// --------------------------------------------------------------------------- render command encoder
static void opaque_encoder(id cb, NSString *kind);

@interface RecRenderEnc : NSObject {
@public
    id pso;
    __weak id vbufs[MAXB];
    NSUInteger voffs[MAXB];
    NSUInteger vstrides[MAXB];
    NSData *__strong vbytes[MAXB];
    BOOL vnil[MAXB];
    __weak id fbufs[MAXB];
    NSUInteger foffs[MAXB];
    NSData *__strong fbytes[MAXB];
    BOOL fnil[MAXB];
    __weak id obufs[MAXB];
    NSUInteger ooffs[MAXB];
    NSData *__strong obytes[MAXB];
    BOOL onil[MAXB];
    __weak id mbufs[MAXB];
    NSUInteger moffs[MAXB];
    NSData *__strong mbytes[MAXB];
    BOOL mnil[MAXB];
    BOOL hasTextures;
    NSDictionary *passInfo;
    BOOL hasViewport;
    MTLViewport viewport;
    BOOL hasCullMode;
    NSUInteger cullMode;
    BOOL hasWinding;
    NSUInteger frontFacingWinding;
    BOOL firstDrawClean;
    NSUInteger drawCount;
    RecCB *cb;
    __weak id cbObj;
    long eid;
    os_unfair_lock lock;
}
@end
@implementation RecRenderEnc
@end

static const void *kRenderEnc = &kRenderEnc;

static RecRenderEnc *render_enc_state(id enc) {
    return enc ? objc_getAssociatedObject(enc, kRenderEnc) : nil;
}

static NSDictionary *render_pass_info(MTLRenderPassDescriptor *desc) {
    NSMutableDictionary *info = [NSMutableDictionary dictionary];
    NSMutableArray *colors = [NSMutableArray array];
    NSUInteger w = 0, h = 0;
    @try {
        if ([desc respondsToSelector:@selector(renderTargetWidth)]) w = desc.renderTargetWidth;
        if ([desc respondsToSelector:@selector(renderTargetHeight)]) h = desc.renderTargetHeight;
        for (NSUInteger i = 0; i < 8; i++) {
            MTLRenderPassColorAttachmentDescriptor *ca = desc.colorAttachments[i];
            id<MTLTexture> tex = ca ? ca.texture : nil;
            if (!tex) continue;
            if (!w) w = tex.width;
            if (!h) h = tex.height;
            [colors addObject:@{
                @"index": @(i),
                @"pixel_format": @((NSUInteger)tex.pixelFormat),
                @"width": @(tex.width),
                @"height": @(tex.height),
                @"sample_count": @(tex.sampleCount ?: 1),
            }];
        }
        id<MTLTexture> dtex = desc.depthAttachment ? desc.depthAttachment.texture : nil;
        if (dtex) {
            if (!w) w = dtex.width;
            if (!h) h = dtex.height;
            info[@"depth_attachment"] = @{
                @"pixel_format": @((NSUInteger)dtex.pixelFormat),
                @"width": @(dtex.width),
                @"height": @(dtex.height),
                @"sample_count": @(dtex.sampleCount ?: 1),
            };
        }
        id<MTLTexture> stex = desc.stencilAttachment ? desc.stencilAttachment.texture : nil;
        if (stex) {
            if (!w) w = stex.width;
            if (!h) h = stex.height;
            info[@"stencil_attachment"] = @{
                @"pixel_format": @((NSUInteger)stex.pixelFormat),
                @"width": @(stex.width),
                @"height": @(stex.height),
                @"sample_count": @(stex.sampleCount ?: 1),
            };
        }
    } @catch (NSException *ex) {}
    info[@"color_attachments"] = colors;
    info[@"width"] = @(w ?: 64);
    info[@"height"] = @(h ?: 64);
    return info;
}

static NSDictionary *render_fn_for_json(NSDictionary *fn) {
    if (!fn) return nil;
    NSMutableDictionary *out = [NSMutableDictionary dictionary];
    for (NSString *k in @[@"kernel", @"library_kind", @"library_path", @"compile_options",
                          @"function_constants", @"caller_image", @"loader_image"])
        if (fn[k]) out[k] = fn[k];
    if ([fn[@"source"] isKindOfClass:[NSString class]]) put_source(out, fn[@"source"]);
    return out;
}

static void render_snapshot_stage(id __strong *bufs, const NSUInteger *offs, const NSUInteger *strides,
                                  NSData *__strong *bytes, const BOOL *nils,
                                  RecCB *cb, long seq,
                                  NSMutableArray *outBufs, NSMutableArray *outBytes,
                                  NSMutableArray *outNils, NSMutableArray *touchedBufs) {
    for (int i = 0; i < MAXB; i++) {
        if (bytes[i]) {
            NSMutableDictionary *bd = [@{
                @"index": @(i),
                @"data": [bytes[i] base64EncodedStringWithOptions:0],
            } mutableCopy];
            if (strides && strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(strides[i]);
            [outBytes addObject:bd];
            continue;
        }
        if (nils[i]) {
            if (outNils) [outNils addObject:@(i)];
            continue;
        }
        id<MTLBuffer> b = bufs[i];
        if (!b) continue;
        NSMutableDictionary *bd = binding_dict(b, i, offs[i], NULL, cb, seq);
        if (strides && strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(strides[i]);
        [outBufs addObject:bd];
        [touchedBufs addObject:b];
    }
}

static void record_render_draw(id enc, NSString *drawKind, NSUInteger primType,
                               NSUInteger vStart, NSUInteger vCount, NSUInteger instCount,
                               NSInteger baseVertex, NSUInteger baseInstance,
                               NSUInteger indexCount, NSUInteger indexType,
                               id<MTLBuffer> indexBuffer, NSUInteger indexOffset,
                               MTLSize meshGrid, MTLSize objectTpt, MTLSize meshTpt) {
    RecRenderEnc *e = render_enc_state(enc);
    if (!e) return;
    @autoreleasepool {
        id pso = nil;
        RecCB *cb = nil;
        NSDictionary *passInfo = nil;
        BOOL hasViewport = NO, hasCullMode = NO, hasWinding = NO, hasTextures = NO, firstDraw = NO;
        MTLViewport viewport = {0};
        NSUInteger cullMode = 0, frontFacingWinding = 0;
        id vbufs[MAXB] = {0}, fbufs[MAXB] = {0}, obufs[MAXB] = {0}, mbufs[MAXB] = {0};
        NSUInteger voffs[MAXB] = {0}, vstrides[MAXB], foffs[MAXB] = {0}, ooffs[MAXB] = {0}, moffs[MAXB] = {0};
        NSData *vbytes[MAXB] = {0}, *fbytes[MAXB] = {0}, *obytes[MAXB] = {0}, *mbytes[MAXB] = {0};
        BOOL vnil[MAXB] = {0}, fnil[MAXB] = {0}, onil[MAXB] = {0}, mnil[MAXB] = {0};

        os_unfair_lock_lock(&e->lock);
        pso = e->pso;
        NSDictionary *prov = get_prov(pso);
        if (!prov) {
            e->drawCount++;
            os_unfair_lock_unlock(&e->lock);
            return;
        }
        cb = e->cb;
        firstDraw = (e->drawCount == 0 && e->firstDrawClean);
        e->drawCount++;
        passInfo = e->passInfo;
        hasViewport = e->hasViewport;
        viewport = e->viewport;
        hasCullMode = e->hasCullMode;
        cullMode = e->cullMode;
        hasWinding = e->hasWinding;
        frontFacingWinding = e->frontFacingWinding;
        hasTextures = e->hasTextures;
        for (int i = 0; i < MAXB; i++) {
            vbufs[i] = e->vbufs[i]; voffs[i] = e->voffs[i]; vstrides[i] = e->vstrides[i];
            vbytes[i] = e->vbytes[i]; vnil[i] = e->vnil[i];
            fbufs[i] = e->fbufs[i]; foffs[i] = e->foffs[i]; fbytes[i] = e->fbytes[i]; fnil[i] = e->fnil[i];
            obufs[i] = e->obufs[i]; ooffs[i] = e->ooffs[i]; obytes[i] = e->obytes[i]; onil[i] = e->onil[i];
            mbufs[i] = e->mbufs[i]; moffs[i] = e->moffs[i]; mbytes[i] = e->mbytes[i]; mnil[i] = e->mnil[i];
        }
        os_unfair_lock_unlock(&e->lock);

        cb_active(cb);
        long seq = atomic_fetch_add_explicit(&g_seq, 1, memory_order_acq_rel);

        t_nosnap = NO;
        t_waitpend = g_snapshot && (waits_pending() || enqueued_ahead(cb));
        t_enc = nil;
        t_copies = nil;
        BOOL prev_ignore_opaque = t_ignore_self_opaque;
        if (firstDraw && cb && cb->opaque) t_ignore_self_opaque = YES;

        NSMutableArray *vBufs = [NSMutableArray array], *vByts = [NSMutableArray array], *vNils = [NSMutableArray array];
        NSMutableArray *fBufs = [NSMutableArray array], *fByts = [NSMutableArray array];
        NSMutableArray *oBufs = [NSMutableArray array], *oByts = [NSMutableArray array];
        NSMutableArray *mBufs = [NSMutableArray array], *mByts = [NSMutableArray array], *mNils = [NSMutableArray array];
        NSMutableArray *touched = [NSMutableArray array];

        render_snapshot_stage(vbufs, voffs, vstrides, vbytes, vnil, cb, seq, vBufs, vByts, vNils, touched);
        render_snapshot_stage(fbufs, foffs, NULL, fbytes, fnil, cb, seq, fBufs, fByts, nil, touched);
        render_snapshot_stage(obufs, ooffs, NULL, obytes, onil, cb, seq, oBufs, oByts, nil, touched);
        render_snapshot_stage(mbufs, moffs, NULL, mbytes, mnil, cb, seq, mBufs, mByts, mNils, touched);

        NSMutableDictionary *idxBufDict = nil;
        if (indexBuffer) {
            idxBufDict = binding_dict(indexBuffer, -1, indexOffset, NULL, cb, seq);
            [touched addObject:indexBuffer];
        }
        t_ignore_self_opaque = prev_ignore_opaque;

        BOOL isMesh = [drawKind isEqualToString:@"mesh_threadgroups"] || [drawKind isEqualToString:@"mesh_threads"];
        NSMutableDictionary *render = [NSMutableDictionary dictionary];
        render[@"draw_kind"] = drawKind;
        render[@"primitive_type"] = @(primType);
        render[@"vertex_start"] = @(vStart);
        render[@"vertex_count"] = @(vCount);
        render[@"instance_count"] = @(instCount);
        render[@"base_vertex"] = @(baseVertex);
        render[@"base_instance"] = @(baseInstance);
        if ([drawKind isEqualToString:@"indexed"]) {
            render[@"index_count"] = @(indexCount);
            render[@"index_type"] = @(indexType);
            if (idxBufDict) render[@"index_buffer"] = idxBufDict;
        }
        if (isMesh) {
            render[@"mesh_grid"] = size3(meshGrid);
            render[@"object_tpt"] = size3(objectTpt);
            render[@"mesh_tpt"] = size3(meshTpt);
        }
        NSDictionary *vf = render_fn_for_json(prov[@"vertex_function"]);
        NSDictionary *ff = render_fn_for_json(prov[@"fragment_function"]);
        NSDictionary *of = render_fn_for_json(prov[@"object_function"]);
        NSDictionary *mf = render_fn_for_json(prov[@"mesh_function"]);
        if (vf) render[@"vertex_function"] = vf;
        if (ff) render[@"fragment_function"] = ff;
        if (of) render[@"object_function"] = of;
        if (mf) render[@"mesh_function"] = mf;
        if (prov[@"vertex_descriptor"]) render[@"vertex_descriptor"] = prov[@"vertex_descriptor"];
        if (prov[@"pipeline"]) render[@"pipeline"] = prov[@"pipeline"];
        if (passInfo) render[@"pass"] = passInfo;
        if (hasViewport &&
            isfinite(viewport.originX) && isfinite(viewport.originY) &&
            isfinite(viewport.width) && isfinite(viewport.height) &&
            isfinite(viewport.znear) && isfinite(viewport.zfar)) {
            render[@"viewport"] = @{
                @"originX": @(viewport.originX), @"originY": @(viewport.originY),
                @"width": @(viewport.width), @"height": @(viewport.height),
                @"znear": @(viewport.znear), @"zfar": @(viewport.zfar),
            };
        }
        if (hasCullMode) render[@"cull_mode"] = @(cullMode);
        if (hasWinding) render[@"front_facing_winding"] = @(frontFacingWinding);
        if (hasTextures) render[@"has_textures"] = @YES;
        render[@"vertex_buffers"] = vBufs;
        render[@"vertex_bytes"] = vByts;
        render[@"fragment_buffers"] = fBufs;
        render[@"fragment_bytes"] = fByts;
        render[@"object_buffers"] = oBufs;
        render[@"object_bytes"] = oByts;
        render[@"mesh_buffers"] = mBufs;
        render[@"mesh_bytes"] = mByts;

        NSMutableDictionary *d = [NSMutableDictionary dictionary];
        d[@"stage"] = @"render";
        d[@"kernel"] = prov[@"kernel"] ?: @"<unknown>";
        d[@"library_kind"] = prov[@"library_kind"] ?: @"unknown";
        d[@"library_path"] = prov[@"library_path"] ?: [NSNull null];
        put_source(d, prov[@"source"]);
        d[@"compile_options"] = prov[@"compile_options"] ?: @{};
        d[@"function_constants"] = prov[@"function_constants"] ?: @{};
        if (prov[@"caller_image"]) d[@"caller_image"] = prov[@"caller_image"];
        if (prov[@"loader_image"]) d[@"loader_image"] = prov[@"loader_image"];
        d[@"dispatch_kind"] = @"render";
        if (isMesh) {
            d[@"grid"] = size3(meshGrid);
            d[@"threads_per_threadgroup"] = size3(meshTpt);
        } else {
            d[@"grid"] = @[@([drawKind isEqualToString:@"indexed"] ? indexCount : vCount), @(instCount), @1];
            d[@"threads_per_threadgroup"] = @[@1, @1, @1];
        }
        d[@"threadgroup_memory"] = @{};
        d[@"buffers"] = isMesh ? mBufs : vBufs;
        d[@"bytes_args"] = isMesh ? mByts : vByts;
        NSMutableArray *primNils = isMesh ? mNils : vNils;
        if (primNils.count) d[@"nil_buffers"] = primNils;
        d[@"resources"] = @[];
        d[@"pointer_fixups"] = @[];
        d[@"origin"] = [NSString stringWithFormat:@"rec:pid=%d render",
                        atomic_load_explicit(&g_pid, memory_order_relaxed)];
        d[@"render"] = render;
        d[@"seq"] = @(seq);
        d[@"command_buffer"] = @(cb ? cb->cbid : 0);
        d[@"fmt"] = @(atoi(MTLREC_FORMAT_VERSION));

        write_line(&g_out, d);
        if (cb) {
            for (id<MTLBuffer> b in touched) touch(cb, b);
        }
    }
}

static void render_bump_draw(id self) {
    RecRenderEnc *e = render_enc_state(self);
    if (e) { os_unfair_lock_lock(&e->lock); e->drawCount++; os_unfair_lock_unlock(&e->lock); }
}
static void hook_render_encoder_class(Class c) {
    CLAIM_GUARD(@"renderencoder", c);
    HOOK(c, "setRenderPipelineState:", ^void(id self, id pso) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) { os_unfair_lock_lock(&e->lock); e->pso = pso; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        LEAVE;
    });
    // ---- vertex buffers / bytes
    HOOK(c, "setVertexBuffer:offset:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->vbufs[idx] = buf; e->voffs[idx] = off; e->vstrides[idx] = NOSTRIDE;
                e->vbytes[idx] = nil; e->vnil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        LEAVE;
    });
    HOOK(c, "setVertexBuffer:offset:attributeStride:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger st, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->vbufs[idx] = buf; e->voffs[idx] = off; e->vstrides[idx] = st;
                e->vbytes[idx] = nil; e->vnil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, buf, off, st, idx);
        LEAVE;
    });
    HOOK(c, "setVertexBufferOffset:atIndex:", ^void(id self, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) { os_unfair_lock_lock(&e->lock); e->voffs[idx] = off; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, off, idx);
        LEAVE;
    });
    HOOK(c, "setVertexBufferOffset:attributeStride:atIndex:", ^void(id self, NSUInteger off, NSUInteger st, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->voffs[idx] = off; e->vstrides[idx] = st;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, off, st, idx);
        LEAVE;
    });
    HOOK(c, "setVertexBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *os, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && rg.location < MAXB) {
                NSUInteger lim = MIN(rg.length, MAXB - rg.location);
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    e->vbufs[idx] = b; e->voffs[idx] = os ? os[i] : 0; e->vstrides[idx] = NOSTRIDE;
                    e->vbytes[idx] = nil; e->vnil[idx] = (b == nil);
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, os, rg);
        LEAVE;
    });
    HOOK(c, "setVertexBuffers:offsets:attributeStrides:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *os, const NSUInteger *ss, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && rg.location < MAXB) {
                NSUInteger lim = MIN(rg.length, MAXB - rg.location);
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    e->vbufs[idx] = b; e->voffs[idx] = os ? os[i] : 0; e->vstrides[idx] = ss ? ss[i] : NOSTRIDE;
                    e->vbytes[idx] = nil; e->vnil[idx] = (b == nil);
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, const NSUInteger *, NSRange))_o)(self, _s, bs, os, ss, rg);
        LEAVE;
    });
    HOOK(c, "setVertexBytes:length:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                NSData *data = (p && len) ? [NSData dataWithBytes:p length:len] : [NSData data];
                os_unfair_lock_lock(&e->lock);
                e->vbufs[idx] = nil; e->voffs[idx] = 0; e->vstrides[idx] = NOSTRIDE;
                e->vbytes[idx] = data; e->vnil[idx] = NO;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
        LEAVE;
    });
    HOOK(c, "setVertexBytes:length:attributeStride:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger st, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                NSData *data = (p && len) ? [NSData dataWithBytes:p length:len] : [NSData data];
                os_unfair_lock_lock(&e->lock);
                e->vbufs[idx] = nil; e->voffs[idx] = 0; e->vstrides[idx] = st;
                e->vbytes[idx] = data; e->vnil[idx] = NO;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, p, len, st, idx);
        LEAVE;
    });
    // ---- fragment buffers / bytes
    HOOK(c, "setFragmentBuffer:offset:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->fbufs[idx] = buf; e->foffs[idx] = off;
                e->fbytes[idx] = nil; e->fnil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        LEAVE;
    });
    HOOK(c, "setFragmentBufferOffset:atIndex:", ^void(id self, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) { os_unfair_lock_lock(&e->lock); e->foffs[idx] = off; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, off, idx);
        LEAVE;
    });
    HOOK(c, "setFragmentBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *os, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && rg.location < MAXB) {
                NSUInteger lim = MIN(rg.length, MAXB - rg.location);
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    e->fbufs[idx] = b; e->foffs[idx] = os ? os[i] : 0;
                    e->fbytes[idx] = nil; e->fnil[idx] = (b == nil);
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, os, rg);
        LEAVE;
    });
    HOOK(c, "setFragmentBytes:length:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                NSData *data = (p && len) ? [NSData dataWithBytes:p length:len] : [NSData data];
                os_unfair_lock_lock(&e->lock);
                e->fbufs[idx] = nil; e->foffs[idx] = 0;
                e->fbytes[idx] = data; e->fnil[idx] = NO;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
        LEAVE;
    });
    // ---- object buffers / bytes
    HOOK(c, "setObjectBuffer:offset:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->obufs[idx] = buf; e->ooffs[idx] = off;
                e->obytes[idx] = nil; e->onil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        LEAVE;
    });
    HOOK(c, "setObjectBufferOffset:atIndex:", ^void(id self, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) { os_unfair_lock_lock(&e->lock); e->ooffs[idx] = off; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, off, idx);
        LEAVE;
    });
    HOOK(c, "setObjectBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *os, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && rg.location < MAXB) {
                NSUInteger lim = MIN(rg.length, MAXB - rg.location);
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    e->obufs[idx] = b; e->ooffs[idx] = os ? os[i] : 0;
                    e->obytes[idx] = nil; e->onil[idx] = (b == nil);
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, os, rg);
        LEAVE;
    });
    HOOK(c, "setObjectBytes:length:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                NSData *data = (p && len) ? [NSData dataWithBytes:p length:len] : [NSData data];
                os_unfair_lock_lock(&e->lock);
                e->obufs[idx] = nil; e->ooffs[idx] = 0;
                e->obytes[idx] = data; e->onil[idx] = NO;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
        LEAVE;
    });
    // ---- mesh buffers / bytes
    HOOK(c, "setMeshBuffer:offset:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->mbufs[idx] = buf; e->moffs[idx] = off;
                e->mbytes[idx] = nil; e->mnil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        LEAVE;
    });
    HOOK(c, "setMeshBufferOffset:atIndex:", ^void(id self, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) { os_unfair_lock_lock(&e->lock); e->moffs[idx] = off; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, off, idx);
        LEAVE;
    });
    HOOK(c, "setMeshBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *os, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && rg.location < MAXB) {
                NSUInteger lim = MIN(rg.length, MAXB - rg.location);
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    e->mbufs[idx] = b; e->moffs[idx] = os ? os[i] : 0;
                    e->mbytes[idx] = nil; e->mnil[idx] = (b == nil);
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, os, rg);
        LEAVE;
    });
    HOOK(c, "setMeshBytes:length:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                NSData *data = (p && len) ? [NSData dataWithBytes:p length:len] : [NSData data];
                os_unfair_lock_lock(&e->lock);
                e->mbufs[idx] = nil; e->moffs[idx] = 0;
                e->mbytes[idx] = data; e->mnil[idx] = NO;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
        LEAVE;
    });
    // ---- textures (marks render draw inexact if unrecorded textures are bound)
    static const char *const texSels[] = {
        "setVertexTexture:atIndex:", "setFragmentTexture:atIndex:",
        "setObjectTexture:atIndex:", "setMeshTexture:atIndex:",
    };
    for (size_t i = 0; i < 4; i++) {
        HOOK(c, texSels[i], ^void(id self, id tex, NSUInteger idx) {
            ENTER(_n);
            if (outer && tex) {
                RecRenderEnc *e = render_enc_state(self);
                if (e) { os_unfair_lock_lock(&e->lock); e->hasTextures = YES; os_unfair_lock_unlock(&e->lock); }
            }
            ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, tex, idx);
            LEAVE;
        });
    }
    static const char *const texRangeSels[] = {
        "setVertexTextures:withRange:", "setFragmentTextures:withRange:",
        "setObjectTextures:withRange:", "setMeshTextures:withRange:",
    };
    for (size_t i = 0; i < 4; i++) {
        HOOK(c, texRangeSels[i], ^void(id self, const __unsafe_unretained id *ts, NSRange rg) {
            ENTER(_n);
            if (outer && ts && rg.length > 0) {
                NSUInteger lim = MIN(rg.length, (NSUInteger)256);
                for (NSUInteger k = 0; k < lim; k++)
                    if (ts[k]) { RecRenderEnc *e = render_enc_state(self); if (e) { os_unfair_lock_lock(&e->lock); e->hasTextures = YES; os_unfair_lock_unlock(&e->lock); } break; }
            }
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, ts, rg);
            LEAVE;
        });
    }
    // ---- viewport & raster state
    HOOK(c, "setViewport:", ^void(id self, MTLViewport vp) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                os_unfair_lock_lock(&e->lock);
                e->viewport = vp; e->hasViewport = YES;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, MTLViewport))_o)(self, _s, vp);
        LEAVE;
    });
    HOOK(c, "setViewports:count:", ^void(id self, const MTLViewport *vps, NSUInteger n) {
        ENTER(_n);
        if (outer && vps && n > 0) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) { os_unfair_lock_lock(&e->lock); e->viewport = vps[0]; e->hasViewport = YES; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, const MTLViewport *, NSUInteger))_o)(self, _s, vps, n);
        LEAVE;
    });
    HOOK(c, "setCullMode:", ^void(id self, NSUInteger mode) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                os_unfair_lock_lock(&e->lock);
                e->cullMode = mode; e->hasCullMode = YES;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, NSUInteger))_o)(self, _s, mode);
        LEAVE;
    });
    HOOK(c, "setFrontFacingWinding:", ^void(id self, NSUInteger winding) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                os_unfair_lock_lock(&e->lock);
                e->frontFacingWinding = winding; e->hasWinding = YES;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, NSUInteger))_o)(self, _s, winding);
        LEAVE;
    });
    // ---- draw calls
    HOOK(c, "drawPrimitives:vertexStart:vertexCount:", ^void(id self, NSUInteger ptype, NSUInteger vstart, NSUInteger vcount) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"primitives", ptype, vstart, vcount, 1, 0, 0, 0, 0, nil, 0,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, ptype, vstart, vcount);
        LEAVE;
    });
    HOOK(c, "drawPrimitives:vertexStart:vertexCount:instanceCount:", ^void(id self, NSUInteger ptype, NSUInteger vstart, NSUInteger vcount, NSUInteger icount) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"primitives", ptype, vstart, vcount, icount, 0, 0, 0, 0, nil, 0,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, ptype, vstart, vcount, icount);
        LEAVE;
    });
    HOOK(c, "drawPrimitives:vertexStart:vertexCount:instanceCount:baseInstance:", ^void(id self, NSUInteger ptype, NSUInteger vstart, NSUInteger vcount, NSUInteger icount, NSUInteger binst) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"primitives", ptype, vstart, vcount, icount, 0, binst, 0, 0, nil, 0,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, ptype, vstart, vcount, icount, binst);
        LEAVE;
    });
    HOOK(c, "drawIndexedPrimitives:indexCount:indexType:indexBuffer:indexBufferOffset:", ^void(id self, NSUInteger ptype, NSUInteger icount, NSUInteger itype, id<MTLBuffer> ibuf, NSUInteger ioff) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"indexed", ptype, 0, 0, 1, 0, 0, icount, itype, ibuf, ioff,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger))_o)(self, _s, ptype, icount, itype, ibuf, ioff);
        LEAVE;
    });
    HOOK(c, "drawIndexedPrimitives:indexCount:indexType:indexBuffer:indexBufferOffset:instanceCount:", ^void(id self, NSUInteger ptype, NSUInteger icount, NSUInteger itype, id<MTLBuffer> ibuf, NSUInteger ioff, NSUInteger inst) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"indexed", ptype, 0, 0, inst, 0, 0, icount, itype, ibuf, ioff,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger, NSUInteger))_o)(self, _s, ptype, icount, itype, ibuf, ioff, inst);
        LEAVE;
    });
    HOOK(c, "drawIndexedPrimitives:indexCount:indexType:indexBuffer:indexBufferOffset:instanceCount:baseVertex:baseInstance:", ^void(id self, NSUInteger ptype, NSUInteger icount, NSUInteger itype, id<MTLBuffer> ibuf, NSUInteger ioff, NSUInteger inst, NSInteger bvert, NSUInteger binst) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"indexed", ptype, 0, 0, inst, bvert, binst, icount, itype, ibuf, ioff,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger, NSUInteger, NSInteger, NSUInteger))_o)(self, _s, ptype, icount, itype, ibuf, ioff, inst, bvert, binst);
        LEAVE;
    });
    HOOK(c, "drawMeshThreadgroups:threadsPerObjectThreadgroup:threadsPerMeshThreadgroup:", ^void(id self, MTLSize g, MTLSize ot, MTLSize mt) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"mesh_threadgroups", 0, 0, 0, 1, 0, 0, 0, 0, nil, 0, g, ot, mt);
        ((void (*)(id, SEL, MTLSize, MTLSize, MTLSize))_o)(self, _s, g, ot, mt);
        LEAVE;
    });
    HOOK(c, "drawMeshThreads:threadsPerObjectThreadgroup:threadsPerMeshThreadgroup:", ^void(id self, MTLSize g, MTLSize ot, MTLSize mt) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"mesh_threads", 0, 0, 0, 1, 0, 0, 0, 0, nil, 0, g, ot, mt);
        ((void (*)(id, SEL, MTLSize, MTLSize, MTLSize))_o)(self, _s, g, ot, mt);
        LEAVE;
    });
    // Indirect/tile/patch/ICB render commands may write buffers: bump drawCount so firstDrawClean clears.
#define HOOK_RENDER_BUMP(SELSTR, SIG, ARGS, CALL) \
    HOOK(c, SELSTR, ^void ARGS { ENTER(_n); if (outer) render_bump_draw(self); ((void (*)SIG)_o) CALL; LEAVE; })
    HOOK_RENDER_BUMP("drawPrimitives:indirectBuffer:indirectBufferOffset:",
        (id, SEL, NSUInteger, id, NSUInteger), (id self, NSUInteger pt, id ib, NSUInteger off), (self, _s, pt, ib, off));
    HOOK_RENDER_BUMP("drawIndexedPrimitives:indexType:indexBuffer:indexBufferOffset:indirectBuffer:indirectBufferOffset:",
        (id, SEL, NSUInteger, NSUInteger, id, NSUInteger, id, NSUInteger),
        (id self, NSUInteger pt, NSUInteger it, id ibuf, NSUInteger ioff, id ind, NSUInteger indOff),
        (self, _s, pt, it, ibuf, ioff, ind, indOff));
    HOOK_RENDER_BUMP("drawMeshThreadgroupsWithIndirectBuffer:indirectBufferOffset:threadsPerObjectThreadgroup:threadsPerMeshThreadgroup:",
        (id, SEL, id, NSUInteger, MTLSize, MTLSize), (id self, id ind, NSUInteger indOff, MTLSize ot, MTLSize mt), (self, _s, ind, indOff, ot, mt));
    HOOK_RENDER_BUMP("dispatchThreadsPerTile:", (id, SEL, MTLSize), (id self, MTLSize sz), (self, _s, sz));
    HOOK_RENDER_BUMP("executeCommandsInBuffer:withRange:", (id, SEL, id, NSRange), (id self, id icb, NSRange rg), (self, _s, icb, rg));
    HOOK_RENDER_BUMP("executeCommandsInBuffer:indirectBuffer:indirectBufferOffset:",
        (id, SEL, id, id, NSUInteger), (id self, id icb, id ib, NSUInteger off), (self, _s, icb, ib, off));
    HOOK_RENDER_BUMP("drawPatches:patchStart:patchCount:patchIndexBuffer:patchIndexBufferOffset:instanceCount:baseInstance:",
        (id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger, NSUInteger, NSUInteger),
        (id self, NSUInteger ncp, NSUInteger ps, NSUInteger pc, id pib, NSUInteger pio, NSUInteger ic, NSUInteger bi),
        (self, _s, ncp, ps, pc, pib, pio, ic, bi));
    HOOK_RENDER_BUMP("drawIndexedPatches:patchStart:patchCount:patchIndexBuffer:patchIndexBufferOffset:controlPointIndexBuffer:controlPointIndexBufferOffset:instanceCount:baseInstance:",
        (id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger, id, NSUInteger, NSUInteger, NSUInteger),
        (id self, NSUInteger ncp, NSUInteger ps, NSUInteger pc, id pib, NSUInteger pio, id cib, NSUInteger cio, NSUInteger ic, NSUInteger bi),
        (self, _s, ncp, ps, pc, pib, pio, cib, cio, ic, bi));
#undef HOOK_RENDER_BUMP
    HOOK(c, "endEncoding", ^void(id self) {
        ENTER(_n);
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
}

static id texture_buffer(id<MTLTexture> t);
static void render_encoder_created(id enc, id cb, id desc) {
    if (!enc) return;
    RecRenderEnc *e = [RecRenderEnc new];
    e->cb = cb_state(cb);
    e->cbObj = cb;
    LOCK;
    e->eid = ++g_objid;
    e->firstDrawClean = (e->cb != nil && !e->cb->opaque);
    UNLOCK;
    e->lock = OS_UNFAIR_LOCK_INIT;
    for (int i = 0; i < MAXB; i++) e->vstrides[i] = NOSTRIDE;
    if ([desc isKindOfClass:[MTLRenderPassDescriptor class]]) {
        MTLRenderPassDescriptor *rpd = (MTLRenderPassDescriptor *)desc;
        e->passInfo = render_pass_info(rpd);
        @try {
            for (NSUInteger i = 0; i < 8; i++) {
                id<MTLTexture> tex = rpd.colorAttachments[i] ? rpd.colorAttachments[i].texture : nil;
                id tb = tex ? texture_buffer(tex) : nil;
                if (tb && e->cb) touch(e->cb, tb);
            }
            id<MTLTexture> dtex = rpd.depthAttachment ? rpd.depthAttachment.texture : nil;
            id dtb = dtex ? texture_buffer(dtex) : nil;
            if (dtb && e->cb) touch(e->cb, dtb);
            id<MTLTexture> stex = rpd.stencilAttachment ? rpd.stencilAttachment.texture : nil;
            id stb = stex ? texture_buffer(stex) : nil;
            if (stb && e->cb) touch(e->cb, stb);
        } @catch (NSException *ex) {}
    }
    objc_setAssociatedObject(enc, kRenderEnc, e, OBJC_ASSOCIATION_RETAIN);
    hook_render_encoder_class(object_getClass(enc));
    if (cb) opaque_encoder(cb, @"render");
}

// An encoder whose work the recorder does not follow (parallel render, acceleration structures,
// resource state, ML) writes memory it cannot name: all memory is pending (is_dirty) until its
// command buffer completes, and an opaque_pass event is emitted into the ordering trace.
static void opaque_encoder(id cb, NSString *kind) {
    RecCB *s = cb_state(cb);
    uint64_t cbid = s ? s->cbid : 0;
    LOCK;
    if (s && !s->opaque && !s->released) { s->opaque = YES; g_opaque++; }
    UNLOCK;
    emit(@{@"ev": @"opaque_pass", @"cb": @(cbid), @"kind": kind ?: @"unknown"});
}

static void hook_cb_class(Class c) {
    CLAIM_GUARD(@"commandbuffer", c);
    static const char *const opaque0[] = {"accelerationStructureCommandEncoder", "resourceStateCommandEncoder"};
    static const char *const opaque0k[] = {"accel", "resource_state"};
    static const char *const opaque1[] = {
        "parallelRenderCommandEncoderWithDescriptor:", "accelerationStructureCommandEncoderWithDescriptor:",
        "resourceStateCommandEncoderWithDescriptor:"};
    static const char *const opaque1k[] = {"parallel_render", "accel", "resource_state"};
    HOOK(c, "renderCommandEncoderWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) render_encoder_created((__bridge id)r, self, desc);
        LEAVE; return r;
    });
    for (size_t i = 0; i < 2; i++) {
        NSString *kind = [NSString stringWithUTF8String:opaque0k[i]];
        HOOK(c, opaque0[i], ^void *(id self) {
            ENTER(_n);
            void *r = ((IMP_o)_o)(self, _s);
            if (outer && r) {
                opaque_encoder(self, kind);
                if ([kind isEqualToString:@"accel"]) hook_accel_encoder_class(object_getClass((__bridge id)r));
            }
            LEAVE; return r;
        });
    }
    for (size_t i = 0; i < 3; i++) {
        NSString *kind = [NSString stringWithUTF8String:opaque1k[i]];
        HOOK(c, opaque1[i], ^void *(id self, id desc) {
            ENTER(_n);
            void *r = ((IMP_oo)_o)(self, _s, desc);
            if (outer && r) {
                opaque_encoder(self, kind);
                if ([kind isEqualToString:@"accel"]) hook_accel_encoder_class(object_getClass((__bridge id)r));
            }
            LEAVE; return r;
        });
    }
    HOOK(c, "encodeWaitForEvent:value:", ^void(id self, id ev, uint64_t value) {
        ENTER(_n);
        if (outer && ev) {
            RecCB *st = cb_state(self);
            LOCK; [g_waits addObject:make_wait(ev, value, st)]; UNLOCK;
            emit(@{@"ev": @"wait", @"cb": @(st ? st->cbid : 0), @"event": @(obj_uid(ev)), @"value": @(value)});
        }
        ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, value);
        LEAVE;
    });
    HOOK(c, "encodeSignalEvent:value:", ^void(id self, id ev, uint64_t value) {
        ENTER(_n);
        if (outer && ev) {
            RecCB *st = cb_state(self);
            emit(@{@"ev": @"signal", @"cb": @(st ? st->cbid : 0), @"event": @(obj_uid(ev)), @"value": @(value)});
        }
        ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, value);
        LEAVE;
    });
    HOOK(c, "computeCommandEncoder", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (outer && r) encoder_created((__bridge id)r, self, YES, MTLDispatchTypeSerial);
        LEAVE; return r;
    });
    HOOK(c, "computeCommandEncoderWithDispatchType:", ^void *(id self, NSUInteger t) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, t);
        if (outer && r) encoder_created((__bridge id)r, self, YES, (NSInteger)t);
        LEAVE; return r;
    });
    HOOK(c, "computeCommandEncoderWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        NSInteger t = MTLDispatchTypeSerial;
        @try { t = (NSInteger)[(MTLComputePassDescriptor *)desc dispatchType]; } @catch (NSException *e) {}
        if (outer && r) encoder_created((__bridge id)r, self, YES, t);
        LEAVE; return r;
    });
    HOOK(c, "blitCommandEncoder", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (outer && r) encoder_created((__bridge id)r, self, NO, -1);
        LEAVE; return r;
    });
    HOOK(c, "blitCommandEncoderWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) encoder_created((__bridge id)r, self, NO, -1);
        LEAVE; return r;
    });
    HOOK(c, "waitUntilCompleted", ^void(id self) {
        ENTER(_n);
        if (outer) emit_wait_enter(self, @"completed");
        ((void (*)(id, SEL))_o)(self, _s);
        if (outer) host_saw(self);
        LEAVE;
    });
    HOOK(c, "waitUntilScheduled", ^void(id self) {
        ENTER(_n);
        if (outer) emit_wait_enter(self, @"scheduled");
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    void (^emitPresent)(id) = ^(id cb) {
        unsigned long long ep = atomic_fetch_add_explicit(&g_present_epoch, 1, memory_order_acq_rel) + 1;
        RecCB *s = cb_state(cb);
        emit(@{@"ev": @"present", @"cb": @(s ? s->cbid : 0), @"present_epoch": @(ep)});
    };
    HOOK(c, "presentDrawable:", ^void(id self, id drawable) {
        ENTER(_n);
        if (outer) emitPresent(self);
        ((void (*)(id, SEL, id))_o)(self, _s, drawable);
        LEAVE;
    });
    static const char *const presentTimeSels[] = {"presentDrawable:atTime:", "presentDrawable:afterMinimumDuration:"};
    for (size_t i = 0; i < 2; i++) {
        HOOK(c, presentTimeSels[i], ^void(id self, id drawable, CFTimeInterval t) {
            ENTER(_n);
            if (outer) emitPresent(self);
            ((void (*)(id, SEL, id, CFTimeInterval))_o)(self, _s, drawable, t);
            LEAVE;
        });
    }
    HOOK(c, "status", ^NSInteger(id self) {
        ENTER(_n);
        NSInteger r = ((NSInteger (*)(id, SEL))_o)(self, _s);
        if (outer && r >= (NSInteger)MTLCommandBufferStatusCompleted) host_saw(self);
        LEAVE; return r;
    });
    HOOK(c, "addCompletedHandler:", ^void(id self, MTLCommandBufferHandler block) {
        ENTER(_n);
        MTLCommandBufferHandler pass = block;
        if (outer && !t_ours && block) {
            (void)cb_state(self);
            MTLCommandBufferHandler copy = [block copy];
            pass = ^(id<MTLCommandBuffer> done) {
                atomic_fetch_add(&g_handlers, 1);
                t_depth++;
                host_saw_via(done, @"completed_handler");
                t_depth--;
                atomic_fetch_sub(&g_handlers, 1);
                AS_PROGRAM(copy(done));
            };
        }
        ((void (*)(id, SEL, MTLCommandBufferHandler))_o)(self, _s, pass);
        LEAVE;
    });
    HOOK(c, "useResidencySet:", ^void(id self, id rs) {
        ENTER(_n);
        if (outer && rs) cb_use_rset(self, rs);
        ((void (*)(id, SEL, id))_o)(self, _s, rs);
        LEAVE;
    });
    HOOK(c, "useResidencySets:count:", ^void(id self, const __unsafe_unretained id *rss, NSUInteger n) {
        ENTER(_n);
        if (outer && rss)
            for (NSUInteger i = 0; i < n; i++) if (rss[i]) cb_use_rset(self, rss[i]);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rss, n);
        LEAVE;
    });
    HOOK(c, "enqueue", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecCB *s = cb_state(self);
            pthread_mutex_lock(&g_commit_lock);
            LOCK;
            if (s && !s->enq && !atomic_load(&s->committed)) { s->enq = s->pos = ++g_enqn; [g_enq addObject:s]; }
            UNLOCK;
            emit(@{@"ev": @"enqueue", @"cb": @(s ? s->cbid : 0)});
            ((void (*)(id, SEL))_o)(self, _s);
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL))_o)(self, _s);
        }
        LEAVE;
    });
    HOOK(c, "commit", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecCB *s = cb_state(self);
            if (s) {
                BOOL alreadyCommitted = atomic_load(&s->committed);
                if (!alreadyCommitted) cb_active(s);
                NSMutableArray *priv = [NSMutableArray array];
                if (!alreadyCommitted && g_after_on && g_snap_private) {
                    LOCK;
                    for (NSUInteger i = 0; i < s->afters.count; i++) {
                        if (s->afters[i][4] != [NSNull null]) continue;
                        id<MTLBuffer> b = ((RecWeakBox *)s->afters[i][2])->obj;
                        NSUInteger off = [s->afters[i][3] unsignedLongValue];
                        if (b && b.storageMode == MTLStorageModePrivate && b.length > off &&
                            b.length - off <= g_snap_max)
                            [priv addObject:@[@(i), s->afters[i]]];
                    }
                    UNLOCK;
                }
                if (priv.count) {
                    // Append a read-only blit that copies the private buffers into staging
                    // buffers, so the completion handler can read their final contents.
                    BOOL prev_ours = t_ours;
                    t_ours = YES;
                    id<MTLBlitCommandEncoder> be = [(id<MTLCommandBuffer>)self blitCommandEncoder];
                    if (be) {
                        for (NSArray *ent in priv) {
                            NSUInteger i = [ent[0] unsignedLongValue];
                            NSArray *a = ent[1];
                            id<MTLBuffer> b = ((RecWeakBox *)a[2])->obj;
                            if (!b) continue;
                            NSUInteger off = [a[3] unsignedLongValue];
                            if (b.length <= off) continue;
                            id<MTLBuffer> sb = [b.device newBufferWithLength:b.length - off options:MTLResourceStorageModeShared];
                            if (!sb) continue;          // no memory: this after-snapshot stays null
                            [be copyFromBuffer:b sourceOffset:off toBuffer:sb destinationOffset:0 size:b.length - off];
                            LOCK;
                            if (i < s->afters.count && s->afters[i] == a)
                                s->afters[i] = @[a[0], a[1], a[2], a[3], sb];
                            UNLOCK;
                        }
                        [be endEncoding];
                    }
                    t_ours = prev_ours;
                }
            }
            // Serialize recheck_snapshots (pos assignment & snapshot validation), committed state,
            // commit event, and the real [cb commit] so concurrent threads cannot invert pos or
            // trace order relative to Metal's queue commit order.
            pthread_mutex_lock(&g_commit_lock);
            if (s) {
                recheck_snapshots(s);
                LOCK;
                atomic_store(&s->committed, YES);
                [g_enq removeObject:s];
                UNLOCK;
                if (g_guard) guard_protect_cb(s);
            }
            int gsup = guard_suppress_push();
            emit(@{@"ev": @"commit", @"cb": @(s ? s->cbid : 0)});
            ((void (*)(id, SEL))_o)(self, _s);
            guard_suppress_pop(gsup);
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            int gsup = guard_suppress_push();
            ((void (*)(id, SEL))_o)(self, _s);
            guard_suppress_pop(gsup);
        }
        LEAVE;
    });
}


// --------------------------------------------------------------------------- IO command queues
// An IO command buffer (MTLIOCommandQueue) loads file data into buffers, textures, or raw host
// memory when the system gets to it: destinations stay pending memory (touch / opaque) until
// completion, and the CB is tracked in g_live_cbs with its events (cb/enc/blit/wait/signal/
// enqueue/commit/complete/host_wait) so hazard ordering and buffer lifetime (UAF) see IO work.
static NSInteger io_to_cb_status(NSInteger ios) {
    if (ios == MTLIOStatusError) return (NSInteger)MTLCommandBufferStatusError;
    if (ios == MTLIOStatusComplete || ios == MTLIOStatusCancelled) return (NSInteger)MTLCommandBufferStatusCompleted;
    return (NSInteger)MTLCommandBufferStatusCommitted;
}
static RecCB *io_state_q(id cb, long qid, int unretained) {
    if (!cb) return nil;
    pthread_mutex_lock(&g_cb_init_lock);
    RecCB *s = objc_getAssociatedObject(cb, kState);
    if (s) {
        while (!s->ready) pthread_cond_wait(&g_cb_init_cond, &g_cb_init_lock);
        pthread_mutex_unlock(&g_cb_init_lock);
        return s;
    }
    s = new_cb_state(cb);
    s->qid = qid;
    s->obj = cb;
    s->isIO = YES;
    s->ready = NO;
    LOCK;
    objc_setAssociatedObject(cb, kState, s, OBJC_ASSOCIATION_RETAIN);
    if (g_live_cbs) [g_live_cbs addObject:s];
    UNLOCK;
    pthread_mutex_unlock(&g_cb_init_lock);
    emit(@{@"ev": @"cb", @"cb": @(s->cbid), @"q": @(qid), @"unretained": @(unretained), @"io": @1});
    RecCB *strong = s;
    BOOL prev_ours = t_ours;
    t_ours = YES;
    [(id<MTLIOCommandBuffer>)cb addCompletedHandler:^(id<MTLIOCommandBuffer> done) {
        RecCB *st = strong;
        atomic_fetch_add(&g_handlers, 1);
        t_depth++;
        if (g_guard) guard_unprotect_cb(st->cbid, (int)io_to_cb_status((NSInteger)done.status));
        if (g_events_on) {
            NSMutableDictionary *ev = [NSMutableDictionary dictionaryWithDictionary:error_info(done.error)];
            ev[@"ev"] = @"complete";
            ev[@"cb"] = @(st->cbid);
            ev[@"status"] = @(io_to_cb_status((NSInteger)done.status));
            emit(ev);
        }
        LOCK;
        [st->guardBufs removeAllObjects];
        UNLOCK;
        release_touched(st);
        cb_done(st);
        t_depth--;
        atomic_fetch_sub(&g_handlers, 1);
    }];
    t_ours = prev_ours;
    cb_mark_ready(s);
    return s;
}
static RecCB *io_state(id cb) { return io_state_q(cb, 0, -1); }
static long io_enc_id(RecCB *s) {
    if (!s) return 0;
    LOCK;
    long eid = s->ioEncId;
    if (!eid) {
        eid = ++g_objid;
        s->ioEncId = eid;
        UNLOCK;
        emit(@{@"ev": @"enc", @"enc": @(eid), @"cb": @(s->cbid), @"kind": @"blit", @"concurrent": @NO});
        return eid;
    }
    UNLOCK;
    return eid;
}
static void io_close_enc(RecCB *s) {
    if (!s) return;
    LOCK;
    long eid = s->ioEncId;
    BOOL closeEnc = (eid != 0 && !s->ioEncEnded);
    if (closeEnc) { s->ioEncId = 0; s->ioEncEnded = NO; }
    UNLOCK;
    if (closeEnc) emit(@{@"ev": @"end", @"enc": @(eid)});
}
static void io_host_saw(id cb, NSString *via) {
    RecCB *s = objc_getAssociatedObject(cb, kState);
    if (!s || atomic_load_explicit(&s->hostSaw, memory_order_acquire)) return;
    NSInteger ios = (NSInteger)[(id<MTLIOCommandBuffer>)cb status];
    if (ios != MTLIOStatusComplete && ios != MTLIOStatusCancelled && ios != MTLIOStatusError) return;
    emit_host_wait_once(s, io_to_cb_status(ios), error_info([(id<MTLIOCommandBuffer>)cb error]), via);
}
static void hook_iocb_class(Class c) {
    CLAIM_GUARD(@"io_commandbuffer", c);
    HOOK(c, "loadBuffer:offset:size:sourceHandle:sourceHandleOffset:", ^void(id self, id buf, NSUInteger off, NSUInteger size, id h, NSUInteger hoff) {
        ENTER(_n);
        if (outer && buf) {
            RecCB *st = io_state(self);
            register_buffer(buf);
            touch(st, buf);
            if (g_events_on) {
                long eid = io_enc_id(st);
                emit(@{@"ev": @"blit", @"enc": @(eid), @"cb": @(st->cbid), @"op": @"fill",
                       @"dst": bref(buf), @"dst_off": @(off), @"size": @(size), @"io": @YES});
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, id, NSUInteger))_o)(self, _s, buf, off, size, h, hoff);
        LEAVE;
    });
    HOOK(c, "loadBytes:size:sourceHandle:sourceHandleOffset:", ^void(id self, void *p, NSUInteger size, id h, NSUInteger hoff) {
        ENTER(_n);
        if (outer && p) {
            uintptr_t base = (uintptr_t)p;
            uint64_t end = size <= UINTPTR_MAX - base ? (uint64_t)(base + size) : (uint64_t)UINTPTR_MAX;
            uint64_t r[4] = {0, 0, base, end};
            touch_mem(io_state(self), PEND_RAW_BIT | (uint64_t)base, r);
        }
        ((void (*)(id, SEL, void *, NSUInteger, id, NSUInteger))_o)(self, _s, p, size, h, hoff);
        LEAVE;
    });
    HOOK(c, "loadTexture:slice:level:size:sourceBytesPerRow:sourceBytesPerImage:destinationOrigin:sourceHandle:sourceHandleOffset:",
         ^void(id self, id tex, NSUInteger slice, NSUInteger level, MTLSize size,
               NSUInteger bytesPerRow, NSUInteger bytesPerImage, MTLOrigin origin, id h, NSUInteger hoff) {
        ENTER(_n);
        if (outer && tex) {
            RecCB *st = io_state(self);
            id<MTLTexture> owner = texture_buffer_owner((id<MTLTexture>)tex);
            id<MTLBuffer> bb = nil;
            NSUInteger boff = 0, dstBpr = 0;
            @try {
                if (owner) {
                    bb = owner.buffer;
                    boff = bb ? owner.bufferOffset : 0;
                    dstBpr = bb ? owner.bufferBytesPerRow : 0;
                }
            } @catch (NSException *ex) {}
            if (bb) {
                register_buffer(bb);
                touch(st, bb);
                if (g_events_on) {
                    NSUInteger blen = bb.length;
                    NSUInteger dstOff = boff;
                    NSUInteger nbytes = (blen > boff) ? (blen - boff) : 0;
                    if (dstBpr > 0 && slice == 0 && level == 0 && origin.z == 0) {
                        NSUInteger rows = size.height ?: 1;
                        if (origin.y <= NSUIntegerMax / dstBpr &&
                            boff <= NSUIntegerMax - origin.y * dstBpr &&
                            rows <= NSUIntegerMax / dstBpr) {
                            NSUInteger yoff = boff + origin.y * dstBpr;
                            if (yoff <= blen) {
                                dstOff = yoff;
                                nbytes = MIN(rows * dstBpr, blen - dstOff);
                            }
                        }
                    }
                    long eid = io_enc_id(st);
                    emit(@{@"ev": @"blit", @"enc": @(eid), @"cb": @(st->cbid), @"op": @"fill",
                           @"dst": bref(bb), @"dst_off": @(dstOff), @"size": @(nbytes), @"io": @YES});
                }
            } else {
                LOCK;
                if (st && !st->opaque && !st->released) { st->opaque = YES; g_opaque++; }
                UNLOCK;
                emit(@{@"ev": @"opaque_pass", @"cb": @(st ? st->cbid : 0), @"kind": @"io_texture"});
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, MTLSize, NSUInteger, NSUInteger, MTLOrigin, id, NSUInteger))_o)(
            self, _s, tex, slice, level, size, bytesPerRow, bytesPerImage, origin, h, hoff);
        LEAVE;
    });
    HOOK(c, "copyStatusToBuffer:offset:", ^void(id self, id buf, NSUInteger off) {
        ENTER(_n);
        if (outer && buf) {
            RecCB *st = io_state(self);
            register_buffer(buf);
            touch(st, buf);
            if (g_events_on) {
                long eid = io_enc_id(st);
                emit(@{@"ev": @"blit", @"enc": @(eid), @"cb": @(st->cbid), @"op": @"fill",
                       @"dst": bref(buf), @"dst_off": @(off), @"size": @(sizeof(MTLIOStatus)), @"io": @YES});
            }
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, buf, off);
        LEAVE;
    });
    HOOK(c, "waitForEvent:value:", ^void(id self, id ev, uint64_t value) {
        ENTER(_n);
        if (outer && ev) {
            hook_event_class(object_getClass(ev));
            RecCB *st = io_state(self);
            io_close_enc(st);
            LOCK; [g_waits addObject:make_wait(ev, value, st)]; UNLOCK;
            emit(@{@"ev": @"wait", @"cb": @(st ? st->cbid : 0), @"event": @(obj_uid(ev)), @"value": @(value)});
        }
        ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, value);
        LEAVE;
    });
    HOOK(c, "signalEvent:value:", ^void(id self, id ev, uint64_t value) {
        ENTER(_n);
        if (outer && ev) {
            hook_event_class(object_getClass(ev));
            RecCB *st = io_state(self);
            io_close_enc(st);
            emit(@{@"ev": @"signal", @"cb": @(st ? st->cbid : 0), @"event": @(obj_uid(ev)), @"value": @(value)});
        }
        ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, value);
        LEAVE;
    });
    HOOK(c, "addBarrier", ^void(id self) {
        ENTER(_n);
        if (outer && g_events_on) {
            RecCB *st = objc_getAssociatedObject(self, kState);
            long eid = 0, cbid = 0;
            if (st) {
                LOCK;
                eid = st->ioEncId;
                cbid = st->cbid;
                UNLOCK;
            }
            if (eid) {
                emit(@{@"ev": @"barrier", @"enc": @(eid), @"cb": @(cbid),
                       @"scope": @((NSUInteger)(MTLBarrierScopeBuffers | MTLBarrierScopeTextures))});
            }
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "enqueue", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecCB *st = io_state(self);
            pthread_mutex_lock(&g_commit_lock);
            LOCK;
            if (st && !st->enq && !atomic_load(&st->committed)) { st->enq = st->pos = ++g_enqn; [g_enq addObject:st]; }
            UNLOCK;
            emit(@{@"ev": @"enqueue", @"cb": @(st ? st->cbid : 0)});
            ((void (*)(id, SEL))_o)(self, _s);
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL))_o)(self, _s);
        }
        LEAVE;
    });
    HOOK(c, "commit", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecCB *st = io_state(self);
            if (st && !atomic_load(&st->committed)) cb_active(st);
            pthread_mutex_lock(&g_commit_lock);
            if (st) {
                io_close_enc(st);
                recheck_snapshots(st);
                LOCK;
                atomic_store(&st->committed, YES);
                [g_enq removeObject:st];
                [st->guardBufs removeAllObjects];
                UNLOCK;
                emit(@{@"ev": @"commit", @"cb": @(st->cbid)});
            }
            ((void (*)(id, SEL))_o)(self, _s);
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL))_o)(self, _s);
        }
        LEAVE;
    });
    HOOK(c, "waitUntilCompleted", ^void(id self) {
        ENTER(_n);
        if (outer) emit_wait_enter(self, @"completed");
        ((void (*)(id, SEL))_o)(self, _s);
        if (outer) io_host_saw(self, nil);
        LEAVE;
    });
    HOOK(c, "status", ^NSInteger(id self) {
        ENTER(_n);
        NSInteger r = ((NSInteger (*)(id, SEL))_o)(self, _s);
        if (outer && (r == MTLIOStatusComplete || r == MTLIOStatusCancelled || r == MTLIOStatusError))
            io_host_saw(self, nil);
        LEAVE; return r;
    });
    HOOK(c, "addCompletedHandler:", ^void(id self, MTLIOCommandBufferHandler block) {
        ENTER(_n);
        MTLIOCommandBufferHandler pass = block;
        if (outer && !t_ours && block) {
            (void)io_state(self);
            MTLIOCommandBufferHandler copy = [block copy];
            pass = ^(id<MTLIOCommandBuffer> done) {
                atomic_fetch_add(&g_handlers, 1);
                t_depth++;
                io_host_saw(done, @"completed_handler");
                t_depth--;
                atomic_fetch_sub(&g_handlers, 1);
                AS_PROGRAM(copy(done));
            };
        }
        ((void (*)(id, SEL, MTLIOCommandBufferHandler))_o)(self, _s, pass);
        LEAVE;
    });
}
static long io_queue_id(id q) {
    (void)q;
    // Serial MTLIOCommandQueue has implicit inter-CB barriers not yet modeled in CmdOrder.lean;
    // emit q=0 so cross-CB serial IO ordering stays conservative (never DEFINITE false positives).
    return 0;
}
static void hook_ioqueue_class(Class c) {
    CLAIM_GUARD(@"io_queue", c);
    HOOK(c, "commandBuffer", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (r) hook_iocb_class(object_getClass((__bridge id)r));
        if (r && outer) io_state_q((__bridge id)r, io_queue_id(self), 0);
        LEAVE; return r;
    });
    HOOK(c, "commandBufferWithUnretainedReferences", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (r) hook_iocb_class(object_getClass((__bridge id)r));
        if (r && outer) io_state_q((__bridge id)r, io_queue_id(self), 1);
        LEAVE; return r;
    });
}

// --------------------------------------------------------------------------- indirect command buffers
// MTLIndirectCommandBuffer commands are encoded on the CPU through MTLIndirectComputeCommand
// objects (tinygrad's MetalGraph / TinyJit, tinygrad master for every launch) and run later by
// executeCommandsInBuffer:withRange: on a compute encoder. The setters are recorded per
// (ICB, command index); at execute time every command in the range that has a dispatch emits a
// dispatch record exactly like a direct one (snapshots taken then, i.e. at encode time of the
// execute). Commands encoded by the GPU (indirect command encoding in a kernel) are not seen:
// executing a command we never saw is reported as unsupported.
@interface RecICmd : NSObject {
@public
    __weak id owner;
    id pso;
    __weak id bufs[MAXB];      // weak: the recorder must not keep a freed buffer alive
    uint64_t buf_uids[MAXB];   // recorded buffer uid so executeCommandsInBuffer: knows it even after dealloc
    NSUInteger offs[MAXB];
    NSUInteger strides[MAXB];
    NSUInteger tgmem[MAXB];
    BOOL tgset[MAXB];
    int kind;                 // 0 none, 1 threadgroups, 2 threads
    MTLSize grid, tpt;
    BOOL barrier;
    BOOL stageIn;
    NSUInteger index;
}
@end
@implementation RecICmd
@end
@interface RecICB : NSObject {
@public
    NSMutableDictionary *cmds;   // NSNumber(index) -> RecICmd
    NSMutableIndexSet *gpuChanged;   // commands a blit reset, copied over or optimized
    NSUInteger commandTypes;
    BOOL inheritPSO, inheritBuffers;
    NSUInteger maxKernelBufferBindCount;
    NSUInteger maxKernelTgmemBindCount;
    BOOL supportRayTracing;
    NSUInteger options;
    uint64_t gpuResourceID;
    BOOL untracked;
    long regGen;
    NSUInteger maxCount;
    uint64_t gen;             // incremented on every CPU/GPU mutation to detect post-encode edits
    BOOL gpuWritten;          // YES once a recorded compute dispatch wrote/targeted this ICB
    BOOL postWriteBlit;       // YES if a partial reset or copy blit hit this ICB after a GPU write
    BOOL hasIcbCopy;          // YES if copyIndirectCommandBuffer targeted this ICB
    NSMutableArray *producerSeqs; // @[@(cbid), @(seq)] of producer dispatches that wrote this ICB
}
@end
@implementation RecICB
@end
static RecICB *icb_state(id icb);
static const void *kICmd = &kICmd;   // on an MTLIndirectComputeCommand object: RecICmd

// Live gpuResourceID._impl -> weak object registries for ICBs and ComputePipelineStates,
// plus reflection slot cache and MTLArgumentEncoder write tracking.
static NSMutableDictionary *g_icbreg;
static NSMutableDictionary *g_psoreg;
static const void *kResIdTag = &kResIdTag;
static const void *kPsoResSlots = &kPsoResSlots;
static const void *kArgBufMeta = &kArgBufMeta;
static const void *kArgEncState = &kArgEncState;

@interface RecWeakObj : NSObject { @public __weak id obj; BOOL dead; } @end
@implementation RecWeakObj
@end

@interface RecResIdTag : NSObject { @public uint64_t rid; BOOL isPso; RecWeakObj *box; } @end
@implementation RecResIdTag
- (void)dealloc {
    LOCK;
    if (box) box->dead = YES;
    NSMutableDictionary *reg = isPso ? g_psoreg : g_icbreg;
    if (reg && rid && reg[@(rid)] == box) [reg removeObjectForKey:@(rid)];
    UNLOCK;
}
@end

@interface RecArgEnc : NSObject { @public __weak id<MTLBuffer> buf; NSUInteger off; NSMutableDictionary *slotOffs; } @end
@implementation RecArgEnc
@end

static void register_res_id(id obj, uint64_t rid, BOOL isPso) {
    if (!obj || !rid) return;
    LOCK;
    NSMutableDictionary *reg = isPso ? g_psoreg : g_icbreg;
    if (!reg) {
        reg = [NSMutableDictionary new];
        if (isPso) g_psoreg = reg;
        else g_icbreg = reg;
    }
    RecResIdTag *existing = objc_getAssociatedObject(obj, kResIdTag);
    if (existing && existing->rid == rid && existing->isPso == isPso && reg[@(rid)] == existing->box) {
        UNLOCK;
        return;
    }
    RecWeakObj *box = [RecWeakObj new];
    box->obj = obj;
    RecResIdTag *tag = [RecResIdTag new];
    tag->rid = rid;
    tag->isPso = isPso;
    tag->box = box;
    reg[@(rid)] = box;
    objc_setAssociatedObject(obj, kResIdTag, tag, OBJC_ASSOCIATION_RETAIN);
    UNLOCK;
}

static void register_pso_rid(id pso) {
    if (!pso) return;
    uint64_t rid = 0;
    @try {
        if ([pso respondsToSelector:@selector(gpuResourceID)]) {
            rid = [(id<MTLComputePipelineState>)pso gpuResourceID]._impl;
        }
    } @catch (NSException *ex) {}
    if (rid) register_res_id(pso, rid, YES);
}

static id lookup_icb_rid(uint64_t rid) {
    if (!rid) return nil;
    id found = nil;
    LOCK;
    RecWeakObj *box = g_icbreg[@(rid)];
    if (box && !box->dead) found = box->obj;
    UNLOCK;
    return found;
}

static id lookup_pso_rid(uint64_t rid) {
    if (!rid) return nil;
    id found = nil;
    LOCK;
    RecWeakObj *box = g_psoreg[@(rid)];
    if (box && !box->dead) found = box->obj;
    UNLOCK;
    return found;
}

static NSUInteger struct_estimated_size(MTLStructType *st) {
    NSUInteger sz = 0;
    for (MTLStructMember *m in st.members) if (m.offset + 8 > sz) sz = m.offset + 8;
    return sz;
}
static void walk_struct_res_slots(MTLStructType *st, NSUInteger baseOff, NSUInteger bufIdx, int depth, NSMutableArray *out);
static void walk_array_res_slots(MTLArrayType *at, NSUInteger off, NSUInteger bufIdx, int depth, NSMutableArray *out) {
    if (!at || depth > 8) return;
    NSUInteger cnt = MIN(at.arrayLength, (NSUInteger)64), stride = at.stride;
    MTLDataType et = at.elementType;
    if (et == MTLDataTypeIndirectCommandBuffer || et == MTLDataTypeComputePipeline) {
        if (!stride) stride = 8;
        NSString *kind = et == MTLDataTypeIndirectCommandBuffer ? @"icb" : @"pso";
        for (NSUInteger k = 0; k < cnt; k++) [out addObject:@{@"buf": @(bufIdx), @"off": @(off + k * stride), @"kind": kind}];
    } else if (et == MTLDataTypeStruct) {
        MTLStructType *est = [at elementStructType];
        if (!stride) {
            NSUInteger argStride = [at respondsToSelector:@selector(argumentIndexStride)] ? at.argumentIndexStride : 0;
            stride = argStride ? argStride * 8 : struct_estimated_size(est);
        }
        if (stride) for (NSUInteger k = 0; k < cnt; k++) walk_struct_res_slots(est, off + k * stride, bufIdx, depth + 1, out);
    } else if (et == MTLDataTypeArray) {
        MTLArrayType *eat = [at elementArrayType];
        if (!stride && eat) stride = (eat.stride ?: 8) * eat.arrayLength;
        if (stride) for (NSUInteger k = 0; k < cnt; k++) walk_array_res_slots(eat, off + k * stride, bufIdx, depth + 1, out);
    }
}

static void walk_struct_res_slots(MTLStructType *st, NSUInteger baseOff, NSUInteger bufIdx,
                                  int depth, NSMutableArray *out) {
    if (!st || depth > 8) return;
    for (MTLStructMember *m in st.members) {
        NSUInteger off = baseOff + m.offset;
        MTLDataType dt = m.dataType;
        if (dt == MTLDataTypeIndirectCommandBuffer) {
            [out addObject:@{@"buf": @(bufIdx), @"off": @(off), @"kind": @"icb"}];
        } else if (dt == MTLDataTypeComputePipeline) {
            [out addObject:@{@"buf": @(bufIdx), @"off": @(off), @"kind": @"pso"}];
        } else if (dt == MTLDataTypeStruct) {
            walk_struct_res_slots([m structType], off, bufIdx, depth + 1, out);
        } else if (dt == MTLDataTypeArray) {
            walk_array_res_slots([m arrayType], off, bufIdx, depth + 1, out);
        }
    }
}

static NSArray *extract_pso_res_slots(MTLComputePipelineReflection *refl) {
    if (!refl) return @[];
    NSMutableArray *out = [NSMutableArray array];
    @try {
        if ([refl respondsToSelector:@selector(bindings)]) {
            for (id<MTLBinding> b in refl.bindings) {
                if (b.type == MTLBindingTypeBuffer) {
                    id<MTLBufferBinding> bb = (id<MTLBufferBinding>)b;
                    if (bb.bufferStructType) {
                        walk_struct_res_slots(bb.bufferStructType, 0, b.index, 0, out);
                    }
                }
            }
        }
    } @catch (NSException *ex) {}
    return out;
}

static void pso_capture_res_slots(id pso, id fn, MTLComputePipelineDescriptor *desc,
                                  MTLComputePipelineReflection *refl) {
    if (!pso) return;
    if (refl) {
        NSArray *slots = extract_pso_res_slots(refl);
        LOCK; objc_setAssociatedObject(pso, kPsoResSlots, slots, OBJC_ASSOCIATION_RETAIN); UNLOCK;
        return;
    }
    LOCK;
    NSArray *existing = objc_getAssociatedObject(pso, kPsoResSlots);
    UNLOCK;
    if (existing != nil) return;
    NSDictionary *prov = get_prov(pso);
    NSString *src = [prov[@"source"] isKindOfClass:[NSString class]] ? prov[@"source"] : nil;
    BOOL needQuery = NO;
    if (src) {
        needQuery = ([src rangeOfString:@"command_buffer"].location != NSNotFound ||
                     [src rangeOfString:@"compute_pipeline_state"].location != NSNotFound);
    } else if (fn) {
        // Compiled metallib without inline source: query cached pipeline reflection (microseconds).
        needQuery = YES;
    }
    if (!needQuery || !fn) {
        if (fn && !needQuery) {
            LOCK; objc_setAssociatedObject(pso, kPsoResSlots, @[], OBJC_ASSOCIATION_RETAIN); UNLOCK;
        }
        return;
    }
    MTLComputePipelineReflection *localRefl = nil;
    BOOL prev_ours = t_ours;
    t_depth++;
    t_ours = YES;
    @try {
        id<MTLDevice> dev = [(id<MTLComputePipelineState>)pso device];
        NSError *localErr = nil;
        if (dev) {
            if (desc) {
                MTLComputePipelineDescriptor *dc = [desc copy];
                (void)[dev newComputePipelineStateWithDescriptor:dc
                                                         options:MTLPipelineOptionBindingInfo
                                                      reflection:&localRefl
                                                           error:&localErr];
            } else {
                (void)[dev newComputePipelineStateWithFunction:fn
                                                       options:MTLPipelineOptionBindingInfo
                                                    reflection:&localRefl
                                                         error:&localErr];
            }
        }
    } @catch (NSException *ex) {}
    t_ours = prev_ours;
    t_depth--;
    if (localRefl) {
        NSArray *slots = extract_pso_res_slots(localRefl);
        LOCK; objc_setAssociatedObject(pso, kPsoResSlots, slots, OBJC_ASSOCIATION_RETAIN); UNLOCK;
    } else if (desc) {
        LOCK; objc_setAssociatedObject(pso, kPsoResSlots, @[], OBJC_ASSOCIATION_RETAIN); UNLOCK;
    }
}

static void argbuf_record_write(RecArgEnc *st, NSUInteger idx, id<MTLBuffer> buf, NSUInteger baseOff,
                                NSData *before, NSUInteger encLen, id obj, BOOL isPso) {
    if (!buf || !obj || !before || !encLen || !cpu_visible(buf)) return;
    NSUInteger blen = buf.length;
    if (baseOff >= blen) return;
    NSUInteger avail = MIN(encLen, blen - baseOff);
    if (avail < 8 || before.length < avail) return;
    uint64_t rid = 0;
    @try {
        if (isPso && [obj respondsToSelector:@selector(gpuResourceID)])
            rid = [(id<MTLComputePipelineState>)obj gpuResourceID]._impl;
        else if (!isPso && [obj respondsToSelector:@selector(gpuResourceID)])
            rid = [(id<MTLIndirectCommandBuffer>)obj gpuResourceID]._impl;
    } @catch (NSException *ex) {}
    if (!rid) return;
    int gsup = guard_suppress_push();
    const uint8_t *afterP = (const uint8_t *)buf.contents + baseOff;
    const uint8_t *beforeP = (const uint8_t *)before.bytes;
    NSUInteger matchOff = NSUIntegerMax;
    NSUInteger changedCount = 0;
    for (NSUInteger o = 0; o + 8 <= avail; o += 8) {
        uint64_t v0 = 0, v1 = 0;
        memcpy(&v0, beforeP + o, 8);
        memcpy(&v1, afterP + o, 8);
        if (v0 != v1 && v1 == rid) {
            matchOff = o;
            changedCount++;
        }
    }
    if (changedCount == 0) {
        NSNumber *cached = nil;
        if (st) { LOCK; cached = st->slotOffs[@(idx)]; UNLOCK; }
        uint64_t v1 = 0;
        if (cached && cached.unsignedIntegerValue + 8 <= avail &&
            (memcpy(&v1, afterP + cached.unsignedIntegerValue, 8), v1 == rid)) {
            matchOff = cached.unsignedIntegerValue; changedCount = 1;
        } else {
            NSUInteger sameOff = NSUIntegerMax, sameCnt = 0;
            for (NSUInteger o = 0; o + 8 <= avail; o += 8) {
                memcpy(&v1, afterP + o, 8);
                if (v1 == rid) { sameOff = o; sameCnt++; }
            }
            if (sameCnt == 1) { matchOff = sameOff; changedCount = 1; }
        }
    }
    guard_suppress_pop(gsup);
    if (changedCount != 1) return;
    RecWeakObj *box = [RecWeakObj new];
    box->obj = obj;
    NSDictionary *entry = @{@"kind": isPso ? @"pso" : @"icb", @"rid": @(rid), @"box": box};
    LOCK;
    if (st) {
        if (!st->slotOffs) st->slotOffs = [NSMutableDictionary dictionary];
        st->slotOffs[@(idx)] = @(matchOff);
    }
    NSMutableDictionary *meta = objc_getAssociatedObject(buf, kArgBufMeta);
    if (!meta) {
        meta = [NSMutableDictionary dictionary];
        objc_setAssociatedObject(buf, kArgBufMeta, meta, OBJC_ASSOCIATION_RETAIN);
    }
    meta[@(baseOff + matchOff)] = entry;
    UNLOCK;
}

static void hook_fn_class(Class c) {
    CLAIM_GUARD(@"function", c);
    HOOK(c, "newArgumentEncoderWithBufferIndex:", ^void *(id self, NSUInteger idx) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, idx);
        if (r) hook_argenc_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newArgumentEncoderWithBufferIndex:reflection:", ^void *(id self, NSUInteger idx, void *refl) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, void *))_o)(self, _s, idx, refl);
        if (r) hook_argenc_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
}

static RecArgEnc *argenc_state_locked(id self, BOOL create) {
    RecArgEnc *st = objc_getAssociatedObject(self, kArgEncState);
    if (!st && create) {
        st = [RecArgEnc new];
        objc_setAssociatedObject(self, kArgEncState, st, OBJC_ASSOCIATION_RETAIN);
    }
    return st;
}

static void argenc_emit_slot(id self, NSString *kind, id target, NSUInteger slot, NSUInteger offset) {
    if (!g_events_on) return;
    id<MTLBuffer> ab = nil;
    LOCK;
    RecArgEnc *st = objc_getAssociatedObject(self, kArgEncState);
    if (st) ab = st->buf;
    UNLOCK;
    long ab_uid = 0;
    if (ab) {
        register_buffer(ab);
        RecBufTag *abt = objc_getAssociatedObject(ab, kTag);
        ab_uid = abt ? abt->uid : obj_uid(ab);
    }
    long tgt_uid = 0;
    if (target) {
        if ([target conformsToProtocol:@protocol(MTLBuffer)]) {
            register_buffer(target);
            RecBufTag *tt = objc_getAssociatedObject(target, kTag);
            tgt_uid = tt ? tt->uid : obj_uid(target);
        } else {
            tgt_uid = obj_uid(target);
        }
    }
    emit(@{
        @"ev": @"argbuf_slot",
        @"argbuf_uid": @(ab_uid),
        @"slot": @(slot),
        @"kind": kind,
        @"target_uid": @(tgt_uid),
        @"offset": @(offset),
    });
}

static NSData *argenc_snap_before(id self, RecArgEnc **outSt, id<MTLBuffer> *outBuf,
                                  NSUInteger *outOff, NSUInteger *outLen) {
    id<MTLBuffer> ab = nil; NSUInteger baseOff = 0, elen = 0;
    LOCK;
    RecArgEnc *st = objc_getAssociatedObject(self, kArgEncState);
    if (st) { ab = st->buf; baseOff = st->off; }
    UNLOCK;
    @try { elen = [(id<MTLArgumentEncoder>)self encodedLength]; } @catch (NSException *ex) {}
    if (outSt) *outSt = st; if (outBuf) *outBuf = ab; if (outOff) *outOff = baseOff; if (outLen) *outLen = elen;
    if (!ab || !elen || elen > 4096 || !cpu_visible(ab) || baseOff >= ab.length) return nil;
    int gsup = guard_suppress_push();
    NSData *before = [NSData dataWithBytes:(const uint8_t *)ab.contents + baseOff length:MIN(elen, ab.length - baseOff)];
    guard_suppress_pop(gsup);
    return before;
}

static void hook_argenc_class(Class c) {
    CLAIM_GUARD(@"argenc", c);
    HOOK(c, "setArgumentBuffer:offset:", ^void(id self, id<MTLBuffer> buf, NSUInteger off) {
        ENTER(_n);
        if (outer) { LOCK; RecArgEnc *st = argenc_state_locked(self, YES); st->buf = buf; st->off = off; UNLOCK; }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, buf, off);
        LEAVE;
    });
    HOOK(c, "setArgumentBuffer:startOffset:arrayElement:", ^void(id self, id<MTLBuffer> buf, NSUInteger off, NSUInteger elem) {
        ENTER(_n);
        if (outer) {
            NSUInteger elen = 0;
            @try { elen = [(id<MTLArgumentEncoder>)self encodedLength]; } @catch (NSException *ex) {}
            BOOL ok = (elen == 0 || elem <= NSUIntegerMax / elen);
            NSUInteger mul = ok ? elem * elen : 0;
            ok = ok && (off <= NSUIntegerMax - mul);
            LOCK; RecArgEnc *st = argenc_state_locked(self, YES); st->buf = ok ? buf : nil; st->off = ok ? off + mul : 0; UNLOCK;
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, elem);
        LEAVE;
    });
    static const struct { const char *one, *rng; BOOL isPso; } resHooks[] = {
        {"setIndirectCommandBuffer:atIndex:", "setIndirectCommandBuffers:withRange:", NO},
        {"setComputePipelineState:atIndex:", "setComputePipelineStates:withRange:", YES},
    };
    for (size_t k = 0; k < 2; k++) {
        BOOL isPso = resHooks[k].isPso;
        HOOK(c, resHooks[k].one, ^void(id self, id obj, NSUInteger idx) {
            ENTER(_n);
            RecArgEnc *st = nil; id<MTLBuffer> ab = nil; NSUInteger baseOff = 0, elen = 0;
            NSData *before = (outer && obj) ? argenc_snap_before(self, &st, &ab, &baseOff, &elen) : nil;
            ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, obj, idx);
            if (outer && obj && ab && before) argbuf_record_write(st, idx, ab, baseOff, before, elen, obj, isPso);
            LEAVE;
        });
        HOOK(c, resHooks[k].rng, ^void(id self, const __unsafe_unretained id *objs, NSRange rg) {
            ENTER(_n);
            BOOL track = outer && objs && rg.length && rg.location <= NSUIntegerMax - rg.length;
            RecArgEnc *st = nil; id<MTLBuffer> ab = nil; NSUInteger baseOff = 0, elen = 0;
            NSData *before = track ? argenc_snap_before(self, &st, &ab, &baseOff, &elen) : nil;
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, objs, rg);
            if (ab && before)
                for (NSUInteger i = 0; i < rg.length; i++)
                    if (objs[i]) argbuf_record_write(st, rg.location + i, ab, baseOff, before, elen, objs[i], isPso);
            LEAVE;
        });
    }
    HOOK(c, "setBuffer:offset:atIndex:", ^void(id self, id<MTLBuffer> buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        if (outer) argenc_emit_slot(self, @"buffer", buf, idx, off);
        LEAVE;
    });
    HOOK(c, "setBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *offs, NSRange rg) {
        ENTER(_n);
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, offs, rg);
        if (outer && rg.length && rg.location <= NSUIntegerMax - rg.length)
            for (NSUInteger i = 0; i < rg.length; i++)
                argenc_emit_slot(self, @"buffer", bs ? bs[i] : nil, rg.location + i, offs ? offs[i] : 0);
        LEAVE;
    });
    static const struct { const char *one, *rng; const char *kind; } slotHooks[] = {
        {"setTexture:atIndex:", "setTextures:withRange:", "texture"},
        {"setSamplerState:atIndex:", "setSamplerStates:withRange:", "sampler"},
        {"setAccelerationStructure:atIndex:", NULL, "acceleration_structure"},
    };
    for (size_t k = 0; k < 3; k++) {
        NSString *kind = @(slotHooks[k].kind);
        HOOK(c, slotHooks[k].one, ^void(id self, id obj, NSUInteger idx) {
            ENTER(_n);
            ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, obj, idx);
            if (outer) argenc_emit_slot(self, kind, obj, idx, 0);
            LEAVE;
        });
        if (slotHooks[k].rng) {
            HOOK(c, slotHooks[k].rng, ^void(id self, const __unsafe_unretained id *objs, NSRange rg) {
                ENTER(_n);
                ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, objs, rg);
                if (outer && rg.length && rg.location <= NSUIntegerMax - rg.length)
                    for (NSUInteger i = 0; i < rg.length; i++)
                        argenc_emit_slot(self, kind, objs ? objs[i] : nil, rg.location + i, 0);
                LEAVE;
            });
        }
    }
}

static NSDictionary *icb_desc_dict(RecICB *s) {
    if (!s) return @{};
    LOCK;
    NSDictionary *d = @{
        @"command_types": @(s->commandTypes),
        @"inherit_buffers": @(s->inheritBuffers),
        @"inherit_pipeline_state": @(s->inheritPSO),
        @"max_kernel_buffer_bind_count": @(s->maxKernelBufferBindCount),
        @"max_kernel_tgmem_bind_count": @(s->maxKernelTgmemBindCount),
        @"support_ray_tracing": @(s->supportRayTracing),
        @"max_count": @(s->maxCount),
        @"options": @(s->options),
    };
    UNLOCK;
    return d;
}

static NSDictionary *pso_spec_dict(id pso) {
    if (!pso) return nil;
    NSDictionary *prov = get_prov(pso);
    if (!prov) return nil;
    NSMutableDictionary *d = [NSMutableDictionary dictionary];
    d[@"kernel"] = prov[@"kernel"] ?: @"<unknown>";
    d[@"library_kind"] = prov[@"library_kind"] ?: @"unknown";
    if (prov[@"library_path"]) d[@"library_path"] = prov[@"library_path"];
    put_source(d, prov[@"source"]);
    if (prov[@"compile_options"]) d[@"compile_options"] = prov[@"compile_options"];
    if (prov[@"function_constants"]) d[@"function_constants"] = prov[@"function_constants"];
    for (NSString *k in @[@"caller_image", @"loader_image", @"linked_libraries", @"linked_blob",
                          @"linked_functions", @"linked_groups", @"binary_archives",
                          @"preloaded_libraries", @"pipeline_options", @"note"]) {
        if (prov[k]) d[k] = prov[k];
    }
    ensure_linked_blob(pso, prov, d);
    return d;
}

static void icb_mark_gpu_written(id icb, RecCB *cb, long seq) {
    RecICB *s = icb_state(icb);
    if (!s) return;
    long cbid = cb ? cb->cbid : 0;
    LOCK;
    s->gpuWritten = YES;
    s->gen++;
    if (!s->producerSeqs) s->producerSeqs = [NSMutableArray array];
    NSArray *entry = @[@(cbid), @(seq)];
    if (![s->producerSeqs containsObject:entry]) [s->producerSeqs addObject:entry];
    UNLOCK;
}

static __thread __unsafe_unretained RecICB *t_icb_exec;

static void collect_icb_pso_fixups(RecEnc *e, RecCB *cb, long seq, NSArray *bound,
                                   NSDictionary *boundRaw, NSDictionary *resRaw,
                                   NSMutableDictionary *d, BOOL *anyIcbOut) {
    NSMutableArray *icbFix = [NSMutableArray array];
    NSMutableArray *psoFix = [NSMutableArray array];
    NSMutableDictionary *icbPipes = [NSMutableDictionary dictionary];
    NSMutableArray *icbRes = [NSMutableArray array];
    NSMutableSet *seenKeys = [NSMutableSet set];
    NSMutableSet *writtenIcbs = [NSMutableSet set];

    // 1) Typed reflection slots on e->pso (works for Metal 3 raw structs & MTLArgumentEncoder)
    NSArray *slots = nil;
    if (e->pso) {
        LOCK; slots = objc_getAssociatedObject(e->pso, kPsoResSlots); UNLOCK;
    }
    for (NSDictionary *sl in slots) {
        NSUInteger idx = [sl[@"buf"] unsignedIntegerValue];
        NSUInteger off = [sl[@"off"] unsignedIntegerValue];
        NSString *kind = sl[@"kind"];
        if (idx >= MAXB) continue;
        NSData *raw = e->bytes[idx] ?: boundRaw[@(idx)];
        NSString *where = e->bytes[idx] ? @"bytes" : @"buffer";
        if (!raw || off + 8 > raw.length) continue;
        uint64_t rid = 0;
        memcpy(&rid, (const uint8_t *)raw.bytes + off, 8);
        if (!rid) continue;
        NSString *dk = [NSString stringWithFormat:@"%@:%lu:%lu:%@", where, (unsigned long)idx, (unsigned long)off, kind];
        if ([seenKeys containsObject:dk]) continue;
        if ([kind isEqualToString:@"icb"]) {
            id icb = lookup_icb_rid(rid);
            RecICB *is = icb ? icb_state(icb) : nil;
            if (icb && is) {
                [seenKeys addObject:dk];
                [icbFix addObject:@{@"in": where, @"index": @(idx), @"offset": @(off),
                                    @"icb": buf_id(icb), @"descriptor": icb_desc_dict(is)}];
                [writtenIcbs addObject:icb];
            }
        } else if ([kind isEqualToString:@"pso"]) {
            id tpso = lookup_pso_rid(rid);
            if (tpso) {
                NSString *pid = buf_id(tpso);
                NSDictionary *spec = pso_spec_dict(tpso);
                if (spec) {
                    [seenKeys addObject:dk];
                    [psoFix addObject:@{@"in": where, @"index": @(idx), @"offset": @(off), @"pso": pid}];
                    icbPipes[pid] = spec;
                }
            }
        }
    }

    // 2) MTLArgumentEncoder writes recorded on bound & resource buffers (verified against snapshot bytes)
    for (NSArray *a in bound) {
        NSInteger bidx = [a[0] integerValue];
        id<MTLBuffer> b = a[1];
        NSUInteger boff = [a[2] unsignedIntegerValue];
        if (!b) continue;
        NSDictionary *meta = nil;
        LOCK;
        NSDictionary *m = objc_getAssociatedObject(b, kArgBufMeta);
        if (m.count) meta = [m copy];
        UNLOCK;
        if (!meta.count) continue;
        NSString *bid = buf_id(b);
        NSData *raw = bidx >= 0 ? boundRaw[@(bidx)] : resRaw[bid];
        if (!raw.length) continue;
        for (NSNumber *absOffNum in meta) {
            NSUInteger absOff = absOffNum.unsignedIntegerValue;
            if (absOff < boff) continue;
            NSUInteger relOff = absOff - boff;
            if (relOff + 8 > raw.length) continue;
            NSDictionary *ent = meta[absOffNum];
            uint64_t expectedRid = [ent[@"rid"] unsignedLongLongValue];
            uint64_t curVal = 0;
            memcpy(&curVal, (const uint8_t *)raw.bytes + relOff, 8);
            if (curVal != expectedRid || !expectedRid) continue;
            RecWeakObj *box = ent[@"box"];
            id obj = (box && !box->dead) ? box->obj : nil;
            if (!obj) continue;
            NSString *kind = ent[@"kind"];
            NSString *where = bidx >= 0 ? @"buffer" : @"resource";
            NSString *dk = bidx >= 0
                ? [NSString stringWithFormat:@"buffer:%ld:%lu:%@", (long)bidx, (unsigned long)relOff, kind]
                : [NSString stringWithFormat:@"resource:%@:%lu:%@", bid, (unsigned long)relOff, kind];
            if ([seenKeys containsObject:dk]) continue;
            if ([kind isEqualToString:@"icb"]) {
                RecICB *is = icb_state(obj);
                if (!is) continue;
                [seenKeys addObject:dk];
                NSMutableDictionary *fx = [@{@"in": where, @"offset": @(relOff),
                                             @"icb": buf_id(obj), @"descriptor": icb_desc_dict(is)} mutableCopy];
                if (bidx >= 0) fx[@"index"] = @(bidx);
                else fx[@"buffer"] = bid;
                [icbFix addObject:fx];
                [writtenIcbs addObject:obj];
            } else if ([kind isEqualToString:@"pso"]) {
                NSString *pid = buf_id(obj);
                NSDictionary *spec = pso_spec_dict(obj);
                if (!spec) continue;
                [seenKeys addObject:dk];
                NSMutableDictionary *fx = [@{@"in": where, @"offset": @(relOff), @"pso": pid} mutableCopy];
                if (bidx >= 0) fx[@"index"] = @(bidx);
                else fx[@"buffer"] = bid;
                [psoFix addObject:fx];
                icbPipes[pid] = spec;
            }
        }
    }

    // 3) ICB resources explicitly made resident on this encoder (useResource:)
    NSMutableSet *seenIcbRes = [NSMutableSet set];
    for (id r in e->used) {
        if (![r conformsToProtocol:@protocol(MTLIndirectCommandBuffer)]) continue;
        NSString *iid = buf_id(r);
        if ([seenIcbRes containsObject:iid]) continue;
        [seenIcbRes addObject:iid];
        RecICB *is = icb_state(r);
        NSUInteger usage = [e->usedUsage[iid] unsignedIntegerValue];
        [icbRes addObject:@{@"icb": iid, @"usage": @(usage), @"descriptor": icb_desc_dict(is)}];
        if (is != t_icb_exec && ((usage & MTLResourceUsageWrite) != 0 || [writtenIcbs containsObject:r])) {
            [writtenIcbs addObject:r];
        }
    }
    for (id icb in writtenIcbs) {
        icb_mark_gpu_written(icb, cb, seq);
    }

    if (icbFix.count) d[@"icb_fixups"] = icbFix;
    if (psoFix.count) d[@"pso_fixups"] = psoFix;
    if (icbPipes.count) d[@"icb_pipelines"] = icbPipes;
    if (icbRes.count) d[@"icb_resources"] = icbRes;
    if (anyIcbOut) *anyIcbOut = (icbFix.count || psoFix.count || icbRes.count);
}

static void hook_icb_class(Class c);
static void hook_icmd_class(Class c);

static RecICB *icb_state(id icb) { return icb ? objc_getAssociatedObject(icb, kState) : nil; }
static void icb_created(id icb, MTLIndirectCommandBufferDescriptor *desc, NSUInteger n, NSUInteger opt) {
    if (!icb) return;
    RecICB *s = [RecICB new];
    s->cmds = [NSMutableDictionary dictionary];
    s->gpuChanged = [NSMutableIndexSet indexSet];
    s->regGen = -1;
    @try {
        s->commandTypes = desc.commandTypes;
        s->inheritPSO = desc.inheritPipelineState;
        s->inheritBuffers = desc.inheritBuffers;
        s->maxKernelBufferBindCount = desc.maxKernelBufferBindCount;
        if ([desc respondsToSelector:@selector(maxKernelThreadgroupMemoryBindCount)])
            s->maxKernelTgmemBindCount = desc.maxKernelThreadgroupMemoryBindCount;
        if ([desc respondsToSelector:@selector(supportRayTracing)])
            s->supportRayTracing = desc.supportRayTracing;
        s->options = opt;
        if ([icb respondsToSelector:@selector(gpuResourceID)])
            s->gpuResourceID = [(id<MTLIndirectCommandBuffer>)icb gpuResourceID]._impl;
        NSInteger hz = [icb respondsToSelector:@selector(hazardTrackingMode)]
            ? (NSInteger)[(id<MTLResource>)icb hazardTrackingMode] : -1;
        s->untracked = (hz == MTLHazardTrackingModeUntracked) ||
            ((opt & MTLResourceHazardTrackingModeUntracked) == MTLResourceHazardTrackingModeUntracked);
    } @catch (NSException *ex) {}
    s->maxCount = n;
    objc_setAssociatedObject(icb, kState, s, OBJC_ASSOCIATION_RETAIN);
    if (s->gpuResourceID) register_res_id(icb, s->gpuResourceID, NO);
    hook_icb_class(object_getClass(icb));
}
static NSArray *icb_ref(id icb) {
    if (!icb) return @[[NSNull null], @0];
    uint64_t uid = obj_uid(icb);
    NSString *bid = buf_id(icb);
    if (g_events_on) {
        RecICB *s = icb_state(icb);
        if (s) {
            LOCK;
            long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
            if (s->regGen < gen) {
                s->regGen = gen;
                emit(@{@"ev": @"buffer", @"uid": @(uid), @"buf": bid, @"len": @(s->maxCount),
                       @"storage": @0, @"hazard": s->untracked ? @"untracked" : @"tracked",
                       @"heap": @NO, @"icb": @YES});
            }
            UNLOCK;
        }
    }
    return @[bid, @(uid)];
}
static void emit_indirect_read(id enc, NSString *op, id<MTLBuffer> ib, NSUInteger off, NSUInteger sz) {
    if (!g_events_on || !ib || !sz) return;
    RecEnc *e = enc_state(enc);
    if (!e) return;
    register_buffer(ib);
    emit(@{@"ev": @"indirect_read", @"op": op, @"enc": @(e->eid),
           @"cb": @(e->cb ? e->cb->cbid : 0),
           @"src": bref(ib), @"src_off": @(off), @"size": @(sz)});
}
static void emit_icb_exec_read(id enc, id icb, NSUInteger loc, NSUInteger len) {
    if (!g_events_on || !icb || !len) return;
    RecEnc *e = enc_state(enc);
    if (!e) return;
    emit(@{@"ev": @"indirect_read", @"op": @"icb_exec", @"enc": @(e->eid),
           @"cb": @(e->cb ? e->cb->cbid : 0),
           @"src": icb_ref(icb), @"src_off": @(loc), @"size": @(len)});
}
static uint64_t icb_current_gen(id icb) {
    RecICB *s = icb_state(icb);
    if (!s) return 0;
    LOCK; uint64_t g = s->gen; UNLOCK;
    return g;
}
static void icmd_bump_locked(RecICmd *c) {
    if (!c) return;
    RecICB *s = (RecICB *)c->owner;
    if (s) s->gen++;
}
static RecICmd *icmd_for(RecICB *s, NSUInteger idx) {
    LOCK;
    RecICmd *c = s->cmds[@(idx)];
    if (!c) {
        c = [RecICmd new];
        c->owner = s;
        c->index = idx;
        for (int i = 0; i < MAXB; i++) c->strides[i] = NOSTRIDE;
        s->cmds[@(idx)] = c;
    }
    UNLOCK;
    return c;
}
static RecICmd *icmd_state(id cmd) { return cmd ? objc_getAssociatedObject(cmd, kICmd) : nil; }
// A blit that resets, copies over or optimizes commands changes them on the GPU: the state the
// recorder saw is stale from then on, so executing them is reported as unseen (execute_icb).
static void icb_gpu_changed(id icb, NSRange rg) {
    RecICB *s = icb_state(icb);
    if (!s || !rg.length) return;
    LOCK;
    NSUInteger lim = MIN(s->maxCount, (NSUInteger)NSNotFound);
    if (rg.location < lim) {
        NSUInteger len = MIN(rg.length, lim - rg.location);
        if (len > 0) [s->gpuChanged addIndexesInRange:NSMakeRange(rg.location, len)];
    }
    s->gen++;
    UNLOCK;
}
static BOOL icmd_has_state_locked(RecICmd *c) {
    if (!c) return NO;
    if (c->kind != 0 || c->pso != nil || c->barrier || c->stageIn) return YES;
    for (int i = 0; i < MAXB; i++) {
        if (c->bufs[i] != nil || c->buf_uids[i] != 0 || c->tgset[i]) return YES;
    }
    return NO;
}
static void icmd_reset_locked(RecICmd *c) {
    c->pso = nil;
    for (int i = 0; i < MAXB; i++) {
        c->bufs[i] = nil; c->buf_uids[i] = 0; c->offs[i] = 0; c->strides[i] = NOSTRIDE; c->tgmem[i] = 0; c->tgset[i] = NO;
    }
    c->kind = 0; c->barrier = NO; c->stageIn = NO;
}
static void icmd_reset(RecICmd *c) {
    if (!c) return;
    LOCK;
    icmd_reset_locked(c);
    RecICB *owner = c->owner;
    if (owner) {
        if (c->index < (NSUInteger)NSNotFound) [owner->gpuChanged removeIndex:c->index];
        if (owner->gpuWritten) owner->postWriteBlit = YES;
    }
    icmd_bump_locked(c);
    UNLOCK;
}

static void hook_icb_class(Class c) {
    CLAIM_GUARD(@"icb", c);
    HOOK(c, "indirectComputeCommandAtIndex:", ^void *(id self, NSUInteger idx) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, idx);
        if (outer && r) {
            RecICB *s = icb_state(self);
            if (s) {
                // the returned object may be shared between indices: always re-associate
                objc_setAssociatedObject((__bridge id)r, kICmd, icmd_for(s, idx), OBJC_ASSOCIATION_RETAIN);
                hook_icmd_class(object_getClass((__bridge id)r));
            }
        }
        LEAVE; return r;
    });
    HOOK(c, "resetWithRange:", ^void(id self, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecICB *s = icb_state(self);
            if (s && rg.length) {
                LOCK;
                s->gen++;
                if (rg.location == 0 && rg.length >= s->maxCount) {
                    s->gpuWritten = NO;
                    s->postWriteBlit = NO;
                    s->hasIcbCopy = NO;
                    [s->producerSeqs removeAllObjects];
                    [s->gpuChanged removeAllIndexes];
                } else {
                    if (s->gpuWritten) s->postWriteBlit = YES;
                    if (rg.location <= NSUIntegerMax - rg.length)
                        [s->gpuChanged removeIndexesInRange:rg];
                }
                for (NSNumber *key in s->cmds) {
                    NSUInteger i = key.unsignedIntegerValue;
                    if (i >= rg.location && (i - rg.location) < rg.length) {
                        icmd_reset_locked(s->cmds[key]);
                    }
                }
                UNLOCK;
            }
        }
        ((void (*)(id, SEL, NSRange))_o)(self, _s, rg);
        LEAVE;
    });
}

static void hook_icmd_class(Class c) {
    CLAIM_GUARD(@"icb_command", c);
    HOOK(c, "setComputePipelineState:", ^void(id self, id pso) {
        ENTER(_n);
        if (outer) { RecICmd *cm = icmd_state(self); if (cm) { LOCK; cm->pso = pso; icmd_bump_locked(cm); UNLOCK; } }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        LEAVE;
    });
    HOOK(c, "setKernelBuffer:offset:atIndex:", ^void(id self, id b, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer && idx < MAXB) {
            uint64_t buid = 0;
            if (b) {
                register_buffer(b);
                buid = buf_pend_key_existing(b);
            }
            RecICmd *cm = icmd_state(self);
            if (cm) { LOCK; cm->bufs[idx] = b; cm->buf_uids[idx] = buid; cm->offs[idx] = off; cm->strides[idx] = NOSTRIDE; icmd_bump_locked(cm); UNLOCK; }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, b, off, idx);
        LEAVE;
    });
    HOOK(c, "setKernelBuffer:offset:attributeStride:atIndex:", ^void(id self, id b, NSUInteger off, NSUInteger st, NSUInteger idx) {
        ENTER(_n);
        if (outer && idx < MAXB) {
            uint64_t buid = 0;
            if (b) {
                register_buffer(b);
                buid = buf_pend_key_existing(b);
            }
            RecICmd *cm = icmd_state(self);
            if (cm) { LOCK; cm->bufs[idx] = b; cm->buf_uids[idx] = buid; cm->offs[idx] = off; cm->strides[idx] = st; icmd_bump_locked(cm); UNLOCK; }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, b, off, st, idx);
        LEAVE;
    });
    HOOK(c, "setThreadgroupMemoryLength:atIndex:", ^void(id self, NSUInteger len, NSUInteger idx) {
        ENTER(_n);
        if (outer && idx < MAXB) {
            RecICmd *cm = icmd_state(self);
            if (cm) { LOCK; cm->tgmem[idx] = len; cm->tgset[idx] = YES; icmd_bump_locked(cm); UNLOCK; }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, len, idx);
        LEAVE;
    });
    HOOK(c, "concurrentDispatchThreadgroups:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENTER(_n);
        if (outer) { RecICmd *cm = icmd_state(self); if (cm) { LOCK; cm->kind = 1; cm->grid = g; cm->tpt = t; icmd_bump_locked(cm); UNLOCK; } }
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        LEAVE;
    });
    HOOK(c, "concurrentDispatchThreads:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENTER(_n);
        if (outer) { RecICmd *cm = icmd_state(self); if (cm) { LOCK; cm->kind = 2; cm->grid = g; cm->tpt = t; icmd_bump_locked(cm); UNLOCK; } }
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        LEAVE;
    });
    HOOK(c, "setBarrier", ^void(id self) {
        ENTER(_n);
        if (outer) { RecICmd *cm = icmd_state(self); if (cm) { LOCK; cm->barrier = YES; icmd_bump_locked(cm); UNLOCK; } }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "clearBarrier", ^void(id self) {
        ENTER(_n);
        if (outer) { RecICmd *cm = icmd_state(self); if (cm) { LOCK; cm->barrier = NO; icmd_bump_locked(cm); UNLOCK; } }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "reset", ^void(id self) {
        ENTER(_n);
        if (outer) icmd_reset(icmd_state(self));
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "setStageInRegion:", ^void(id self, MTLRegion r) {
        ENTER(_n);
        if (outer) {
            RecICmd *cm = icmd_state(self);
            if (cm) { LOCK; cm->stageIn = YES; icmd_bump_locked(cm); UNLOCK; }
            note_unsupported(@"indirect compute command setStageInRegion: (ignored)");
        }
        ((void (*)(id, SEL, MTLRegion))_o)(self, _s, r);
        LEAVE;
    });
}

// executeCommandsInBuffer: emit one dispatch per command of the range that dispatches.
// A command with setBarrier runs after every earlier command has completed: it is emitted as a
// barrier event of the encoder ("icb": command index, scope buffers and textures) before the
// command's dispatch, which also orders the encoder's direct dispatches (generous: errs towards
// ordered). A command we never saw (GPU-encoded) may carry a barrier: it gets one too.
// Each call gets a number, in the commands' origins ("call=K") and dispatch events ("icb_call"):
// commands of one call run concurrently even in a serial encoder unless setBarrier orders them
// (MEASURED, hazards.ordering_icb), separate calls there do not. Their bindings get GPU
// snapshots like a direct dispatch's (not in a Metal 4 encoder): the copies run in the
// application's encoder before the call, so they are unordered with the call's commands (and,
// in a concurrent encoder, with its group), whose seqs their gpu.jsonl lines list.
static long g_icb_calls;
// Record command i of `s` (its state cm, which dispatches) as run by call `call` on encoder e.
static long icb_record(id enc, RecEnc *e, RecICB *s, RecICmd *cm, NSUInteger i, long call,
                       NSMutableArray *group, NSString *how, BOOL pending) {
    RecEnc *st = [RecEnc new];
    LOCK;
    if (cm->kind == 0) { UNLOCK; return -1; }
    st->pso = s->inheritPSO ? e->pso : cm->pso;
    for (int k = 0; k < MAXB; k++) {
        if (s->inheritBuffers) {
            st->bufs[k] = e->bufs[k];
            st->buf_uids[k] = e->buf_uids[k];
            st->offs[k] = e->offs[k];
            st->strides[k] = e->strides[k];
            st->bytes[k] = e->bytes[k];
            st->nilset[k] = e->nilset[k];
        } else {
            st->bufs[k] = cm->bufs[k];
            st->buf_uids[k] = cm->buf_uids[k];
            st->offs[k] = cm->offs[k];
            st->strides[k] = cm->strides[k];
            st->nilset[k] = NO;
        }
        st->tgmem[k] = cm->tgmem[k];
        st->tgset[k] = cm->tgset[k];
    }
    MTLSize g = cm->grid, t = cm->tpt;
    NSString *kind = cm->kind == 2 ? @"threads" : @"threadgroups";
    BOOL cmdStageIn = cm->stageIn;
    UNLOCK;
    st->textures = e->textures;
    st->texs = e->texs;
    st->texBufs = e->texBufs;
    st->texObjs = e->texObjs;
    st->samplers = e->samplers;
    st->heaps = e->heaps;
    st->tables = e->tables;
    id vftBind = objc_getAssociatedObject(e, kVftBind);
    if (vftBind) objc_setAssociatedObject(st, kVftBind, vftBind, OBJC_ASSOCIATION_RETAIN);
    st->rtSlots = e->rtSlots;
    st->rtIftSlots = e->rtIftSlots;
    st->rtAccels = e->rtAccels;
    st->rtIft = e->rtIft;
    st->stageIn = e->stageIn || cmdStageIn;
    st->used = e->used;
    st->usedUsage = e->usedUsage;
    st->usedHeaps = e->usedHeaps;
    st->everBound = e->everBound;
    st->noneSeqs = e->noneSeqs;
    st->cb = e->cb;
    st->eid = e->eid;
    st->group = group;
    @autoreleasepool {
        __attribute__((objc_precise_lifetime)) NSMutableArray *copies = g_gpu_on && !t_m4 ? [NSMutableArray array] : nil;
        t_enc = copies ? enc : nil;
        t_copies = copies;
        t_icb_call = call;
        t_icb_group = group;
        t_icb_pend = pending;
        t_icb_cmd = i;
        t_icb_exec = s;
        record_dispatch_state(st, kind, g, t, [NSString stringWithFormat:@"icb(%@ cmd=%lu call=%ld)", how,
                                               (unsigned long)i, call]);
        t_icb_exec = nil;
        t_enc = nil;
        t_copies = nil;
        t_icb_call = 0;
        t_icb_group = nil;
        t_icb_pend = NO;
    }
    return t_seq_out;
}

// Record a GPU-written ICB executeCommandsInBuffer call as a replayable `icb_exec` dispatch
// record, capturing the ICB descriptor, execution range (or indirect range buffer), inherited
// encoder state, and resident buffers so Stage A can replay the producer(s) into a live ICB
// and execute it under Metal shader validation.
static long record_icb_exec(id enc, RecEnc *e, id icb, RecICB *s,
                            NSRange rg, id<MTLBuffer> indBuf, NSUInteger indOff, NSString *how) {
    RecCB *cb = e->cb;
    cb_active(cb);
    long seq;
    LOCK;
    seq = atomic_fetch_add_explicit(&g_seq, 1, memory_order_acq_rel);
    [e->group addObject:@(seq)];
    BOOL hasCpu = NO;
    for (NSNumber *k in s->cmds) {
        if (icmd_has_state_locked(s->cmds[k])) { hasCpu = YES; break; }
    }
    BOOL postBlit = s->postWriteBlit;
    BOOL hasCopy = s->hasIcbCopy;
    BOOL inheritPSO = s->inheritPSO;
    BOOL inheritBufs = s->inheritBuffers;
    NSArray *prods = s->producerSeqs ? [s->producerSeqs copy] : @[];
    UNLOCK;
    t_seq_out = seq;

    NSMutableDictionary *d = [NSMutableDictionary dictionary];
    NSDictionary *prov = (inheritPSO && e->pso) ? get_prov(e->pso) : nil;
    if (prov) {
        d[@"kernel"] = prov[@"kernel"] ?: @"<icb_exec>";
        d[@"library_kind"] = prov[@"library_kind"] ?: @"unknown";
        d[@"library_path"] = prov[@"library_path"] ?: [NSNull null];
        put_source(d, prov[@"source"]);
        d[@"compile_options"] = offload_compile_options(prov[@"compile_options"] ?: @{}, 8);
        d[@"function_constants"] = prov[@"function_constants"] ?: @{};
        for (NSString *k in @[@"caller_image", @"loader_image", @"linked_libraries", @"linked_blob",
                              @"linked_functions", @"linked_groups", @"binary_archives",
                              @"preloaded_libraries", @"pipeline_options"])
            if (prov[k]) d[k] = prov[k];
        if (d[@"preloaded_libraries"])
            d[@"preloaded_libraries"] = offload_dylib_list(d[@"preloaded_libraries"], 8);
        ensure_linked_blob(e->pso, prov, d);
    } else {
        d[@"kernel"] = @"<icb_exec>";
        d[@"library_kind"] = @"unknown";
        d[@"library_path"] = [NSNull null];
        d[@"source"] = [NSNull null];
        d[@"compile_options"] = @{};
        d[@"function_constants"] = @{};
    }
    d[@"dispatch_kind"] = @"icb_exec";
    d[@"grid"] = @[@(rg.length), @1, @1];
    d[@"threads_per_threadgroup"] = @[@1, @1, @1];
    d[@"threadgroup_memory"] = @{};

    NSMutableString *origin = [NSMutableString stringWithFormat:@"rec:pid=%d icb_exec(%@) icb-exec(unsupported)",
                               atomic_load_explicit(&g_pid, memory_order_relaxed), how ?: @"range"];
    if (t_m4) [origin appendFormat:@" %@", t_m4];
    else if (e->mtl4) [origin appendString:@" mtl4"];
    if (prov[@"note"]) [origin appendFormat:@" %@", prov[@"note"]];
    if (e->heaps) [origin appendString:@" useHeap(resources-not-enumerated)"];
    if (e->textures) [origin appendString:@" textures-bound(unsupported)"];
    d[@"origin"] = origin;

    NSMutableArray *bufs = [NSMutableArray array], *byts = [NSMutableArray array], *nils = [NSMutableArray array];
    NSMutableArray *res = [NSMutableArray array], *fix = [NSMutableArray array];
    NSMutableArray *bound = [NSMutableArray array];
    NSMutableSet *known = [NSMutableSet set];
    NSMutableDictionary *resUsages = [NSMutableDictionary dictionary];

    @autoreleasepool {
        __attribute__((objc_precise_lifetime)) NSMutableArray *copies = nil;
        if (g_gpu_on) {
            if (e->mtl4) {
                if (e->pso && e->cb && e->cb->obj && objc_getAssociatedObject(enc, kATObj))
                    copies = [NSMutableArray array];
            } else {
                copies = [NSMutableArray array];
            }
        }
        t_enc = copies ? enc : nil;
        t_copies = copies;
        t_nosnap = NO;
        t_waitpend = g_snapshot && (waits_pending() || enqueued_ahead(cb));

        NSMutableArray *scan = [NSMutableArray array];
        if (inheritBufs) {
            for (int i = 0; i < MAXB; i++) {
                if (e->bytes[i]) {
                    NSMutableDictionary *bd = [@{@"index": @(i), @"data": [e->bytes[i] base64EncodedStringWithOptions:0]} mutableCopy];
                    if (e->strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(e->strides[i]);
                    [byts addObject:bd];
                    [scan addObject:@[@"bytes", @(i), e->bytes[i]]];
                    continue;
                }
                if (e->nilset[i]) { [nils addObject:@(i)]; continue; }
                id<MTLBuffer> b = e->bufs[i];
                if (!b) continue;
                NSData *raw = nil;
                NSMutableDictionary *bd = binding_dict(b, i, e->offs[i], &raw, cb, seq);
                if (e->strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(e->strides[i]);
                [bufs addObject:bd];
                [bound addObject:@[@(i), b, @(e->offs[i])]];
                [known addObject:buf_id(b)];
                if (raw.length)
                    [scan addObject:@[@"buffer", @(i), raw.length <= SCAN_BUFFER_MAX ? raw :
                                      [raw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)]]];
            }
        }
        // Snapshot all resident buffers passed via useResource: on the consumer encoder.
        for (id r in e->used) {
            if (![r conformsToProtocol:@protocol(MTLBuffer)]) continue;
            NSString *rid = buf_id(r);
            NSUInteger u = [e->usedUsage[rid] unsignedIntegerValue];
            resUsages[rid] = @(u);
            if ([known containsObject:rid]) continue;
            [known addObject:rid];
            NSMutableDictionary *bd = binding_dict((id<MTLBuffer>)r, -1, 0, NULL, cb, seq);
            bd[@"resident"] = @"useResource";
            [res addObject:bd];
            [bound addObject:@[@(-1), r, @0]];
        }
        // Snapshot indirect range buffer if provided and not yet recorded (or if indOff + 8 exceeds g_snap_max).
        if (indBuf) {
            NSString *ibid = buf_id(indBuf);
            BOOL needIndOff = (indOff > NSUIntegerMax - 8 || indOff + 8 > g_snap_max);
            if (![known containsObject:ibid] || needIndOff) {
                [known addObject:ibid];
                NSUInteger snapOff = needIndOff ? indOff : 0;
                NSMutableDictionary *bd = binding_dict(indBuf, -1, snapOff, NULL, cb, seq);
                bd[@"resident"] = @"indirect_range";
                [res addObject:bd];
                [bound addObject:@[@(-1), indBuf, @(snapOff)]];
            }
        }
        // Scan inherited buffers/bytes for GPU pointer fixups if inheritBuffers is YES.
        for (NSArray *sc in scan) {
            NSString *skind = sc[0];
            id holder = sc[1];
            NSData *raw = sc[2];
            const uint8_t *p = raw.bytes;
            for (NSUInteger off = 0; off + 8 <= raw.length; off += 8) {
                uint64_t v; memcpy(&v, p + off, 8);
                uint64_t base = 0;
                id<MTLBuffer> t = lookup_gpu_address(v, &base);
                if (!t) continue;
                NSString *tid = buf_id(t);
                [fix addObject:@{@"in": skind, @"index": holder, @"offset": @(off),
                                 @"target": tid, @"target_offset": @(v - base)}];
                if (![known containsObject:tid]) {
                    [known addObject:tid];
                    NSMutableDictionary *bd = binding_dict(t, -1, 0, NULL, cb, seq);
                    bd[@"resident"] = residency(e, t);
                    [res addObject:bd];
                    [bound addObject:@[@(-1), t, @0]];
                }
            }
        }

        d[@"buffers"] = bufs;
        if (nils.count) d[@"nil_buffers"] = nils;
        d[@"bytes_args"] = byts;
        d[@"resources"] = res;
        d[@"pointer_fixups"] = fix;
        d[@"seq"] = @(seq);
        d[@"command_buffer"] = @(cb ? cb->cbid : 0);
        d[@"fmt"] = @(atoi(MTLREC_FORMAT_VERSION));

        NSMutableDictionary *icbMeta = [@{
            @"icb": buf_id(icb),
            @"uid": @(obj_uid(icb)),
            @"descriptor": icb_desc_dict(s),
            @"how": how ?: @"range",
            @"resource_usages": resUsages,
            @"heaps_used": @(e->heaps),
            @"has_cpu_commands": @(hasCpu),
            @"post_write_blit": @(postBlit),
            @"has_icb_copy": @(hasCopy),
            @"producer_seqs": prods,
        } mutableCopy];
        if (indBuf) {
            icbMeta[@"range"] = [NSNull null];
            icbMeta[@"indirect_range"] = @{@"buffer": buf_id(indBuf), @"offset": @(indOff)};
        } else {
            icbMeta[@"range"] = @[@(rg.location), @(rg.length)];
            icbMeta[@"indirect_range"] = [NSNull null];
        }
        d[@"icb_exec"] = icbMeta;

        if (t_copies) {
            if (e->mtl4) encode_mtl4_gpu_snapshots(enc, e, @(seq), nil);
            else encode_gpu_snapshots(enc, e, @(seq), nil);
        }
        t_enc = nil;
        t_copies = nil;
    }

    write_line(&g_out, d);
    if (g_events_on) {
        NSMutableArray *refs = [NSMutableArray array];
        for (NSArray *a in bound) [refs addObject:bref(a[1])];
        [refs addObject:icb_ref(icb)];
        emit(@{@"ev": @"dispatch", @"seq": @(seq), @"enc": @(e->eid),
               @"cb": @(cb ? cb->cbid : 0), @"bufs": refs, @"icb_exec": @YES});
    }
    if (cb) record_dispatch_state_post_touch(cb, e, bound, seq);
    return seq;
}

static NSArray *execute_icb(id enc, id icb, NSRange rg, NSString *how) {
    RecEnc *e = enc_state(enc);
    RecICB *s = icb_state(icb);
    if (!e) { note_unsupported(@"executeCommandsInBuffer on an encoder created outside the hooked command buffers"); return nil; }
    if (!s) { note_unsupported(@"indirect command buffer created outside the hooked device"); return nil; }
    emit_icb_exec_read(enc, icb, rg.location, rg.length);
    LOCK;
    BOOL gpuW = s->gpuWritten;
    long call = gpuW ? 0 : ++g_icb_calls;
    uint64_t snapGen = s->gen;
    NSMutableArray *group = gpuW ? nil : (e->concurrent ? e->group : [NSMutableArray array]);
    NSUInteger maxCount = s->maxCount;
    UNLOCK;
    if (gpuW) {
        long rseq = record_icb_exec(enc, e, icb, s, rg, nil, 0, how);
        return rseq >= 0 ? @[@(rseq)] : @[];
    }
    NSMutableArray *icbSeqs = [NSMutableArray array];
    BOOL unseen = NO, fenced = NO, unseenMarked = NO;   // fenced: no dispatch since the last barrier event
    NSUInteger lim = rg.location < maxCount ? MIN(rg.length, maxCount - rg.location) : 0;
    if (rg.length > lim) unseen = YES;
    for (NSUInteger k = 0; k < lim; k++) {
        NSUInteger i = rg.location + k;
        LOCK;
        RecICmd *cm = [s->gpuChanged containsIndex:i] ? nil : s->cmds[@(i)];
        BOOL bar = !cm || cm->barrier;
        BOOL run = cm && cm->kind != 0;
        UNLOCK;
        if (bar && !fenced) {
            enc_event(enc, @"barrier", @{@"scope": @(MTLBarrierScopeBuffers | MTLBarrierScopeTextures), @"icb": @(i)});
            fenced = YES;
        }
        if (!run) {
            if (!cm) {
                unseen = YES;
                if (!unseenMarked) { unseenMarked = YES; LOCK; [group addObject:@(-1)]; UNLOCK; }
            }
            continue;
        }
        fenced = NO;
        long rseq = icb_record(enc, e, s, cm, i, call, group, how, NO);
        if (rseq >= 0) [icbSeqs addObject:@(rseq)];
    }
    if (unseen && !unseenMarked) { LOCK; [group addObject:@(-1)]; UNLOCK; }
    if (e->cb && icbSeqs.count) {
        LOCK; [e->cb->icbChecks addObject:@[icb, @(snapGen), icbSeqs]]; UNLOCK;
    }
    if (unseen) note_unsupported(@"indirect command buffer commands not encoded through MTLIndirectComputeCommand (GPU-encoded, changed by a blit, or unseen): not recorded");
    return icbSeqs;
}

// executeCommandsInBuffer:indirectBuffer:indirectBufferOffset: whose range (location, length as
// uint32 at `off` of `ib`) the GPU may still write: which commands run is known only on the GPU.
// The 8 bytes are copied on the GPU right before the call, as a binding is: in a serial encoder
// that copy runs after the encoder's earlier work and before the call's commands (DI, ID: 0 in
// hazards.ordering_icb), so it holds the range the call read; in a concurrent encoder it runs
// unordered with the dispatches since the encoder's last barrier ("unordered" on its line:
// then not valid), and nothing encoded after it overlaps it (DID). Every command the call may run is
// recorded ("icb_range_pending" {call, cmd} on its dispatch line; "icb_pending" [i, i + 1] on its
// dispatch event), each command with setBarrier and each run of commands the recorder did not
// see gets a barrier event ("icb_pending" [lo, hi): the commands it stands for), and the copy's
// gpu.jsonl line has no seq but "icb_call", "count" (the ICB's commands), "unseen" (runs [lo, hi)
// of commands not seen) and "cmds" ([index, seq] of the recorded commands). Readers keep a command only when
// the copy is valid and its range holds it, and a barrier unless the range is known and misses
// it (recording.icb_ranges). Without a copy (GPU copies off, the staging cap, no copy kernel) the
// call is not recorded, as before format 2.3. Not in a Metal 4 encoder: there the copy and the
// call's commands are not ordered.
static void execute_icb_pending(id enc, id icb, id<MTLBuffer> ib, NSUInteger off) {
    RecEnc *e = enc_state(enc);
    RecICB *s = icb_state(icb);
    if (!e) { note_unsupported(@"executeCommandsInBuffer on an encoder created outside the hooked command buffers"); return; }
    if (!s) { note_unsupported(@"indirect command buffer created outside the hooked device"); return; }
    emit_icb_exec_read(enc, icb, 0, s->maxCount);
    LOCK;
    BOOL gpuW = s->gpuWritten;
    UNLOCK;
    if (gpuW) {
        (void)record_icb_exec(enc, e, icb, s, NSMakeRange(0, s->maxCount), ib, off, @"indirect-gpu-range");
        touch(e->cb, ib);
        return;
    }
    NSMutableArray *rc = [NSMutableArray array];
    BOOL planned = NO;
    uint64_t ibAddr = 0;
    if (e->mtl4) {
        if (@available(macOS 26.0, *)) {
            @try { ibAddr = ib.gpuAddress; } @catch (NSException *ex) {}
            if (g_gpu_on && g_snapshot && e->cb && e->cb->obj && ib && ibAddr && ib.length >= 8 && off <= ib.length - 8) {
                uint64_t base = 0;
                id<MTLBuffer> lb = lookup_gpu_address(ibAddr + off, &base);
                if (lb && lb.length >= 8 && (ibAddr + off - base) <= lb.length - 8) {
                    id<MTLDevice> dev = [(id<MTLComputeCommandEncoder>)enc device];
                    BOOL prev_ours = t_ours;
                    t_depth++;
                    t_ours = YES;
                    id<MTLComputePipelineState> pso = dev ? copy_pipeline_named(dev, @"mtlrec_copy4") : nil;
                    t_ours = prev_ours;
                    t_depth--;
                    if (pso) {
                        LOCK;
                        if (!g_gpu_inflight_max) g_gpu_inflight_max = inflight_cap(dev);
                        unsigned long long next_inflight = 0;
                        planned = !__builtin_add_overflow(g_gpu_inflight, 8ull, &next_inflight)
                                  && next_inflight <= g_gpu_inflight_max;
                        UNLOCK;
                    }
                }
            }
        }
    } else if (ib && ib.length >= 8 && off <= ib.length - 8) {
        t_enc = enc;
        t_copies = rc;
        planned = g_snapshot && plan_gpu_snapshot(ib, off, 8);
        t_enc = nil;
        t_copies = nil;
    }
    if (!planned) {
        note_unsupported(@"executeCommandsInBuffer with a GPU-written range (not recorded)");
        return;
    }
    LOCK;
    if (s->gpuWritten) {
        UNLOCK;
        if (!e->mtl4) {
            unsigned long long lost = 0;
            for (NSArray *p in rc) lost += [p[2] unsignedLongLongValue];
            LOCK; g_gpu_inflight -= lost; UNLOCK;
        }
        (void)record_icb_exec(enc, e, icb, s, NSMakeRange(0, s->maxCount), ib, off, @"indirect-gpu-range");
        touch(e->cb, ib);
        return;
    }
    long call = ++g_icb_calls;
    uint64_t snapGen = s->gen;
    NSMutableArray *group = e->concurrent ? e->group : [NSMutableArray array];
    NSArray *before = e->concurrent ? [e->group copy] : @[];
    NSMutableIndexSet *known = [NSMutableIndexSet indexSet];
    for (NSNumber *k in s->cmds) if (k.unsignedIntegerValue < s->maxCount) [known addIndex:k.unsignedIntegerValue];
    [known removeIndexes:s->gpuChanged];
    UNLOCK;
    NSMutableArray *unseen = [NSMutableArray array];          // @[lo, hi]
    __block NSUInteger at = 0;
    [known enumerateRangesUsingBlock:^(NSRange r, BOOL * __unused stop) {
        if (r.location > at) [unseen addObject:@[@(at), @(r.location)]];
        at = NSMaxRange(r);
    }];
    if (at < s->maxCount) [unseen addObject:@[@(at), @(s->maxCount)]];
    NSMutableArray *cmds = [NSMutableArray array];          // @[index, seq]
    NSDictionary *extra = @{@"icb_call": @(call), @"count": @(s->maxCount), @"unseen": unseen, @"cmds": cmds};
    // Encode the GPU copy before emitting candidate dispatches/barriers so a failed copy emits no orphans.
    BOOL copied = NO;
    if (e->mtl4) {
        t_icb_group = (NSMutableArray *)before;
        copied = mtl4_copy(enc, e, ibAddr + off, 2, [NSNull null], extra);
        t_icb_group = nil;
    } else {
        t_copies = rc;
        t_icb_group = (NSMutableArray *)before;
        copied = encode_gpu_snapshots(enc, e, [NSNull null], extra);
        t_icb_group = nil;
    }
    if (!copied) {
        note_unsupported(@"executeCommandsInBuffer with a GPU-written range (not recorded)");
        return;
    }
    if (unseen.count) { LOCK; [group addObject:@(-1)]; UNLOCK; }
    NSDictionary *scope = @{@"scope": @(MTLBarrierScopeBuffers | MTLBarrierScopeTextures), @"icb_call": @(call)};
    void (^bar)(NSUInteger, NSUInteger) = ^(NSUInteger lo, NSUInteger hi) {
        NSMutableDictionary *b = [scope mutableCopy];
        b[@"icb"] = @(lo);
        b[@"icb_pending"] = @[@(lo), @(hi)];
        enc_event(enc, @"barrier", b);
    };
    NSMutableArray *icbSeqs = [NSMutableArray array];
    NSUInteger u = 0;
    for (NSUInteger i = known.firstIndex; i != NSNotFound; i = [known indexGreaterThanIndex:i]) {
        for (; u < unseen.count && [unseen[u][0] unsignedLongValue] < i; u++)
            bar([unseen[u][0] unsignedLongValue], [unseen[u][1] unsignedLongValue]);
        LOCK;
        RecICmd *cm = s->cmds[@(i)];
        BOOL b = cm->barrier, run = cm->kind != 0;
        UNLOCK;
        if (b) bar(i, i + 1);
        if (!run) continue;
        long seq = icb_record(enc, e, s, cm, i, call, group, @"gpu-range", YES);
        if (seq >= 0) {
            [cmds addObject:@[@(i), @(seq)]];
            [icbSeqs addObject:@(seq)];
        }
    }
    if (icbSeqs.count && e->cb) {
        LOCK; [e->cb->icbChecks addObject:@[icb, @(snapGen), icbSeqs]]; UNLOCK;
    }
    for (; u < unseen.count; u++) bar([unseen[u][0] unsignedLongValue], [unseen[u][1] unsignedLongValue]);
    touch(e->cb, ib);
}

// --------------------------------------------------------------------------- textures
// A launch with a texture or a sampler state bound is recorded with
// "textures-bound(unsupported)" in its origin: only stage B's Lean finder models textures
// (lean/AIRLean/Sem/Texture.lean), every other stage skips it. Its dispatch line says what was
// bound: "textures" [{index, type, pixel_format, width, height, depth, mipmap_levels,
// array_length, storage, usage[, buffer, buffer_offset, bytes_per_row]}] (Metal 4 argument
// tables: {index} only) and "samplers" [index]. Texture contents are not captured. A texture made from a buffer
// (newTextureWithDescriptor:offset:bytesPerRow:, or a view of one) shares that buffer's memory:
// binding it touches the buffer (pending until the command buffer completes), and its dispatch
// is followed by a "blit" event without a destination, as is every blit that writes a texture
// or copies one into a buffer (what the encoder wrote is not named, so the GPU stage chains no
// output across it).
static id<MTLTexture> texture_buffer_owner(id<MTLTexture> t) {
    @try {
        for (id<MTLTexture> r = t; r; r = r.parentTexture)
            if (r.buffer) return r;
    } @catch (NSException *ex) {}
    return nil;
}
static id texture_buffer(id<MTLTexture> t) {
    id<MTLTexture> owner = texture_buffer_owner(t);
    return owner ? owner.buffer : nil;
}
static id<MTLTexture> root_tex(id<MTLTexture> t) {
    if (!t) return nil;
    id<MTLTexture> root = t;
    @try {
        for (int depth = 0; depth < 32 && root.parentTexture; depth++)
            root = root.parentTexture;
    } @catch (NSException *ex) {}
    return root;
}
static const void *kTexGen = &kTexGen;
static NSArray *tex_ref(id t) {
    if (!t) return @[[NSNull null], @0];
    id<MTLTexture> rt = root_tex(t);
    uint64_t uid = obj_uid(rt);
    NSString *bid = buf_id(rt);
    if (g_events_on) {
        LOCK;
        long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
        NSNumber *prev = objc_getAssociatedObject(rt, kTexGen);
        if (!prev || prev.longValue < gen) {
            objc_setAssociatedObject(rt, kTexGen, @(gen), OBJC_ASSOCIATION_RETAIN);
            BOOL untracked = NO;
            NSInteger storage = 0;
            BOOL onHeap = NO;
            @try {
                id<MTLHeap> h = rt.heap;
                onHeap = h != nil;
                storage = (NSInteger)rt.storageMode;
                NSInteger hz = (NSInteger)rt.hazardTrackingMode;
                untracked = (hz == MTLHazardTrackingModeUntracked) ||
                    (hz == MTLHazardTrackingModeDefault && onHeap);
            } @catch (NSException *ex) {}
            emit(@{@"ev": @"buffer", @"uid": @(uid), @"buf": bid, @"len": @0,
                   @"storage": @(storage), @"hazard": untracked ? @"untracked" : @"tracked",
                   @"heap": @(onHeap), @"tex": @YES});
        }
        UNLOCK;
    }
    return @[bid, @(uid)];
}
static NSDictionary *texture_dict(id<MTLTexture> t, NSUInteger idx) {
    NSMutableDictionary *d = [NSMutableDictionary dictionaryWithObject:@(idx) forKey:@"index"];
    @try {
        [d addEntriesFromDictionary:@{@"uid": @(obj_uid(t)), @"type": @(t.textureType),
            @"pixel_format": @(t.pixelFormat), @"width": @(t.width), @"height": @(t.height),
            @"depth": @(t.depth), @"mipmap_levels": @(t.mipmapLevelCount),
            @"array_length": @(t.arrayLength), @"storage": @(t.storageMode), @"usage": @(t.usage)}];
        if (t.sampleCount > 1) d[@"sample_count"] = @(t.sampleCount);
        if ([t respondsToSelector:@selector(isSparse)] && t.isSparse) {
            d[@"sparse"] = @YES;
            if ([t respondsToSelector:@selector(firstMipmapInTail)])
                d[@"first_mipmap_in_tail"] = @(t.firstMipmapInTail);
            if ([t respondsToSelector:@selector(tailSizeInBytes)])
                d[@"tail_size"] = @(t.tailSizeInBytes);
        }
        if ([t respondsToSelector:@selector(swizzle)]) {
            MTLTextureSwizzleChannels sw = t.swizzle;
            if (sw.red != MTLTextureSwizzleRed || sw.green != MTLTextureSwizzleGreen ||
                sw.blue != MTLTextureSwizzleBlue || sw.alpha != MTLTextureSwizzleAlpha) {
                d[@"swizzle"] = @[@(sw.red), @(sw.green), @(sw.blue), @(sw.alpha)];
            }
        }
        id<MTLTexture> parent = t.parentTexture;
        if (parent) {
            d[@"is_view"] = @YES;
            d[@"parent_uid"] = @(obj_uid(parent));
            d[@"parent_relative_level"] = @(t.parentRelativeLevel);
            d[@"parent_relative_slice"] = @(t.parentRelativeSlice);
            NSUInteger baseLevel = 0, baseSlice = 0;
            id<MTLTexture> root = t;
            for (int depth = 0; depth < 32 && root.parentTexture; depth++) {
                baseLevel += root.parentRelativeLevel;
                baseSlice += root.parentRelativeSlice;
                root = root.parentTexture;
            }
            d[@"root_uid"] = @(obj_uid(root));
            d[@"base_level"] = @(baseLevel);
            d[@"base_slice"] = @(baseSlice);
            if (root.pixelFormat != t.pixelFormat) d[@"root_pixel_format"] = @(root.pixelFormat);
            if (root.textureType != t.textureType) d[@"root_type"] = @(root.textureType);
        }
        id<MTLTexture> btex = texture_buffer_owner(t);
        if (btex && btex.buffer) {
            id<MTLBuffer> b = btex.buffer;
            register_buffer(b);
            RecBufTag *bt = objc_getAssociatedObject(b, kTag);
            d[@"buffer"] = buf_id(b);
            d[@"buffer_uid"] = @(bt ? bt->uid : 0);
            d[@"buffer_offset"] = @(btex.bufferOffset);
            d[@"bytes_per_row"] = @(btex.bufferBytesPerRow);
            d[@"buffer_length"] = @(b.length);
        } else {
            d[@"tex_id"] = buf_id(root_tex(t));
        }
        id<MTLHeap> h = t.heap;
        if (h) {
            d[@"heap"] = @(obj_uid(h));
            d[@"heap_offset"] = @(t.heapOffset);
            d[@"aliasable"] = @(t.isAliasable);
        }
        NSDictionary *ioMeta = nil;
        LOCK;
        ioMeta = objc_getAssociatedObject(t, kTexIOSurfaceMeta);
        if (!ioMeta) {
            id<MTLTexture> rt = root_tex(t);
            if (rt && rt != t) ioMeta = objc_getAssociatedObject(rt, kTexIOSurfaceMeta);
        }
        UNLOCK;
        if (ioMeta) [d addEntriesFromDictionary:ioMeta];
        NSInteger hz = (NSInteger)t.hazardTrackingMode;
        d[@"hazard"] = (hz == MTLHazardTrackingModeUntracked ||
                        (hz == MTLHazardTrackingModeDefault && h != nil)) ? @"untracked" : @"tracked";
    } @catch (NSException *ex) {}
    return d;
}
// A texture or sampler (nil: unbound) at index idx of a compute encoder.
static void bind_texture(id enc, id t, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e) return;
    if (!t) {
        [e->texs removeObjectForKey:@(idx)];
        [e->texBufs removeObjectForKey:@(idx)];
        [e->texObjs removeObjectForKey:@(idx)];
        e->textures = (e->texs.count > 0 || e->samplers.count > 0);
        return;
    }
    e->textures = YES;
    if (!e->texs) e->texs = [NSMutableDictionary dictionary];
    e->texs[@(idx)] = texture_dict(t, idx);
    id b = texture_buffer(t);
    if (b) {
        if (!e->texBufs) e->texBufs = [NSMapTable strongToWeakObjectsMapTable];
        [e->texBufs setObject:b forKey:@(idx)];
        [e->texObjs removeObjectForKey:@(idx)];
        register_buffer(b);
        if (!e->mtl4) {
            [e->everBound addObject:b];
            residency_late(e);
        }
    } else {
        [e->texBufs removeObjectForKey:@(idx)];
        id<MTLTexture> rt = root_tex(t);
        if (rt) {
            if (!e->texObjs) e->texObjs = [NSMapTable strongToWeakObjectsMapTable];
            [e->texObjs setObject:rt forKey:@(idx)];
        }
    }
}
static void bind_sampler(id enc, id s, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e || idx >= (NSUInteger)NSNotFound) return;
    if (!s) {
        [e->samplers removeIndex:idx];
        e->textures = (e->texs.count > 0 || e->samplers.count > 0);
        return;
    }
    e->textures = YES;
    if (!e->samplers) e->samplers = [NSMutableIndexSet indexSet];
    [e->samplers addIndex:idx];
}
// The bound textures and samplers on a dispatch line; YES when a texture shares a buffer's memory.
static BOOL put_textures(NSMutableDictionary *d, RecEnc *e) {
    BOOL mem = NO;
    if (e->texs.count) {
        NSArray *keys = [e->texs.allKeys sortedArrayUsingSelector:@selector(compare:)];
        NSMutableArray *ts = [NSMutableArray array];
        for (NSNumber *k in keys) {
            [ts addObject:e->texs[k]];
            mem = mem || e->texs[k][@"buffer"] != nil;
        }
        d[@"textures"] = ts;
    }
    if (e->samplers.count) {
        NSMutableArray *ss = [NSMutableArray array];
        [e->samplers enumerateIndexesUsingBlock:^(NSUInteger i, BOOL * __unused stop) { [ss addObject:@(i)]; }];
        d[@"samplers"] = ss;
    }
    return mem;
}
static void hook_texture_bindings(Class c) {
    HOOK(c, "setTextures:withRange:", ^void(id self, const __unsafe_unretained id *ts, NSRange rg) {
        ENC_ENTER(_n);
        if (outer && ts) for (NSUInteger i = 0; i < rg.length && rg.location <= NSUIntegerMax - i; i++) bind_texture(self, ts[i], rg.location + i);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, ts, rg);
        ENC_LEAVE;
    });
    HOOK(c, "setSamplerState:atIndex:", ^void(id self, id s, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) bind_sampler(self, s, idx);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, s, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setSamplerState:lodMinClamp:lodMaxClamp:atIndex:", ^void(id self, id s, float lo, float hi, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) bind_sampler(self, s, idx);
        ((void (*)(id, SEL, id, float, float, NSUInteger))_o)(self, _s, s, lo, hi, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setSamplerStates:withRange:", ^void(id self, const __unsafe_unretained id *ss, NSRange rg) {
        ENC_ENTER(_n);
        if (outer && ss) for (NSUInteger i = 0; i < rg.length && rg.location <= NSUIntegerMax - i; i++) bind_sampler(self, ss[i], rg.location + i);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, ss, rg);
        ENC_LEAVE;
    });
    HOOK(c, "setSamplerStates:lodMinClamps:lodMaxClamps:withRange:", ^void(id self, const __unsafe_unretained id *ss, const float *lo, const float *hi, NSRange rg) {
        ENC_ENTER(_n);
        if (outer && ss) for (NSUInteger i = 0; i < rg.length && rg.location <= NSUIntegerMax - i; i++) bind_sampler(self, ss[i], rg.location + i);
        ((void (*)(id, SEL, const __unsafe_unretained id *, const float *, const float *, NSRange))_o)(self, _s, ss, lo, hi, rg);
        ENC_LEAVE;
    });
}
// A blit (or a Metal 4 copy or fill) writes `dst`: a buffer, or a texture whose memory may be a
// buffer's.
static void mtl4_blit_op(RecEnc *e);
static NSUInteger tensor_buffer_offset(id t) {
    @try {
        if ([t respondsToSelector:@selector(bufferOffset)])
            return ((NSUInteger (*)(id, SEL))objc_msgSend)(t, @selector(bufferOffset));
    } @catch (NSException *ex) {}
    return 0;
}
static id<MTLBuffer> res_backing_buf(id obj, NSUInteger *outOff) {
    if (!obj) return nil;
    if ([obj conformsToProtocol:@protocol(MTLBuffer)]) return (id<MTLBuffer>)obj;
    if ([obj conformsToProtocol:@protocol(MTLTexture)]) {
        id<MTLTexture> owner = texture_buffer_owner((id<MTLTexture>)obj);
        if (owner && owner.buffer) {
            if (outOff) *outOff = owner.bufferOffset;
            return owner.buffer;
        }
        return nil;
    }
    @try {
        if ([obj respondsToSelector:@selector(buffer)]) {
            id b = [obj buffer];
            if (b && [b conformsToProtocol:@protocol(MTLBuffer)]) {
                if (outOff) *outOff = tensor_buffer_offset(obj);
                return (id<MTLBuffer>)b;
            }
        }
    } @catch (NSException *ex) {}
    return nil;
}
static id<MTLBuffer> tensor_plane_backing_buf(id obj, NSInteger plane, NSUInteger *outOff) {
    if (!obj) return nil;
    if (plane == 0) return res_backing_buf(obj, outOff);
    @try {
        if ([obj respondsToSelector:@selector(auxiliaryPlanes)]) {
            id raw = ((id (*)(id, SEL))objc_msgSend)(obj, @selector(auxiliaryPlanes));
            if ([raw isKindOfClass:[NSArray class]]) {
                for (id ap in (NSArray *)raw) {
                    if ([ap respondsToSelector:@selector(planeType)] &&
                        ((NSInteger (*)(id, SEL))objc_msgSend)(ap, @selector(planeType)) == plane) {
                        id b = [ap respondsToSelector:@selector(buffer)]
                            ? ((id (*)(id, SEL))objc_msgSend)(ap, @selector(buffer)) : nil;
                        if (b && [b conformsToProtocol:@protocol(MTLBuffer)]) {
                            if (outOff && [ap respondsToSelector:@selector(bufferOffset)])
                                *outOff = ((NSUInteger (*)(id, SEL))objc_msgSend)(ap, @selector(bufferOffset));
                            return (id<MTLBuffer>)b;
                        }
                    }
                }
            }
        }
    } @catch (NSException *ex) {}
    return nil;
}
static void __attribute__((unused)) register_tensor_buffers(id tensor) {
    if (!tensor) return;
    NSUInteger off = 0;
    id<MTLBuffer> b = res_backing_buf(tensor, &off);
    if (b) register_buffer(b);
    @try {
        if ([tensor respondsToSelector:@selector(auxiliaryPlanes)]) {
            id raw = ((id (*)(id, SEL))objc_msgSend)(tensor, @selector(auxiliaryPlanes));
            if ([raw isKindOfClass:[NSArray class]]) {
                for (id ap in (NSArray *)raw) {
                    id ab = [ap respondsToSelector:@selector(buffer)] ? [ap buffer] : nil;
                    if (ab && [ab conformsToProtocol:@protocol(MTLBuffer)]) register_buffer(ab);
                }
            }
        }
    } @catch (NSException *ex) {}
}
static void blit_copy_tensor_planes(id enc, id src, NSInteger sp, id dst, NSInteger dp) {
    RecEnc *e = enc_state(enc);
    mtl4_blit_op(e);
    if (!e) return;
    NSUInteger srcOff = 0, dstOff = 0;
    id<MTLBuffer> sb = tensor_plane_backing_buf(src, sp, &srcOff);
    id<MTLBuffer> db = tensor_plane_backing_buf(dst, dp, &dstOff);
    if (!sb && !db) return;
    if (sb) register_buffer(sb);
    if (db) { register_buffer(db); touch(e->cb, db); }
    NSUInteger slen = (sb && sb.length > srcOff) ? (sb.length - srcOff) : 0;
    NSUInteger dlen = (db && db.length > dstOff) ? (db.length - dstOff) : 0;
    NSUInteger nbytes = (slen && dlen) ? MIN(slen, dlen) : (slen ?: dlen);
    if (!g_events_on) return;
    NSMutableDictionary *ev = [@{@"op": @"tensor_copy", @"size": @(nbytes)} mutableCopy];
    if (sb) { ev[@"src"] = bref(sb); ev[@"src_off"] = @(srcOff); }
    if (db) { ev[@"dst"] = bref(db); ev[@"dst_off"] = @(dstOff); }
    enc_event(enc, @"blit", ev);
}
static NSUInteger tex_copy_bytes(NSUInteger bpr, NSUInteger bpi, MTLSize sz, id<MTLBuffer> fallback, NSUInteger off) {
    NSUInteger n = bpi ? bpi * (sz.depth ?: 1) : (bpr * (sz.height ?: 1) * (sz.depth ?: 1));
    if (!n && fallback && fallback.length > off) n = fallback.length - off;
    return n;
}
// A texture or tensor blit copying from `src` to `dst`: resolves buffer-backed textures and
// tensors to their underlying MTLBuffers and emits a named "blit" event for hazard ordering.
static void blit_copy_res(id enc, id src, NSUInteger so, id dst, NSUInteger dof, NSUInteger sz) {
    RecEnc *e = enc_state(enc);
    mtl4_blit_op(e);
    if (!e) return;
    NSUInteger srcOff = so, dstOff = dof;
    id<MTLBuffer> sb = res_backing_buf(src, &srcOff);
    id<MTLBuffer> db = res_backing_buf(dst, &dstOff);
    id st = (!sb && src && [src conformsToProtocol:@protocol(MTLTexture)]) ? root_tex(src) : nil;
    id dt = (!db && dst && [dst conformsToProtocol:@protocol(MTLTexture)]) ? root_tex(dst) : nil;
    if (!sb && !db && !st && !dt) return;
    if (sb) register_buffer(sb);
    if (db) { register_buffer(db); touch(e->cb, db); }
    NSUInteger nbytes = sz;
    if (!nbytes) {
        NSUInteger slen = (sb && sb.length > srcOff) ? (sb.length - srcOff) : 0;
        NSUInteger dlen = (db && db.length > dstOff) ? (db.length - dstOff) : 0;
        nbytes = (slen && dlen) ? MIN(slen, dlen) : (slen ?: dlen);
        if (!nbytes && (st || dt)) nbytes = 1;
    }
    if (!g_events_on) return;
    NSMutableDictionary *ev = [@{@"op": @"tex_copy", @"size": @(nbytes)} mutableCopy];
    if (sb) { ev[@"src"] = bref(sb); ev[@"src_off"] = @(srcOff); }
    else if (st) { ev[@"src"] = tex_ref(st); ev[@"src_off"] = @0; }
    if (db) { ev[@"dst"] = bref(db); ev[@"dst_off"] = @(dstOff); }
    else if (dt) { ev[@"dst"] = tex_ref(dt); ev[@"dst_off"] = @0; }
    enc_event(enc, @"blit", ev);
}
// Texture copies of a blit encoder, and of a Metal 4 compute encoder (the same selectors).
static void hook_texture_blits(Class c) {
    HOOK(c, "copyFromTexture:sourceSlice:sourceLevel:sourceOrigin:sourceSize:toTexture:destinationSlice:destinationLevel:destinationOrigin:",
         ^void(id self, id src, NSUInteger ss, NSUInteger sl, MTLOrigin so, MTLSize sz, id dst, NSUInteger ds, NSUInteger dl, MTLOrigin dor) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, 0, 0);
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, MTLOrigin, MTLSize, id, NSUInteger, NSUInteger, MTLOrigin))_o)(self, _s, src, ss, sl, so, sz, dst, ds, dl, dor);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTexture:sourceSlice:sourceLevel:toTexture:destinationSlice:destinationLevel:sliceCount:levelCount:",
         ^void(id self, id src, NSUInteger ss, NSUInteger sl, id dst, NSUInteger ds, NSUInteger dl, NSUInteger sc, NSUInteger lc) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, 0, 0);
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, id, NSUInteger, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, src, ss, sl, dst, ds, dl, sc, lc);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTexture:toTexture:", ^void(id self, id src, id dst) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, 0, 0);
        ((void (*)(id, SEL, id, id))_o)(self, _s, src, dst);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromBuffer:sourceOffset:sourceBytesPerRow:sourceBytesPerImage:sourceSize:toTexture:destinationSlice:destinationLevel:destinationOrigin:",
         ^void(id self, id src, NSUInteger so, NSUInteger bpr, NSUInteger bpi, MTLSize sz, id dst, NSUInteger ds, NSUInteger dl, MTLOrigin dor) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, so, dst, 0, tex_copy_bytes(bpr, bpi, sz, src, so));
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, NSUInteger, MTLSize, id, NSUInteger, NSUInteger, MTLOrigin))_o)(self, _s, src, so, bpr, bpi, sz, dst, ds, dl, dor);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromBuffer:sourceOffset:sourceBytesPerRow:sourceBytesPerImage:sourceSize:toTexture:destinationSlice:destinationLevel:destinationOrigin:options:",
         ^void(id self, id src, NSUInteger so, NSUInteger bpr, NSUInteger bpi, MTLSize sz, id dst, NSUInteger ds, NSUInteger dl, MTLOrigin dor, NSUInteger opt) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, so, dst, 0, tex_copy_bytes(bpr, bpi, sz, src, so));
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, NSUInteger, MTLSize, id, NSUInteger, NSUInteger, MTLOrigin, NSUInteger))_o)(self, _s, src, so, bpr, bpi, sz, dst, ds, dl, dor, opt);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTexture:sourceSlice:sourceLevel:sourceOrigin:sourceSize:toBuffer:destinationOffset:destinationBytesPerRow:destinationBytesPerImage:",
         ^void(id self, id src, NSUInteger ss, NSUInteger sl, MTLOrigin so, MTLSize sz, id dst, NSUInteger dof, NSUInteger bpr, NSUInteger bpi) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, dof, tex_copy_bytes(bpr, bpi, sz, dst, dof));
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, MTLOrigin, MTLSize, id, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, src, ss, sl, so, sz, dst, dof, bpr, bpi);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTexture:sourceSlice:sourceLevel:sourceOrigin:sourceSize:toBuffer:destinationOffset:destinationBytesPerRow:destinationBytesPerImage:options:",
         ^void(id self, id src, NSUInteger ss, NSUInteger sl, MTLOrigin so, MTLSize sz, id dst, NSUInteger dof, NSUInteger bpr, NSUInteger bpi, NSUInteger opt) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, dof, tex_copy_bytes(bpr, bpi, sz, dst, dof));
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, MTLOrigin, MTLSize, id, NSUInteger, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, src, ss, sl, so, sz, dst, dof, bpr, bpi, opt);
        ENC_LEAVE;
    });
    HOOK(c, "generateMipmapsForTexture:", ^void(id self, id t) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, t, 0, t, 0, 0);
        ((void (*)(id, SEL, id))_o)(self, _s, t);
        ENC_LEAVE;
    });
}

// The end and the fences of a compute or blit encoder (airlean/hazard/).
static void hook_encoder_order(Class c) {
    HOOK(c, "endEncoding", ^void(id self) {
        ENC_ENTER(_n);
        if (outer) enc_event(self, @"end", nil);
        ((void (*)(id, SEL))_o)(self, _s);
        ENC_LEAVE;
    });
    HOOK(c, "updateFence:", ^void(id self, id f) {
        ENC_ENTER(_n);
        if (outer && f) enc_event(self, @"fence_update", @{@"fence": @(obj_uid(f))});
        ((void (*)(id, SEL, id))_o)(self, _s, f);
        ENC_LEAVE;
    });
    HOOK(c, "waitForFence:", ^void(id self, id f) {
        ENC_ENTER(_n);
        if (outer && f) enc_event(self, @"fence_wait", @{@"fence": @(obj_uid(f))});
        ((void (*)(id, SEL, id))_o)(self, _s, f);
        ENC_LEAVE;
    });
    HOOK(c, "barrierAfterQueueStages:beforeStages:", ^void(id self, NSUInteger afterQ, NSUInteger before) {
        ENC_ENTER(_n);
        if (outer)
            enc_event(self, @"q_barrier", @{@"kind": @"consumer", @"after": @(afterQ), @"before": @(before), @"vis": @1});
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, afterQ, before);
        ENC_LEAVE;
    });
}
// Commands of a blit encoder, and of a Metal 4 compute encoder, that change indirect commands
// on the GPU.
static void hook_icb_blits(Class c) {
    HOOK(c, "resetCommandsInBuffer:withRange:", ^void(id self, id icb, NSRange rg) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            icb_gpu_changed(icb, rg);
            RecICB *is = icb_state(icb);
            if (is && rg.length) {
                LOCK;
                if (rg.location == 0 && rg.length >= is->maxCount) {
                    is->gpuWritten = NO;
                    is->postWriteBlit = NO;
                    is->hasIcbCopy = NO;
                    [is->producerSeqs removeAllObjects];
                } else if (is->gpuWritten) {
                    is->postWriteBlit = YES;
                }
                UNLOCK;
            }
            mtl4_blit_op(e);
            if (g_events_on && e && icb && rg.length) {
                emit(@{@"ev": @"blit", @"op": @"icb_reset", @"enc": @(e->eid),
                       @"cb": @(e->cb ? e->cb->cbid : 0),
                       @"dst": icb_ref(icb), @"dst_off": @(rg.location), @"size": @(rg.length)});
            }
        }
        ((void (*)(id, SEL, id, NSRange))_o)(self, _s, icb, rg);
        ENC_LEAVE;
    });
    HOOK(c, "copyIndirectCommandBuffer:sourceRange:destination:destinationIndex:", ^void(id self, id src, NSRange rg, id dst, NSUInteger di) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            icb_gpu_changed(dst, NSMakeRange(di, rg.length));
            RecICB *ds = icb_state(dst);
            if (ds && rg.length) {
                LOCK;
                ds->hasIcbCopy = YES;
                if (ds->gpuWritten) ds->postWriteBlit = YES;
                UNLOCK;
            }
            mtl4_blit_op(e);
            if (g_events_on && e && rg.length && (src || dst)) {
                NSMutableDictionary *ev = [@{@"ev": @"blit", @"op": @"icb_copy", @"enc": @(e->eid),
                                             @"cb": @(e->cb ? e->cb->cbid : 0), @"size": @(rg.length)} mutableCopy];
                if (src) { ev[@"src"] = icb_ref(src); ev[@"src_off"] = @(rg.location); }
                if (dst) { ev[@"dst"] = icb_ref(dst); ev[@"dst_off"] = @(di); }
                emit(ev);
            }
        }
        ((void (*)(id, SEL, id, NSRange, id, NSUInteger))_o)(self, _s, src, rg, dst, di);
        ENC_LEAVE;
    });
    HOOK(c, "optimizeIndirectCommandBuffer:withRange:", ^void(id self, id icb, NSRange rg) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            icb_gpu_changed(icb, rg);
            mtl4_blit_op(e);
            if (g_events_on && e && icb && rg.length) {
                emit(@{@"ev": @"blit", @"op": @"icb_optimize", @"enc": @(e->eid),
                       @"cb": @(e->cb ? e->cb->cbid : 0),
                       @"dst": icb_ref(icb), @"dst_off": @(rg.location), @"size": @(rg.length)});
            }
        }
        ((void (*)(id, SEL, id, NSRange))_o)(self, _s, icb, rg);
        ENC_LEAVE;
    });
}

// --------------------------------------------------------------------------- compute encoder
static void hook_compute_encoder_class(Class c) {
    CLAIM_GUARD(@"compute_encoder", c);
    hook_texture_bindings(c);
    hook_encoder_order(c);
    HOOK(c, "setComputePipelineState:", ^void(id self, id pso) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e) e->pso = pso; }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        ENC_LEAVE;
    });
    HOOK(c, "setBuffer:offset:atIndex:", ^void(id self, id b, NSUInteger off, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) set_buf(self, b, off, NOSTRIDE, idx);
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, b, off, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setBuffer:offset:attributeStride:atIndex:", ^void(id self, id b, NSUInteger off, NSUInteger st, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) set_buf(self, b, off, st, idx);
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, b, off, st, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *offs, NSRange rg) {
        ENC_ENTER(_n);
        if (outer && rg.location < MAXB) {
            NSUInteger lim = MIN(rg.length, MAXB - rg.location);
            for (NSUInteger i = 0; i < lim; i++) set_buf(self, bs ? bs[i] : nil, offs ? offs[i] : 0, NOSTRIDE, rg.location + i);
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, offs, rg);
        ENC_LEAVE;
    });
    HOOK(c, "setBuffers:offsets:attributeStrides:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *offs, const NSUInteger *strides, NSRange rg) {
        ENC_ENTER(_n);
        if (outer && rg.location < MAXB) {
            NSUInteger lim = MIN(rg.length, MAXB - rg.location);
            for (NSUInteger i = 0; i < lim; i++) set_buf(self, bs ? bs[i] : nil, offs ? offs[i] : 0, strides ? strides[i] : NOSTRIDE, rg.location + i);
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, const NSUInteger *, NSRange))_o)(self, _s, bs, offs, strides, rg);
        ENC_LEAVE;
    });
    HOOK(c, "setBufferOffset:atIndex:", ^void(id self, NSUInteger off, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e && idx < MAXB) e->offs[idx] = off; }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, off, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setBufferOffset:attributeStride:atIndex:", ^void(id self, NSUInteger off, NSUInteger st, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e && idx < MAXB) { e->offs[idx] = off; e->strides[idx] = st; } }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, off, st, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setBytes:length:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) set_bytes(self, p, len, NOSTRIDE, idx);
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setBytes:length:attributeStride:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger st, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) set_bytes(self, p, len, st, idx);
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, p, len, st, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setThreadgroupMemoryLength:atIndex:", ^void(id self, NSUInteger len, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e && idx < MAXB) { e->tgmem[idx] = len; e->tgset[idx] = YES; } }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, len, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setTexture:atIndex:", ^void(id self, id t, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) bind_texture(self, t, idx);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, t, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setVisibleFunctionTable:atBufferIndex:", ^void(id self, id t, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) vft_bind(enc_state(self), t, idx);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, t, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setVisibleFunctionTables:withBufferRange:", ^void(id self, const __unsafe_unretained id *ts, NSRange range) {
        ENC_ENTER(_n);
        if (outer && range.location < MAXB) {
            NSUInteger lim = MIN(range.length, MAXB - range.location);
            for (NSUInteger i = 0; i < lim; i++) vft_bind(enc_state(self), ts ? ts[i] : nil, range.location + i);
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, ts, range);
        ENC_LEAVE;
    });
    HOOK(c, "setIntersectionFunctionTable:atBufferIndex:", ^void(id self, id t, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) rt_bind(self, t, idx);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, t, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setIntersectionFunctionTables:withBufferRange:", ^void(id self, const __unsafe_unretained id *ts, NSRange range) {
        ENC_ENTER(_n);
        if (outer && range.location < MAXB) {
            NSUInteger lim = MIN(range.length, MAXB - range.location);
            for (NSUInteger i = 0; i < lim; i++) rt_bind(self, ts ? ts[i] : nil, range.location + i);
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, ts, range);
        ENC_LEAVE;
    });
    HOOK(c, "setAccelerationStructure:atBufferIndex:", ^void(id self, id a, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) rt_bind_accel(self, a, idx);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, a, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setStageInRegion:", ^void(id self, MTLRegion rg) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e) e->stageIn = YES; }
        ((void (*)(id, SEL, MTLRegion))_o)(self, _s, rg);
        ENC_LEAVE;
    });
    HOOK(c, "setStageInRegionWithIndirectBuffer:indirectBufferOffset:", ^void(id self, id ib, NSUInteger off) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e) e->stageIn = YES; }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, ib, off);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreadgroups:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) record_dispatch(self, @"threadgroups", g, t, nil);
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreads:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) record_dispatch(self, @"threads", g, t, nil);
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreadgroupsWithIndirectBuffer:indirectBufferOffset:threadsPerThreadgroup:", ^void(id self, id<MTLBuffer> ib, NSUInteger off, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) {
            emit_indirect_read(self, @"indirect_args", ib, off, 12);
            // Resolve the grid from the indirect buffer when its contents are already final.
            RecEnc *e = enc_state(self);
            BOOL dirty = is_dirty(ib) || waits_pending() || enqueued_ahead(e ? e->cb : nil);
            if (!dirty && cpu_visible(ib) && ib.length >= 12 && off <= ib.length - 12) {
                uint32_t g[3];
                int gsup = guard_suppress_push();
                memcpy(g, (const uint8_t *)ib.contents + off, 12);
                guard_suppress_pop(gsup);
                uint64_t h = snap_hash((const uint8_t *)g, 12);
                t_seq_out = -1;
                record_dispatch(self, @"threadgroups", MTLSizeMake(g[0], g[1], g[2]), t, @"indirect(resolved-at-encode)");
                if (e && e->cb && t_seq_out >= 0) {
                    NSArray *chk = @[@(t_seq_out), wbox(ib), @(off), @(12), @(h), @"*indirect*"];
                    LOCK; [e->cb->checks addObject:chk]; UNLOCK;
                }
            } else {
                t_ind = ib;
                t_ind_off = off;
                record_dispatch(self, @"indirect", MTLSizeMake(0, 0, 0), t, @"indirect(unresolved)");
                t_ind = nil;
            }
            if (e) touch(e->cb, ib);
        }
        ((void (*)(id, SEL, id, NSUInteger, MTLSize))_o)(self, _s, ib, off, t);
        ENC_LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:withRange:", ^void(id self, id icb, NSRange rg) {
        ENC_ENTER(_n);
        if (outer) (void)execute_icb(self, icb, rg, @"range");
        ((void (*)(id, SEL, id, NSRange))_o)(self, _s, icb, rg);
        ENC_LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:indirectBuffer:indirectBufferOffset:", ^void(id self, id icb, id<MTLBuffer> ib, NSUInteger off) {
        ENC_ENTER(_n);
        if (outer) {
            if (ib) emit_indirect_read(self, @"icb_range", ib, off, 8);
            // the range (location, length as uint32) comes from a GPU buffer: usable when final
            RecEnc *e = enc_state(self);
            RecICB *s = icb_state(icb);
            BOOL resolved = NO;
            if (ib && s && !is_dirty(ib) && !waits_pending() && !enqueued_ahead(e ? e->cb : nil)
                && cpu_visible(ib) && ib.length >= 8 && off <= ib.length - 8) {
                uint32_t rv[2];
                int gsup = guard_suppress_push();
                memcpy(rv, (const uint8_t *)ib.contents + off, 8);
                guard_suppress_pop(gsup);
                if (rv[0] <= s->maxCount && rv[1] <= s->maxCount - rv[0] && rv[1] > 0) {
                    uint64_t h = snap_hash((const uint8_t *)rv, 8);
                    NSArray *icbSeqs = execute_icb(self, icb, NSMakeRange(rv[0], rv[1]), @"indirect-range");
                    if (e) touch(e->cb, ib);
                    if (e && e->cb && icbSeqs.count) {
                        LOCK;
                        for (NSNumber *sq in icbSeqs)
                            [e->cb->checks addObject:@[sq, wbox(ib), @(off), @(8), @(h), @"*indirect*"]];
                        UNLOCK;
                    }
                    resolved = YES;
                }
            }
            if (!resolved) {
                if (ib) execute_icb_pending(self, icb, ib, off);
                else note_unsupported(@"executeCommandsInBuffer with a GPU-written range (not recorded)");
            }
        }
        ((void (*)(id, SEL, id, id, NSUInteger))_o)(self, _s, icb, ib, off);
        ENC_LEAVE;
    });
    HOOK(c, "useResource:usage:", ^void(id self, id r, NSUInteger u) {
        ENC_ENTER(_n);
        if (outer && r) {
            RecEnc *e = enc_state(self);
            if (e) {
                [e->used addObject:r];
                NSString *rid = buf_id(r);
                e->usedUsage[rid] = @([e->usedUsage[rid] unsignedIntegerValue] | u);
            }
            residency_late(e);
            if ([r conformsToProtocol:@protocol(MTLBuffer)]) register_buffer(r);
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, r, u);
        ENC_LEAVE;
    });
    HOOK(c, "useResources:count:usage:", ^void(id self, const __unsafe_unretained id *rs, NSUInteger n, NSUInteger u) {
        ENC_ENTER(_n);
        if (outer && rs && n) {
            RecEnc *e = enc_state(self);
            BOOL added = NO;
            for (NSUInteger i = 0; i < n; i++) {
                if (!rs[i]) continue;
                added = YES;
                if (e) {
                    [e->used addObject:rs[i]];
                    NSString *rid = buf_id(rs[i]);
                    e->usedUsage[rid] = @([e->usedUsage[rid] unsignedIntegerValue] | u);
                }
                if ([rs[i] conformsToProtocol:@protocol(MTLBuffer)]) register_buffer(rs[i]);
            }
            if (added) residency_late(e);
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger, NSUInteger))_o)(self, _s, rs, n, u);
        ENC_LEAVE;
    });
    HOOK(c, "useHeap:", ^void(id self, id h) {
        ENC_ENTER(_n);
        if (outer && h) {
            RecEnc *e = enc_state(self);
            if (e) { e->heaps = YES; [e->usedHeaps addObject:h]; }
            residency_late(e);
        }
        ((void (*)(id, SEL, id))_o)(self, _s, h);
        ENC_LEAVE;
    });
    HOOK(c, "useHeaps:count:", ^void(id self, const __unsafe_unretained id *hs, NSUInteger n) {
        ENC_ENTER(_n);
        if (outer && hs && n) {
            RecEnc *e = enc_state(self);
            BOOL added = NO;
            for (NSUInteger i = 0; i < n; i++) {
                if (!hs[i]) continue;
                added = YES;
                if (e) [e->usedHeaps addObject:hs[i]];
            }
            if (added) {
                if (e) e->heaps = YES;
                residency_late(e);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, hs, n);
        ENC_LEAVE;
    });
    // ---- ordering inside / across encoders (airlean/hazard/)
    HOOK(c, "memoryBarrierWithScope:", ^void(id self, NSUInteger scope) {
        ENC_ENTER(_n);
        if (outer) enc_event(self, @"barrier", @{@"scope": @(scope)});
        RecEnc *e = outer && (scope & MTLBarrierScopeBuffers) ? enc_state(self) : nil;
        if (e && e->concurrent) { LOCK; e->group = [NSMutableArray array]; UNLOCK; }
        ((void (*)(id, SEL, NSUInteger))_o)(self, _s, scope);
        ENC_LEAVE;
    });
    HOOK(c, "memoryBarrierWithResources:count:", ^void(id self, const __unsafe_unretained id *rs, NSUInteger n) {
        ENC_ENTER(_n);
        if (outer) {
            NSMutableArray *refs = [NSMutableArray array];
            if (rs) {
                for (NSUInteger i = 0; i < n; i++) {
                    if (!rs[i]) continue;
                    id<MTLBuffer> bb = res_backing_buf(rs[i], NULL);
                    if (bb) [refs addObject:bref(bb)];
                    else if ([rs[i] conformsToProtocol:@protocol(MTLTexture)]) [refs addObject:tex_ref(rs[i])];
                    else [refs addObject:bref(rs[i])];
                }
            }
            enc_event(self, @"barrier", @{@"resources": refs});
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rs, n);
        ENC_LEAVE;
    });
}

// --------------------------------------------------------------------------- blit encoder
static void blit_touch(id enc, id buf) {
    RecEnc *e = enc_state(enc);
    if (e) touch(e->cb, buf);
}
static void hook_blit_encoder_class(Class c) {
    CLAIM_GUARD(@"blit_encoder", c);
    hook_texture_blits(c);
    hook_icb_blits(c);
    hook_encoder_order(c);
    HOOK(c, "copyFromBuffer:sourceOffset:toBuffer:destinationOffset:size:", ^void(id self, id src, NSUInteger so, id dst, NSUInteger dof, NSUInteger sz) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            if (e && src) touch_read(e->cb, src);
            blit_touch(self, dst);
            if (g_events_on) enc_event(self, @"blit", @{@"op": @"copy", @"src": bref(src), @"src_off": @(so),
                                                        @"dst": bref(dst), @"dst_off": @(dof), @"size": @(sz)});
        }
        ((void (*)(id, SEL, id, NSUInteger, id, NSUInteger, NSUInteger))_o)(self, _s, src, so, dst, dof, sz);
        ENC_LEAVE;
    });
    HOOK(c, "fillBuffer:range:value:", ^void(id self, id buf, NSRange rg, uint8_t v) {
        ENC_ENTER(_n);
        if (outer) {
            blit_touch(self, buf);
            if (g_events_on) enc_event(self, @"blit", @{@"op": @"fill", @"dst": bref(buf), @"dst_off": @(rg.location),
                                                        @"size": @(rg.length), @"value": @(v)});
        }
        ((void (*)(id, SEL, id, NSRange, uint8_t))_o)(self, _s, buf, rg, v);
        ENC_LEAVE;
    });
    HOOK(c, "resolveCounters:inRange:destinationBuffer:destinationOffset:", ^void(id self, id sb, NSRange rg, id<MTLBuffer> dst, NSUInteger dof) {
        ENC_ENTER(_n);
        if (outer && dst) {
            register_buffer(dst);
            blit_touch(self, dst);
            NSUInteger sz = (dst.length > dof) ? (dst.length - dof) : 0;
            if (g_events_on) enc_event(self, @"blit", @{@"op": @"resolve_counters", @"dst": bref(dst),
                                                        @"dst_off": @(dof), @"size": @(sz)});
        }
        ((void (*)(id, SEL, id, NSRange, id, NSUInteger))_o)(self, _s, sb, rg, dst, dof);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTensor:sourceOrigin:sourceDimensions:toTensor:destinationOrigin:destinationDimensions:",
         ^void(id self, id src, id so, id sd, id dst, id dor, id dd) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, 0, 0);
        ((void (*)(id, SEL, id, id, id, id, id, id))_o)(self, _s, src, so, sd, dst, dor, dd);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTensor:sourceOrigin:sourceDimensions:sourcePlane:toTensor:destinationOrigin:destinationDimensions:destinationPlane:",
         ^void(id self, id src, id so, id sd, NSInteger sp, id dst, id dor, id dd, NSInteger dp) {
        ENC_ENTER(_n);
        if (outer) blit_copy_tensor_planes(self, src, sp, dst, dp);
        ((void (*)(id, SEL, id, id, id, NSInteger, id, id, id, NSInteger))_o)(self, _s, src, so, sd, sp, dst, dor, dd, dp);
        ENC_LEAVE;
    });
}

// --------------------------------------------------------------------------- Metal 4
// Metal 4. Command buffers come from the device; each
// beginCommandBufferWithAllocator: starts a new recorded command buffer, and they are committed
// in batches to an MTL4CommandQueue. An MTL4ComputeCommandEncoder takes its buffer bindings from
// an argument table (MTL4ArgumentTable: a GPU address per index) whose contents Metal snapshots
// at each dispatch. The recorder does the same and maps each address to a buffer through the
// buffer registry (lookup_gpu_address), so the launch is recorded like a direct one ("mtl4" in
// its origin). An address the registry does not know, or a resource bound by MTLResourceID at a
// buffer index, makes the launch not modelled ("(unsupported)"); so do textures and samplers
// ("textures"). Pipelines built by an MTL4Compiler get provenance like the device's (library
// source, function name, constants); linked functions make them not modelled.
// Snapshot validity: what a Metal 4 command buffer binds, copies or fills is pending memory from
// encode time until it completes. The recorder learns that from a shared event of its own per
// queue, signalled on the program's queue right after each commit (a queue's
// signalEvent:value: runs "after all GPU work prior to this point is complete",
// MTL4CommandQueue.h). A queue's waitForEvent:value: is an unsatisfied wait (waits_pending) until
// the event reaches the value. No GPU-side snapshots: bindings whose bytes are not final at
// encode time have no data, except indirect arguments (below).
// GPU-written indirect arguments (dispatch...WithIndirectBuffer:) are copied on the GPU right
// before the dispatch (mtl4_copy) and the reader takes the grid from the copy, as in Metal 3,
// when the copy ran ordered as the dispatch's own read of them. Metal 4 orders nothing on its
// own: the copy and the dispatch both follow the encoder's earlier barriers, and they run
// unordered with the encoder's commands since its last barrierAfterEncoderStages: from Dispatch
// (and Blit, after a copy or fill) to Dispatch, which their line lists ("unordered", -1 for a
// copy or fill), and with what follows them up to the next such barrier. Memory that other
// command buffers or earlier encoders of this one may still write (mtl4_outside) is ordered
// only by queue barriers, fences and events the recorder does not follow: such a copy is
// "unordered" [-1], so not used.
// Ordering trace: Metal 4 has no automatic hazard tracking and orders work with stage barriers
// and queue-level events, which the hazard checker does not model. So Metal 4 work writes no
// "cb", "enc", "commit", "dispatch", "blit" or "barrier" events (RecEnc.mtl4; "concurrent"
// encoder use is still written): it is in no dispatch-race pair, and the GPU stage
// chains no output into or across it. An "mtl4" event {q} marks a process that created a
// Metal 4 queue: its cross-command-buffer and cross-queue races stay SUSPECT, since ordering
// may run through Metal 4 queue events. Render and machine-learning encoders, and dispatches
// on a command buffer the recorder did not see begin, are not recorded (exit 3).
#if defined(__MAC_26_0) && !defined(AIRLEAN_DISABLE_MTL4)
@interface RecAT : NSObject {
@public
    uint64_t addr[MAXB];          // 0: nothing bound
    NSUInteger strides[MAXB];
    NSMutableDictionary *texRids;     // NSNumber(idx) -> NSNumber(uint64_t gpuResourceID)
    NSMutableDictionary *samplerRids; // NSNumber(idx) -> NSNumber(uint64_t gpuResourceID)
    NSMutableDictionary *resRids;     // NSNumber(idx) -> NSNumber(uint64_t gpuResourceID)
}
@end
@implementation RecAT
@end
@interface RecQ : NSObject {
@public
    id<MTLSharedEvent> ev;        // the recorder's completion event on this queue
    uint64_t value;               // its last signalled value
    os_unfair_lock lock;          // a commit and its signal, in the same order
}
@end
@implementation RecQ
@end
@interface RecM4Batch : NSObject {
@public
    NSArray *cbs;
}
@end
@implementation RecM4Batch
@end
@interface RecM4Opt : NSObject {
@public
    RecM4Batch *pending;
}
@end
@implementation RecM4Opt
@end
static const void *kAT = &kAT;    // on an argument table: its RecAT; on an encoder: its table's
static const void *kArchPath = &kArchPath;  // on an MTL4Archive: NSString file path
static const void *kBinFnProv = &kBinFnProv; // on an MTL4BinaryFunction: provenance dict
static const void *kM4Opt = &kM4Opt;
static MTLSharedEventListener *g_m4lis;

static void hook_mtl4_queue_class(Class c);
static void hook_mtl4_cb_class(Class c);
static void hook_mtl4_encoder_class(Class c);
static void hook_mtl4_table_class(Class c);
static void hook_mtl4_compiler_class(Class c);
static void hook_mtl4_archive_class(Class c);
static void hook_mtl4_commit_options_class(Class c);

static RecM4Opt *m4_opt_state(id opt) {
    if (!opt) return nil;
    LOCK;
    RecM4Opt *o = objc_getAssociatedObject(opt, kM4Opt);
    if (!o) {
        o = [RecM4Opt new];
        objc_setAssociatedObject(opt, kM4Opt, o, OBJC_ASSOCIATION_RETAIN);
    }
    UNLOCK;
    return o;
}

static RecAT *at_state(id t) {
    if (!t) return nil;
    LOCK;
    RecAT *a = objc_getAssociatedObject(t, kAT);
    if (!a) {
        a = [RecAT new];
        a->texRids = [NSMutableDictionary dictionary];
        a->samplerRids = [NSMutableDictionary dictionary];
        a->resRids = [NSMutableDictionary dictionary];
        for (int i = 0; i < MAXB; i++) a->strides[i] = NOSTRIDE;
        objc_setAssociatedObject(t, kAT, a, OBJC_ASSOCIATION_RETAIN);
    }
    UNLOCK;
    return a;
}
static void at_address(id t, uint64_t addr, NSUInteger stride, NSUInteger idx) {
    RecAT *a = at_state(t);
    if (!a || idx >= MAXB) return;
    LOCK;
    a->addr[idx] = addr;
    a->strides[idx] = stride;
    [a->resRids removeObjectForKey:@(idx)];
    UNLOCK;
}
// A resource id (nonzero: bound) at index idx: 0 a buffer index, 1 a texture, 2 a sampler.
static void at_resource(id t, int kind, uint64_t rid, NSUInteger idx) {
    RecAT *a = at_state(t);
    if (!a) return;
    LOCK;
    NSMutableDictionary *m = kind == 0 ? a->resRids : kind == 1 ? a->texRids : a->samplerRids;
    if (rid) m[@(idx)] = @(rid);
    else [m removeObjectForKey:@(idx)];
    if (kind == 0 && idx < MAXB) {
        a->addr[idx] = 0;
        a->strides[idx] = NOSTRIDE;
    }
    UNLOCK;
}

static void mtl4_queue_created(id q) {
    hook_mtl4_queue_class(object_getClass(q));
    RecQ *rq = [RecQ new];
    rq->lock = OS_UNFAIR_LOCK_INIT;
    t_ours = YES;
    rq->ev = [[(id<MTL4CommandQueue>)q device] newSharedEvent];
    t_ours = NO;
    static dispatch_once_t once;
    dispatch_once(&once, ^{ g_m4lis = [MTLSharedEventListener new]; });
    objc_setAssociatedObject(q, kState, rq, OBJC_ASSOCIATION_RETAIN);
    emit(@{@"ev": @"mtl4", @"q": @(obj_uid(q))});
}
static void hook_mtl4_allocator_class(Class c) {
    CLAIM_GUARD(@"mtl4_allocator", c);
    HOOK(c, "reset", ^void(id self) {
        ENTER(_n);
        if (outer && g_events_on && g_live_cbs) {
            long auid = obj_uid(self);
            NSMutableArray *pending = [NSMutableArray array];
            LOCK;
            NSArray *live = g_live_cbs.allObjects;
            UNLOCK;
            for (RecCB *s in live) {
                if (!s->isMtl4 || s->allocUid != auid) continue;
                BOOL comm = atomic_load(&s->committed);
                if (!comm) continue;
                if (!mtl4_cb_completed(s)) {
                    [pending addObject:@[@(s->cbid), @((NSInteger)MTLCommandBufferStatusCommitted), @YES]];
                }
            }
            if (pending.count) {
                emit(@{@"ev": @"allocator_reset", @"uid": @(auid), @"pending": pending});
            }
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
}
static void mtl4_cb_begin(id cb, id alloc) {
    RecCB *s = new_cb_state(cb);
    s->obj = cb;
    s->isMtl4 = YES;
    s->allocUid = alloc ? obj_uid(alloc) : 0;
    s->ready = YES;
    if (alloc) hook_mtl4_allocator_class(object_getClass(alloc));
    LOCK;
    objc_setAssociatedObject(cb, kState, s, OBJC_ASSOCIATION_RETAIN);
    if (g_live_cbs) [g_live_cbs addObject:s];
    UNLOCK;
    emit(@{@"ev": @"cb", @"cb": @(s->cbid), @"q": @0, @"unretained": @1, @"mtl4": @1,
           @"allocator": @(s->allocUid)});
}
static NSArray *mtl4_committing(id q, RecQ *rq, const __unsafe_unretained id *cbs, NSUInteger n) {
    long qid = obj_uid(q);
    BOOL can_track = (rq != nil && rq->ev != nil);
    NSMutableArray *out = [NSMutableArray array];
    for (NSUInteger i = 0; i < n; i++) {
        RecCB *s = cbs[i] ? objc_getAssociatedObject(cbs[i], kState) : nil;
        if (!s || atomic_exchange(&s->committed, YES)) continue;
        if (can_track) cb_active(s);
        LOCK; s->qid = qid; UNLOCK;
        recheck_snapshots(s);
        emit(@{@"ev": @"commit", @"cb": @(s->cbid), @"q": @(qid)});
        if (can_track) {
            if (g_guard) guard_protect_cb(s);
        } else {
            LOCK;
            [s->guardBufs removeAllObjects];
            [s->afters removeAllObjects];
            NSArray *gs = [s->gsnaps copy];
            [s->gsnaps removeAllObjects];
            m4_gsnaps_clear_locked(s);
            UNLOCK;
            drop_gpu_snaps(gs);
            cb_done(s);
        }
        [out addObject:s];
    }
    return out;
}
static void mtl4_committed(id q, RecQ *rq, NSArray *cbs) {
    if (!cbs.count || !rq->ev) return;
    uint64_t v = ++rq->value;
    LOCK;
    for (RecCB *s in cbs) {
        s->doneEv = rq->ev;
        s->doneVal = v;
    }
    UNLOCK;
    t_ours = YES;
    [(id<MTL4CommandQueue>)q signalEvent:rq->ev value:v];
    [rq->ev notifyListener:g_m4lis atValue:v block:^(id<MTLSharedEvent> __unused ev, uint64_t __unused value) {
        atomic_fetch_add(&g_handlers, 1);
        t_depth++;
        for (RecCB *s in cbs) {
            if (g_guard) guard_unprotect_cb(s->cbid, (int)MTLCommandBufferStatusCompleted);
            if (g_events_on) emit(@{@"ev": @"complete", @"cb": @(s->cbid), @"status": @((NSInteger)MTLCommandBufferStatusCompleted)});
            release_touched(s);
            write_gpu_snaps(s, MTLCommandBufferStatusCompleted);
            write_after_snaps(s, MTLCommandBufferStatusCompleted);
            cb_done(s);
        }
        t_depth--;
        atomic_fetch_sub(&g_handlers, 1);
    }];
    t_ours = NO;
}
static void mtl4_encoder_created(id enc, id cb) {
    // Metal 4 dispatches run concurrently unless a barrier orders them
    RecEnc *e = new_enc_state(enc, objc_getAssociatedObject(cb, kState), YES);
    e->mtl4 = YES;
    e->group = [NSMutableArray array];
    if (e->cb) {
        LOCK;
        e->m4prior = [e->cb->touched copy];
        e->cb->activeM4Eid = e->eid;
        UNLOCK;
    }
    objc_setAssociatedObject(enc, kAT, nil, OBJC_ASSOCIATION_RETAIN);
    emit(@{@"ev": @"enc", @"enc": @(e->eid), @"cb": @(e->cb ? e->cb->cbid : 0),
           @"kind": @"compute", @"concurrent": @1, @"mtl4": @1});
    hook_mtl4_encoder_class(object_getClass(enc));
}
// The encoder's bindings at a dispatch: its argument table's addresses mapped to buffers,
// plus textures, samplers, acceleration structures and function tables resolved via gpuResourceID.
// Returns the origin words: "mtl4", and why the launch is not modelled (if any resource or address
// could not be unambiguously resolved).
static NSString *mtl4_bind(id enc, RecEnc *e) {
    RecAT *a = objc_getAssociatedObject(enc, kAT);
    uint64_t addr[MAXB] = {0};
    NSUInteger strides[MAXB];
    NSDictionary *texRids = nil, *smpRids = nil, *resRids = nil;
    BOOL res = NO, unknown = NO, unresolvedTex = NO;
    LOCK;
    for (int i = 0; i < MAXB; i++) { addr[i] = a ? a->addr[i] : 0; strides[i] = a ? a->strides[i] : NOSTRIDE; }
    if (a) {
        texRids = a->texRids.count ? [a->texRids copy] : nil;
        smpRids = a->samplerRids.count ? [a->samplerRids copy] : nil;
        resRids = a->resRids.count ? [a->resRids copy] : nil;
    }
    UNLOCK;
    // Clear prior dispatch non-buffer state so an earlier dispatch on this encoder cannot leak.
    e->texs = nil;
    e->texBufs = nil;
    e->texObjs = nil;
    e->samplers = nil;
    e->textures = NO;
    e->rtSlots = nil;
    e->rtIftSlots = nil;
    e->rtAccels = nil;
    e->rtIft = NO;
    e->tables = NO;
    objc_setAssociatedObject(e, kVftBind, nil, OBJC_ASSOCIATION_RETAIN);
    for (int i = 0; i < MAXB; i++) {
        e->bufs[i] = nil; e->buf_uids[i] = 0; e->bytes[i] = nil; e->offs[i] = 0; e->strides[i] = strides[i];
        if (!addr[i]) continue;
        uint64_t base = 0;
        id<MTLBuffer> b = lookup_gpu_address(addr[i], &base);
        if (!b) { unknown = YES; continue; }
        e->bufs[i] = b;
        e->buf_uids[i] = buf_pend_key_existing(b);
        e->offs[i] = (NSUInteger)(addr[i] - base);
    }
    if (texRids.count) {
        e->texs = [NSMutableDictionary dictionaryWithCapacity:texRids.count];
        for (NSNumber *idxKey in texRids) {
            NSUInteger idx = idxKey.unsignedIntegerValue;
            uint64_t rid = [texRids[idxKey] unsignedLongLongValue];
            id obj = lookup_rid_kind(rid, RID_TEX);
            if (obj && [obj conformsToProtocol:@protocol(MTLTexture)]) {
                id<MTLTexture> tex = (id<MTLTexture>)obj;
                e->texs[idxKey] = texture_dict(tex, idx);
                id tb = texture_buffer(tex);
                if (tb) {
                    if (!e->texBufs) e->texBufs = [NSMapTable strongToWeakObjectsMapTable];
                    [e->texBufs setObject:tb forKey:idxKey];
                    register_buffer(tb);
                } else {
                    id<MTLTexture> rt = root_tex(tex);
                    if (rt) {
                        if (!e->texObjs) e->texObjs = [NSMapTable strongToWeakObjectsMapTable];
                        [e->texObjs setObject:rt forKey:idxKey];
                    }
                }
            } else {
                e->texs[idxKey] = @{@"index": idxKey};
                unresolvedTex = YES;
            }
        }
    }
    if (smpRids.count) {
        e->samplers = [NSMutableIndexSet indexSet];
        for (NSNumber *idxKey in smpRids) {
            [e->samplers addIndex:idxKey.unsignedIntegerValue];
        }
    }
    e->textures = (e->texs.count > 0 || e->samplers.count > 0);
    if (unresolvedTex) note_unsupported(@"compute textures");
    for (NSNumber *idxKey in resRids) {
        NSUInteger idx = idxKey.unsignedIntegerValue;
        uint64_t rid = [resRids[idxKey] unsignedLongLongValue];
        if (idx >= MAXB) { res = YES; continue; }
        id accel = lookup_rid_kind(rid, RID_ACCEL);
        id vft = lookup_rid_kind(rid, RID_VFT);
        id ift = lookup_rid_kind(rid, RID_IFT);
        id other = lookup_rid_kind(rid, RID_OTHER);
        // Only treat a VFT as a candidate for this dispatch if it belongs to this pipeline (or pso unknown).
        if (vft && e->pso) {
            RecVft *rv = objc_getAssociatedObject(vft, kVft);
            if (rv && rv->pso && rv->pso != e->pso) vft = nil;
        }
        int matches = (accel != nil) + (vft != nil) + (ift != nil) + (other != nil);
        if (matches != 1) {
            res = YES;
            continue;
        }
        if (accel) {
            if (!e->rtSlots) e->rtSlots = [NSMutableIndexSet indexSet];
            [e->rtSlots addIndex:idx];
            LOCK;
            NSDictionary *cd = objc_getAssociatedObject(accel, kAccelDesc);
            UNLOCK;
            if (!e->rtAccels) e->rtAccels = [NSMutableDictionary dictionary];
            e->rtAccels[idxKey] = cd ?: @{@"kind": @"unknown"};
        } else if (vft) {
            vft_bind(e, vft, idx);
        } else if (ift) {
            if (!e->rtSlots) e->rtSlots = [NSMutableIndexSet indexSet];
            [e->rtSlots addIndex:idx];
            if (!e->rtIftSlots) e->rtIftSlots = [NSMutableIndexSet indexSet];
            [e->rtIftSlots addIndex:idx];
            e->rtIft = YES;
        } else {
            res = YES;
        }
    }
    NSMutableString *w = [NSMutableString stringWithString:@"mtl4"];
    if (res) [w appendString:@" argument-table-resource(unsupported)"];
    if (unknown) [w appendString:@" unknown-gpu-address(unsupported)"];
    return w;
}
static BOOL mtl4_recorded(RecEnc *e) {
    if (e && e->cb) return YES;
    note_unsupported(@"Metal 4 work on a command buffer begun outside the recorder's hooks: not recorded");
    return NO;
}
static void mtl4_dispatch(id enc, NSString *kind, MTLSize grid, MTLSize tpt, NSString *note) {
    RecEnc *e = enc_state(enc);
    if (!mtl4_recorded(e)) return;
    if (@available(macOS 26.0, *)) {
        LOCK; e->m4stages |= MTLStageDispatch; UNLOCK;
    }
    @autoreleasepool {
        __attribute__((objc_precise_lifetime)) NSString *w = mtl4_bind(enc, e);
        t_m4 = w;
        t_enc = enc;
        __attribute__((objc_precise_lifetime)) NSMutableArray *copies = (g_gpu_on && e->pso && e->cb && e->cb->obj && objc_getAssociatedObject(enc, kATObj))
            ? [NSMutableArray array] : nil;
        t_copies = copies;
        record_dispatch_state(e, kind, grid, tpt, note);
        t_copies = nil;
        t_enc = nil;
        t_m4 = nil;
    }
}
// A copy, fill or indirect command buffer change in a Metal 4 encoder: unordered with its
// dispatches up to a barrier from Blit (mtl4_barrier).
static void mtl4_blit_op(RecEnc *e) {
    if (!e || !e->mtl4) return;
    if (@available(macOS 26.0, *)) {
        LOCK; [e->group addObject:@(-1)]; e->m4stages |= MTLStageBlit; UNLOCK;
    } else {
        LOCK; [e->group addObject:@(-1)]; UNLOCK;
    }
}
// barrierAfterEncoderStages:beforeEncoderStages:visibilityOptions: from all encoded stages
// to Dispatch with memory visibility: the encoder's earlier commands run before its later dispatches.
static void mtl4_barrier(RecEnc *e, NSUInteger after, NSUInteger before, NSUInteger vis) {
    if (@available(macOS 26.0, *)) {
        if (!e || !(before & MTLStageDispatch) ||
            !(vis & (MTL4VisibilityOptionDevice | MTL4VisibilityOptionResourceAlias))) return;
        LOCK;
        if ((e->m4stages & ~after) == 0) {
            e->group = [NSMutableArray array];
            e->m4stages = 0;
        }
        UNLOCK;
    }
}
// May GPU work the recorder cannot order with encoder e's commands write bytes [lo, hi) of
// `b`? Pending work of another command buffer or of an earlier encoder of e's command buffer
// (ordered only by queue barriers, fences and events), an unsatisfied queue wait, or pending
// state the recorder lost.
static BOOL mtl4_outside(RecEnc *e, id<MTLBuffer> b, NSUInteger lo, NSUInteger hi) {
    if (waits_pending()) return YES;
    uint64_t r[4];
    mem_ranges(b, r);
    uint64_t g[2] = {r[0] + lo, r[0] + hi}, c[2] = {r[2] + lo, r[2] + hi};
    LOCK;
    BOOL out = g_pend_lost || g_opaque > 0 || !e->cb;
    for (size_t i = 0; i < g_npend && !out; i++) {
        if (!((r[0] && overlaps(g_pend[i].r, g)) || (r[2] && overlaps(g_pend[i].r + 2, c)))) continue;
        PendingKey pk = {g_pend[i].key, {g_pend[i].r[0], g_pend[i].r[1], g_pend[i].r[2], g_pend[i].r[3]}};
        NSData *dk = [NSData dataWithBytes:&pk length:sizeof pk];
        BOOL mine = [e->cb->touched containsObject:dk];
        out = g_pend[i].n > (mine ? 1 : 0) || [e->m4prior containsObject:dk];
    }
    UNLOCK;
    return out;
}
// Copy `words` uint32 at GPU address `addr` on the GPU in Metal 4 encoder `enc` (state e), right
// before the program's next command, for gpu.jsonl (write_gpu_snaps; seq NSNull: a copy of no
// dispatch, with the line fields `extra`). Metal 4 has no setBytes and no implicit residency: the
// copy kernel (mtlrec_copy4) binds the source and a staging buffer through an argument table of
// the recorder, the staging buffer is resident through a residency set of the recorder on the
// command buffer, and the program's argument table and pipeline are set back. NO when it
// cannot be made (no copy kernel, no table or pipeline of the program to set back, an address
// no buffer has, the staging cap). Its "unordered" seqs: the encoder's group (whole at
// completion), or -1 alone when mtl4_outside.
static NSMutableArray *mtl4_gsnap_entry(RecEnc *e, id seq, id<MTLBuffer> b, NSUInteger off, id<MTLBuffer> st,
                                        NSUInteger n, id group, NSDictionary *extra, id keep) {
    uint64_t rr[4];
    mem_ranges(b, rr);
    NSArray *ri = @[@(e->eid), @(rr[0] ? rr[0] + off : 0), @(rr[0] ? rr[0] + off + n : 0),
                    @(rr[2] ? rr[2] + off : 0), @(rr[2] ? rr[2] + off + n : 0)];
    return [@[seq, buf_id(b), @(off), st, @(n), group ?: (id)[NSNull null], extra ?: (id)[NSNull null], keep, ri] mutableCopy];
}
static void mtl4_restore_enc(id enc, RecEnc *e, id table, BOOL needBarrier) {
    if (@available(macOS 26.0, *)) {
        id<MTL4ComputeCommandEncoder> m = enc;
        @try {
            if (needBarrier)
                [m barrierAfterEncoderStages:MTLStageDispatch beforeEncoderStages:MTLStageDispatch visibilityOptions:MTL4VisibilityOptionDevice];
            if (table) [m setArgumentTable:table];
            if (e->pso) [m setComputePipelineState:e->pso];
        } @catch (NSException *ex) {}
    }
}
static BOOL mtl4_copy(id enc, RecEnc *e, uint64_t addr, NSUInteger words, id seq, NSDictionary *extra) {
    id table = enc ? objc_getAssociatedObject(enc, kATObj) : nil;
    uint64_t base = 0;
    id<MTLBuffer> b = lookup_gpu_address(addr, &base);
    id cbo = e && e->cb ? e->cb->obj : nil;
    NSUInteger n = 4 * words, off = (NSUInteger)(addr - base);
    if (!g_gpu_on || !e || !b || !cbo || words > 8 || n > b.length || off > b.length - n) return NO;
    if (!extra && (!table || !e->pso)) return NO;
    id<MTLDevice> dev = [(id<MTLComputeCommandEncoder>)enc device];
    BOOL prev_ours = t_ours;
    t_depth++;          // our calls pass the hooks through: not recorded, not counted
    t_ours = YES;
    id<MTLComputePipelineState> pso = copy_pipeline_named(dev, @"mtlrec_copy4");
    if (!pso) {
        t_ours = prev_ours;
        t_depth--;
        return NO;
    }
    LOCK;
    if (!g_gpu_inflight_max) g_gpu_inflight_max = inflight_cap(dev);
    unsigned long long next_inflight = 0;
    BOOL ok = !__builtin_add_overflow(g_gpu_inflight, (unsigned long long)n, &next_inflight)
              && next_inflight <= g_gpu_inflight_max;
    if (ok) g_gpu_inflight = next_inflight;
    UNLOCK;
    if (!ok) {
        t_ours = prev_ours;
        t_depth--;
        return NO;
    }
    NSArray *group = mtl4_outside(e, b, off, off + n) ? @[@(-1)] : (t_icb_group ?: e->group);
    BOOL done = NO;
    BOOL changedEnc = NO;
    @try {
        if (@available(macOS 26.0, *)) {
            id<MTLBuffer> st = [dev newBufferWithLength:36 options:MTLResourceStorageModeShared];
            MTL4ArgumentTableDescriptor *ad = [MTL4ArgumentTableDescriptor new];
            ad.maxBufferBindCount = 2;
            id<MTL4ArgumentTable> at = [dev newArgumentTableWithDescriptor:ad error:nil];
            id<MTLResidencySet> rs = [dev newResidencySetWithDescriptor:[MTLResidencySetDescriptor new] error:nil];
            if (st && at && rs) {
                ((uint32_t *)st.contents)[8] = (uint32_t)words;
                [rs addAllocation:st];
                [rs commit];
                [(id<MTL4CommandBuffer>)cbo useResidencySet:rs];
                [at setAddress:addr atIndex:0];
                [at setAddress:st.gpuAddress atIndex:1];
                id<MTL4ComputeCommandEncoder> m = enc;
                changedEnc = YES;
                [m setArgumentTable:at];
                [m setComputePipelineState:pso];
                [m dispatchThreads:MTLSizeMake(words, 1, 1) threadsPerThreadgroup:MTLSizeMake(words, 1, 1)];
                [m barrierAfterEncoderStages:MTLStageDispatch
                         beforeEncoderStages:MTLStageDispatch
                           visibilityOptions:MTL4VisibilityOptionDevice];
                NSMutableArray *entry = mtl4_gsnap_entry(e, seq, b, off, st, n, group, extra, @[at, rs]);
                LOCK; [e->cb->gsnaps addObject:entry]; m4_gsnaps_mark_locked(e->cb); UNLOCK;
                done = YES;
            }
        }
    } @catch (NSException *ex) {
        fprintf(stderr, "[mtlrec] a Metal 4 GPU copy could not be encoded: %s\n", ex.reason.UTF8String ?: "?");
    } @finally {
        if (changedEnc) mtl4_restore_enc(enc, e, table, NO);
    }
    t_ours = prev_ours;
    t_depth--;
    if (!done) { LOCK; g_gpu_inflight -= n; UNLOCK; }
    return done;
}
// Encode planned arbitrary-length Metal 4 GPU snapshots right before the program's dispatch.
static void encode_mtl4_gpu_snapshots(id enc, RecEnc *e, id seq, NSDictionary *extra) {
    NSArray *plans = t_copies;
    t_copies = nil;
    if (!plans.count) return;
    id table = enc ? objc_getAssociatedObject(enc, kATObj) : nil;
    id cbo = e && e->cb ? e->cb->obj : nil;
    if (!e || !e->pso || !table || !cbo) {
        unsigned long long lost = 0;
        for (NSArray *p in plans) lost += [p[2] unsignedLongLongValue];
        LOCK; g_gpu_inflight -= lost; UNLOCK;
        return;
    }
    BOOL prev_ours = t_ours;
    t_depth++;
    t_ours = YES;
    id<MTLDevice> dev = [(id<MTLComputeCommandEncoder>)enc device];
    id<MTLComputePipelineState> pso = copy_pipeline_named(dev, @"mtlrec_copy4_bytes");
    NSMutableArray *done = [NSMutableArray array];
    unsigned long long lost = 0;
    BOOL changedEnc = NO;
    BOOL barrierDone = NO;
    @try {
        id<MTLBuffer> metaBuf = pso ? [dev newBufferWithLength:plans.count * 16 options:MTLResourceStorageModeShared] : nil;
        id<MTLResidencySet> rs = metaBuf ? [dev newResidencySetWithDescriptor:[MTLResidencySetDescriptor new] error:nil] : nil;
        if (pso && metaBuf && rs) {
            if (@available(macOS 26.0, *)) {
                id<MTL4ComputeCommandEncoder> m = enc;
                NSUInteger tg = MIN((NSUInteger)256, pso.maxTotalThreadsPerThreadgroup);
                NSMutableArray *keep = [NSMutableArray arrayWithObjects:rs, metaBuf, nil];
                [rs addAllocation:metaBuf];
                NSMutableArray *encoded = [NSMutableArray array];
                for (NSUInteger ci = 0; ci < plans.count; ci++) {
                    NSArray *p = plans[ci];
                    id<MTLBuffer> b = p[0];
                    NSUInteger start = [p[1] unsignedLongValue], n = [p[2] unsignedLongValue];
                    uint64_t ga = 0;
                    @try { ga = b.gpuAddress; } @catch (NSException *ex) {}
                    if (!ga || n > b.length || start > b.length - n) continue;
                    id<MTLBuffer> st = stage_acquire(dev, n);
                    if (!st) continue;
                    MTL4ArgumentTableDescriptor *ad = [MTL4ArgumentTableDescriptor new];
                    ad.maxBufferBindCount = 3;
                    id<MTL4ArgumentTable> at = [dev newArgumentTableWithDescriptor:ad error:nil];
                    if (!at) continue;
                    uint32_t *mp = (uint32_t *)((uint8_t *)metaBuf.contents + ci * 16);
                    mp[0] = (uint32_t)n;
                    mp[1] = (uint32_t)((ga + start) % 16 == 0);
                    [rs addAllocation:st];
                    [at setAddress:ga + start atIndex:0];
                    [at setAddress:st.gpuAddress atIndex:1];
                    [at setAddress:metaBuf.gpuAddress + ci * 16 atIndex:2];
                    [keep addObject:at];
                    [encoded addObject:@[b, @(start), @(n), st, at]];
                }
                if (encoded.count) {
                    [rs commit];
                    [(id<MTL4CommandBuffer>)cbo useResidencySet:rs];
                    changedEnc = YES;
                    [m setComputePipelineState:pso];
                    for (NSArray *item in encoded) {
                        id<MTLBuffer> b = item[0];
                        NSUInteger start = [item[1] unsignedLongValue], n = [item[2] unsignedLongValue];
                        id<MTLBuffer> st = item[3];
                        id<MTL4ArgumentTable> at = item[4];
                        [m setArgumentTable:at];
                        [m dispatchThreadgroups:MTLSizeMake(((n + 15) / 16 + tg - 1) / tg, 1, 1)
                          threadsPerThreadgroup:MTLSizeMake(tg, 1, 1)];
                        NSArray *group = mtl4_outside(e, b, start, start + n) ? @[@(-1)] : (t_icb_group ?: e->group);
                        [done addObject:mtl4_gsnap_entry(e, seq, b, start, st, n, group, extra, keep)];
                    }
                    [m barrierAfterEncoderStages:MTLStageDispatch
                             beforeEncoderStages:MTLStageDispatch
                               visibilityOptions:MTL4VisibilityOptionDevice];
                    barrierDone = YES;
                }
            }
        }
    } @catch (NSException *ex) {
        fprintf(stderr, "[mtlrec] a Metal 4 GPU snapshot could not be encoded: %s\n", ex.reason.UTF8String ?: "?");
    } @finally {
        if (changedEnc) mtl4_restore_enc(enc, e, table, done.count && !barrierDone);
        t_ours = prev_ours;
        t_depth--;
    }
    for (NSArray *p in plans) lost += [p[2] unsignedLongLongValue];
    for (NSArray *g in done) lost -= [g[4] unsignedLongLongValue];
    LOCK;
    g_gpu_inflight -= lost;
    if (done.count) { [e->cb->gsnaps addObjectsFromArray:done]; m4_gsnaps_mark_locked(e->cb); }
    UNLOCK;
}
// `n` uint32 at GPU address `addr` (indirect arguments) when their encode-time bytes are final;
// callers touch the buffer after snapshotting the command's own bindings.
static const uint32_t *mtl4_args_info(id enc, uint64_t addr, NSUInteger n, id<MTLBuffer> *outBuf, NSUInteger *outOff) {
    uint64_t base = 0;
    id<MTLBuffer> b = lookup_gpu_address(addr, &base);
    if (!b) return NULL;
    RecEnc *e = enc_state(enc);
    BOOL final = !is_dirty(b) && !waits_pending() && !enqueued_ahead(e ? e->cb : nil)
                 && cpu_visible(b) && n <= b.length / 4 && (addr - base) <= b.length - 4 * n;
    if (!final) return NULL;
    if (outBuf) *outBuf = b;
    if (outOff) *outOff = (NSUInteger)(addr - base);
    return (const uint32_t *)((const uint8_t *)b.contents + (addr - base));
}
static void mtl4_indirect(id enc, uint64_t addr, MTLSize tpt, BOOL threads) {
    id<MTLBuffer> ib = nil;
    NSUInteger ioff = 0;
    NSUInteger n = threads ? 6 : 3;
    uint64_t base = 0;
    id<MTLBuffer> ab = lookup_gpu_address(addr, &base);
    if (ab) emit_indirect_read(enc, @"indirect_args", ab, (NSUInteger)(addr - base), 4 * n);
    const uint32_t *g = mtl4_args_info(enc, addr, n, &ib, &ioff);
    if (!g) {
        t_ind4 = addr;            // copied on the GPU (record_dispatch_state, mtl4_copy)
        t_ind4_threads = threads;
        mtl4_dispatch(enc, @"indirect", MTLSizeMake(0, 0, 0), tpt, @"indirect(unresolved)");
        t_ind4 = 0;
        RecEnc *e = enc_state(enc);
        if (e && ab) touch(e->cb, ab);
    } else {
        uint32_t gv[6] = {0};
        int gsup = guard_suppress_push();
        memcpy(gv, g, 4 * n);
        guard_suppress_pop(gsup);
        uint64_t h = snap_hash((const uint8_t *)gv, 4 * n);
        t_seq_out = -1;
        mtl4_dispatch(enc, threads ? @"threads" : @"threadgroups", MTLSizeMake(gv[0], gv[1], gv[2]),
                      threads ? MTLSizeMake(gv[3], gv[4], gv[5]) : tpt, @"indirect(resolved-at-encode)");
        RecEnc *e = enc_state(enc);
        if (e && e->cb && ib && t_seq_out >= 0) {
            NSArray *c = @[@(t_seq_out), wbox(ib), @(ioff), @(4 * n), @(h), @"*indirect*"];
            LOCK; [e->cb->checks addObject:c]; UNLOCK;
        }
        if (e && (ib ?: ab)) touch(e->cb, ib ?: ab);
    }
}
static NSArray *mtl4_execute(id enc, id icb, NSRange rg, NSString *how) {
    RecEnc *e = enc_state(enc);
    if (!mtl4_recorded(e)) return nil;
    NSArray *icbSeqs = nil;
    @autoreleasepool {
        __attribute__((objc_precise_lifetime)) NSString *w = mtl4_bind(enc, e);
        t_m4 = w;
        icbSeqs = execute_icb(enc, icb, rg, how);
        t_m4 = nil;
    }
    return icbSeqs;
}

static void hook_device_mtl4(Class c) {
    Class oc = NSClassFromString(@"MTL4CommitOptions");
    if (oc) hook_mtl4_commit_options_class(oc);
    HOOK(c, "newMTL4CommandQueue", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (r) mtl4_queue_created((__bridge id)r);
        LEAVE; return r;
    });
    HOOK(c, "newMTL4CommandQueueWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (r) mtl4_queue_created((__bridge id)r);
        LEAVE; return r;
    });
    HOOK(c, "newCommandBuffer", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (r) hook_mtl4_cb_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newArgumentTableWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (r) hook_mtl4_table_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newCompilerWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (r) hook_mtl4_compiler_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newArchiveWithURL:error:", ^void *(id self, NSURL *url, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, url, err);
        if (outer && r) {
            id arch = (__bridge id)r;
            hook_mtl4_archive_class(object_getClass(arch));
            if (url.path.length) {
                objc_setAssociatedObject(arch, kArchPath, url.path, OBJC_ASSOCIATION_COPY_NONATOMIC);
                manifest_library(url.path);
            }
        }
        LEAVE; return r;
    });
    HOOK(c, "newBufferWithLength:options:placementSparsePageSize:", ^void *(id self, NSUInteger len, MTLResourceOptions opt, NSInteger ps) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, MTLResourceOptions, NSInteger))_o)(self, _s, len, opt, ps);
        if (outer && r) register_buffer((__bridge id)r);
        LEAVE; return r;
    });
    HOOK(c, "newTensorWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) {
            id t = (__bridge id)r;
            register_tensor_buffers(t);
            register_rid_kind(t, RID_OTHER);
        }
        LEAVE; return r;
    });
    HOOK(c, "newTensorWithDescriptor:attachments:error:", ^void *(id self, id desc, id att, void *err) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, id, void *))_o)(self, _s, desc, att, err);
        if (outer && r) {
            id t = (__bridge id)r;
            register_tensor_buffers(t);
            register_rid_kind(t, RID_OTHER);
        }
        LEAVE; return r;
    });
}

static void hook_mtl4_commit_options_class(Class c) {
    CLAIM_GUARD(@"mtl4_commit_options", c);
    HOOK(c, "addFeedbackHandler:", ^void(id self, void (^blk)(id)) {
        ENTER(_n);
        void (^pass)(id) = blk;
        if (outer && blk) {
            RecM4Opt *o = m4_opt_state(self);
            LOCK;
            if (!o->pending) o->pending = [RecM4Batch new];
            RecM4Batch *batch = o->pending;
            UNLOCK;
            void (^copy)(id) = [blk copy];
            pass = ^(id fb) {
                atomic_fetch_add(&g_handlers, 1);
                t_depth++;
                NSArray *committed = nil;
                LOCK;
                committed = batch->cbs;
                UNLOCK;
                NSError *err = [fb respondsToSelector:@selector(error)] ? [fb error] : nil;
                NSInteger st = err ? MTLCommandBufferStatusError : MTLCommandBufferStatusCompleted;
                NSDictionary *errInfo = error_info(err);
                for (RecCB *s in committed) {
                    if (g_guard) guard_unprotect_cb(s->cbid, (int)st);
                    emit_host_wait_once(s, st, errInfo, @"feedback_handler");
                }
                if (g_guard) mtl4_unprotect_completed();
                t_depth--;
                atomic_fetch_sub(&g_handlers, 1);
                AS_PROGRAM(copy(fb));
            };
        }
        ((void (*)(id, SEL, void (^)(id)))_o)(self, _s, pass);
        LEAVE;
    });
}

static void hook_mtl4_queue_class(Class c) {
    CLAIM_GUARD(@"mtl4_queue", c);
    HOOK(c, "commit:count:", ^void(id self, const __unsafe_unretained id *cbs, NSUInteger n) {
        ENTER(_n);
        if (outer) {
            RecQ *rq = objc_getAssociatedObject(self, kState);
            pthread_mutex_lock(&g_commit_lock);
            NSArray *list = mtl4_committing(self, rq, cbs, n);
            if (rq) os_unfair_lock_lock(&rq->lock);
            int gsup = guard_suppress_push();
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, cbs, n);
            guard_suppress_pop(gsup);
            if (rq) { mtl4_committed(self, rq, list); os_unfair_lock_unlock(&rq->lock); }
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, cbs, n);
        }
        LEAVE;
    });
    HOOK(c, "commit:count:options:", ^void(id self, const __unsafe_unretained id *cbs, NSUInteger n, id opt) {
        ENTER(_n);
        if (outer) {
            RecQ *rq = objc_getAssociatedObject(self, kState);
            pthread_mutex_lock(&g_commit_lock);
            NSArray *list = mtl4_committing(self, rq, cbs, n);
            if (opt && n > 0) {
                RecM4Opt *o = objc_getAssociatedObject(opt, kM4Opt);
                if (o) {
                    LOCK;
                    RecM4Batch *b = o->pending;
                    o->pending = nil;
                    if (b) b->cbs = list;
                    UNLOCK;
                }
            }
            if (rq) os_unfair_lock_lock(&rq->lock);
            int gsup = guard_suppress_push();
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger, id))_o)(self, _s, cbs, n, opt);
            guard_suppress_pop(gsup);
            if (rq) { mtl4_committed(self, rq, list); os_unfair_lock_unlock(&rq->lock); }
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger, id))_o)(self, _s, cbs, n, opt);
        }
        LEAVE;
    });
    HOOK(c, "signalEvent:value:", ^void(id self, id ev, uint64_t v) {
        ENTER(_n);
        if (outer && ev) {
            pthread_mutex_lock(&g_commit_lock);
            emit(@{@"ev": @"q_signal", @"q": @(obj_uid(self)), @"event": @(obj_uid(ev)), @"value": @(v)});
            ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, v);
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, v);
        }
        LEAVE;
    });
    HOOK(c, "waitForEvent:value:", ^void(id self, id ev, uint64_t v) {
        ENTER(_n);
        if (outer && ev) {
            pthread_mutex_lock(&g_commit_lock);
            BOOL shared = [ev respondsToSelector:@selector(signaledValue)];
            if (shared) { LOCK; [g_waits addObject:make_wait(ev, v, nil)]; UNLOCK; }
            emit(@{@"ev": @"q_wait", @"q": @(obj_uid(self)), @"event": @(obj_uid(ev)), @"value": @(v)});
            RecQ *rq = shared ? nil : objc_getAssociatedObject(self, kState);
            if (rq) os_unfair_lock_lock(&rq->lock);
            ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, v);
            if (rq && rq->ev) {
                uint64_t sv = ++rq->value;
                BOOL prev_ours = t_ours; t_ours = YES;
                [(id<MTL4CommandQueue>)self signalEvent:rq->ev value:sv];
                t_ours = prev_ours;
                os_unfair_lock_unlock(&rq->lock);
                LOCK; [g_waits addObject:make_wait(rq->ev, sv, nil)]; UNLOCK;
            } else if (rq) os_unfair_lock_unlock(&rq->lock);
            pthread_mutex_unlock(&g_commit_lock);
        } else ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, v);
        LEAVE;
    });
    HOOK(c, "addResidencySet:", ^void(id self, id rs) {
        ENTER(_n);
        if (outer && rs) queue_add_rset(self, rs);
        ((void (*)(id, SEL, id))_o)(self, _s, rs);
        LEAVE;
    });
    HOOK(c, "addResidencySets:count:", ^void(id self, const __unsafe_unretained id *rss, NSUInteger n) {
        ENTER(_n);
        if (outer && rss) for (NSUInteger i = 0; i < n; i++) if (rss[i]) queue_add_rset(self, rss[i]);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rss, n);
        LEAVE;
    });
    HOOK(c, "removeResidencySet:", ^void(id self, id rs) {
        ENTER(_n);
        ((void (*)(id, SEL, id))_o)(self, _s, rs);
        if (outer && rs) queue_remove_rset(self, rs);
        LEAVE;
    });
    HOOK(c, "removeResidencySets:count:", ^void(id self, const __unsafe_unretained id *rss, NSUInteger n) {
        ENTER(_n);
        NSMutableArray *rsets = nil;
        if (outer && rss && n) {
            rsets = [NSMutableArray arrayWithCapacity:n];
            for (NSUInteger i = 0; i < n; i++) if (rss[i]) [rsets addObject:rss[i]];
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rss, n);
        for (id rs in rsets) queue_remove_rset(self, rs);
        LEAVE;
    });
    HOOK(c, "updateBufferMappings:heap:operations:count:", ^void(id self, id buf, id heap, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && buf) {
            register_buffer(buf);
            if (g_events_on)
                emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"buffer",
                       @"buf": bref(buf), @"heap_uid": @(heap ? obj_uid(heap) : 0), @"count": @(n)});
        }
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, buf, heap, ops, n);
        LEAVE;
    });
    HOOK(c, "copyBufferMappingsFromBuffer:toBuffer:operations:count:", ^void(id self, id src, id dst, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && (src || dst)) {
            if (src) register_buffer(src);
            if (dst) register_buffer(dst);
            if (g_events_on)
                emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"buffer_copy",
                       @"src": bref(src), @"dst": bref(dst), @"count": @(n)});
        }
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, src, dst, ops, n);
        LEAVE;
    });
    HOOK(c, "updateTextureMappings:heap:operations:count:", ^void(id self, id tex, id heap, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && tex && g_events_on)
            emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"texture",
                   @"tex": tex_ref(tex), @"heap_uid": @(heap ? obj_uid(heap) : 0), @"count": @(n)});
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, tex, heap, ops, n);
        LEAVE;
    });
    HOOK(c, "copyTextureMappingsFromTexture:toTexture:operations:count:", ^void(id self, id src, id dst, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && (src || dst) && g_events_on)
            emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"texture_copy",
                   @"src": tex_ref(src), @"dst": tex_ref(dst), @"count": @(n)});
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, src, dst, ops, n);
        LEAVE;
    });
}

@interface RecMLEnc : NSObject { @public
    os_unfair_lock lock;
    __weak RecCB *cb;
    uint64_t cbid;
    uint64_t encid;
    uint64_t pipeid;
    uint64_t argtable;
    RecAT *at;
    NSString *pipeLabel;
} @end
@implementation RecMLEnc @end

static void hook_mtl4_ml_encoder_class(Class c) {
    CLAIM_GUARD(@"mtl4_ml_encoder", c);
    HOOK(c, "setPipelineState:", ^void(id self, id pso) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) {
                uint64_t pid = pso ? obj_uid(pso) : 0;
                NSString *lbl = nil;
                if (pso && [pso respondsToSelector:@selector(label)]) {
                    lbl = ((id (*)(id, SEL))objc_msgSend)(pso, @selector(label));
                }
                NSString *clean = [lbl isKindOfClass:[NSString class]] ? lbl : nil;
                os_unfair_lock_lock(&st->lock);
                st->pipeid = pid;
                st->pipeLabel = clean;
                os_unfair_lock_unlock(&st->lock);
            }
        }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        LEAVE;
    });
    HOOK(c, "setArgumentTable:", ^void(id self, id tbl) {
        ENTER(_n);
        if (outer) {
            if (tbl) hook_mtl4_table_class(object_getClass(tbl));
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) {
                uint64_t tid = tbl ? obj_uid(tbl) : 0;
                RecAT *ats = tbl ? at_state(tbl) : nil;
                os_unfair_lock_lock(&st->lock);
                st->argtable = tid;
                st->at = ats;
                os_unfair_lock_unlock(&st->lock);
            }
        }
        ((void (*)(id, SEL, id))_o)(self, _s, tbl);
        LEAVE;
    });
    HOOK(c, "dispatchNetworkWithIntermediatesHeap:", ^void(id self, id heap) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            RecCB *cb = nil;
            RecAT *ats = nil;
            uint64_t cbid = 0, encid = 0, pid = 0, tid = 0;
            NSString *lbl = @"";
            if (st) {
                cb = st->cb;
                cbid = st->cbid;
                encid = st->encid;
                os_unfair_lock_lock(&st->lock);
                pid = st->pipeid;
                tid = st->argtable;
                ats = st->at;
                lbl = st->pipeLabel ?: @"";
                os_unfair_lock_unlock(&st->lock);
            }
            NSMutableArray *bufRefs = [NSMutableArray array];
            if (ats) {
                uint64_t addrs[MAXB] = {0};
                NSDictionary *tRids = nil, *rRids = nil;
                LOCK;
                for (int i = 0; i < MAXB; i++) addrs[i] = ats->addr[i];
                if (ats->texRids.count) tRids = [ats->texRids copy];
                if (ats->resRids.count) rRids = [ats->resRids copy];
                UNLOCK;
                NSMutableSet *seen = [NSMutableSet set];
                void (^addBuf)(id<MTLBuffer>) = ^(id<MTLBuffer> b) {
                    if (!b) return;
                    register_buffer(b);
                    if (cb) touch(cb, b);
                    NSString *bid = buf_id(b);
                    if (![seen containsObject:bid]) {
                        [seen addObject:bid];
                        [bufRefs addObject:bref(b)];
                    }
                };
                for (int i = 0; i < MAXB; i++) {
                    if (!addrs[i]) continue;
                    uint64_t base = 0;
                    id<MTLBuffer> b = lookup_gpu_address(addrs[i], &base);
                    if (b) addBuf(b);
                }
                for (NSNumber *idxKey in tRids) {
                    id obj = lookup_rid_kind([tRids[idxKey] unsignedLongLongValue], RID_TEX);
                    if (!obj || ![obj conformsToProtocol:@protocol(MTLTexture)]) continue;
                    id tb = texture_buffer((id<MTLTexture>)obj);
                    if (tb) addBuf(tb);
                    else {
                        id<MTLTexture> rt = root_tex((id<MTLTexture>)obj);
                        if (rt) [bufRefs addObject:tex_ref(rt)];
                    }
                }
                for (NSNumber *idxKey in rRids) {
                    id obj = lookup_rid_kind([rRids[idxKey] unsignedLongLongValue], RID_OTHER);
                    if (!obj) continue;
                    id<MTLBuffer> pb = res_backing_buf(obj, NULL);
                    if (pb) addBuf(pb);
                    @try {
                        if ([obj respondsToSelector:@selector(auxiliaryPlanes)]) {
                            id raw = ((id (*)(id, SEL))objc_msgSend)(obj, @selector(auxiliaryPlanes));
                            if ([raw isKindOfClass:[NSArray class]]) {
                                for (id ap in (NSArray *)raw) {
                                    id ab = [ap respondsToSelector:@selector(buffer)] ? [ap buffer] : nil;
                                    if (ab && [ab conformsToProtocol:@protocol(MTLBuffer)]) addBuf((id<MTLBuffer>)ab);
                                }
                            }
                        }
                    } @catch (NSException *ex) {}
                }
            }
            uint64_t hid = heap ? obj_uid(heap) : 0;
            NSMutableDictionary *ev = [@{
                @"ev": @"ml_dispatch", @"cb": @(cbid), @"enc": @(encid),
                @"pipeline": @(pid), @"label": lbl, @"arg_table": @(tid), @"heap": @(hid),
            } mutableCopy];
            if (bufRefs.count) ev[@"bufs"] = bufRefs;
            emit(ev);
            write_line(&g_meta, @{@"phase": @"ml_dispatch", @"cb": @(cbid), @"enc": @(encid),
                                  @"pipeline": @(pid), @"label": lbl, @"arg_table": @(tid), @"heap": @(hid)});
        }
        ((void (*)(id, SEL, id))_o)(self, _s, heap);
        LEAVE;
    });
    HOOK(c, "endEncoding", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"end", @"enc": @(st->encid)});
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "barrierAfterEncoderStages:beforeEncoderStages:visibilityOptions:", ^void(id self, NSUInteger after, NSUInteger before, NSUInteger vis) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"barrier", @"enc": @(st->encid), @"cb": @(st->cbid),
                           @"after": @(after), @"before": @(before), @"vis": @(vis)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, after, before, vis);
        LEAVE;
    });
    HOOK(c, "barrierAfterQueueStages:beforeStages:visibilityOptions:", ^void(id self, NSUInteger afterQ, NSUInteger before, NSUInteger vis) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"q_barrier", @"enc": @(st->encid), @"cb": @(st->cbid),
                           @"kind": @"consumer", @"after": @(afterQ), @"before": @(before), @"vis": @(vis)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, afterQ, before, vis);
        LEAVE;
    });
    HOOK(c, "barrierAfterStages:beforeQueueStages:visibilityOptions:", ^void(id self, NSUInteger after, NSUInteger beforeQ, NSUInteger vis) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"q_barrier", @"enc": @(st->encid), @"cb": @(st->cbid),
                           @"kind": @"producer", @"after": @(after), @"before": @(beforeQ), @"vis": @(vis)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, after, beforeQ, vis);
        LEAVE;
    });
    HOOK(c, "updateFence:afterEncoderStages:", ^void(id self, id f, NSUInteger after) {
        ENTER(_n);
        if (outer && f) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"fence_update", @"enc": @(st->encid), @"cb": @(st->cbid),
                           @"fence": @(obj_uid(f)), @"stages": @(after)});
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, after);
        LEAVE;
    });
    HOOK(c, "waitForFence:beforeEncoderStages:", ^void(id self, id f, NSUInteger before) {
        ENTER(_n);
        if (outer && f) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"fence_wait", @"enc": @(st->encid), @"cb": @(st->cbid),
                           @"fence": @(obj_uid(f)), @"stages": @(before)});
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, before);
        LEAVE;
    });
}

static void mtl4_ml_encoder_created(id enc, id cb) {
    if (!enc) return;
    hook_mtl4_ml_encoder_class(object_getClass(enc));
    RecCB *s = cb ? objc_getAssociatedObject(cb, kState) : nil;
    RecMLEnc *st = [RecMLEnc new];
    st->lock = OS_UNFAIR_LOCK_INIT;
    st->cb = s;
    st->cbid = s ? s->cbid : 0;
    st->encid = obj_uid(enc);
    objc_setAssociatedObject(enc, kState, st, OBJC_ASSOCIATION_RETAIN);
    emit(@{@"ev": @"enc", @"enc": @(st->encid), @"cb": @(st->cbid), @"kind": @"ml", @"concurrent": @NO, @"mtl4": @YES});
}

static void hook_mtl4_cb_class(Class c) {
    CLAIM_GUARD(@"mtl4_commandbuffer", c);
    HOOK(c, "beginCommandBufferWithAllocator:", ^void(id self, id alloc) {
        ENTER(_n);
        if (outer) mtl4_cb_begin(self, alloc);
        ((void (*)(id, SEL, id))_o)(self, _s, alloc);
        LEAVE;
    });
    HOOK(c, "beginCommandBufferWithAllocator:options:", ^void(id self, id alloc, id opt) {
        ENTER(_n);
        if (outer) mtl4_cb_begin(self, alloc);
        ((void (*)(id, SEL, id, id))_o)(self, _s, alloc, opt);
        LEAVE;
    });
    HOOK(c, "computeCommandEncoder", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (outer && r) mtl4_encoder_created((__bridge id)r, self);
        LEAVE; return r;
    });
    HOOK(c, "machineLearningCommandEncoder", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (outer && r) {
            note_unsupported(@"MTL4MachineLearningCommandEncoder (its GPU work is not recorded)");
            if (objc_getAssociatedObject(self, kState)) opaque_encoder(self, @"ml");
            mtl4_ml_encoder_created((__bridge id)r, self);
        }
        LEAVE; return r;
    });
    HOOK(c, "renderCommandEncoderWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) {
            note_unsupported(@"MTL4RenderCommandEncoder (its GPU work is not recorded)");
            if (objc_getAssociatedObject(self, kState)) opaque_encoder(self, @"render");
        }
        LEAVE; return r;
    });
    HOOK(c, "renderCommandEncoderWithDescriptor:options:", ^void *(id self, id desc, NSUInteger opt) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger))_o)(self, _s, desc, opt);
        if (outer && r) {
            note_unsupported(@"MTL4RenderCommandEncoder (its GPU work is not recorded)");
            if (objc_getAssociatedObject(self, kState)) opaque_encoder(self, @"render");
        }
        LEAVE; return r;
    });
    HOOK(c, "useResidencySet:", ^void(id self, id rs) {
        ENTER(_n);
        if (outer && rs && objc_getAssociatedObject(self, kState)) cb_use_rset(self, rs);
        ((void (*)(id, SEL, id))_o)(self, _s, rs);
        LEAVE;
    });
    HOOK(c, "useResidencySets:count:", ^void(id self, const __unsafe_unretained id *rss, NSUInteger n) {
        ENTER(_n);
        if (outer && rss && objc_getAssociatedObject(self, kState))
            for (NSUInteger i = 0; i < n; i++) if (rss[i]) cb_use_rset(self, rss[i]);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rss, n);
        LEAVE;
    });
    if (@available(macOS 26.0, *)) {
        HOOK(c, "resolveCounterHeap:withRange:intoBuffer:waitFence:updateFence:",
             ^void(id self, id heap, NSRange rg, MTL4BufferRange dst, id wf, id uf) {
            ENTER(_n);
            if (outer) {
                RecCB *cb = objc_getAssociatedObject(self, kState);
                if (cb) {
                    uint64_t base = 0;
                    id<MTLBuffer> b = dst.bufferAddress ? lookup_gpu_address(dst.bufferAddress, &base) : nil;
                    if (b) touch(cb, b);
                    else opaque_encoder(self, @"counter_resolve");
                }
            }
            ((void (*)(id, SEL, id, NSRange, MTL4BufferRange, id, id))_o)(self, _s, heap, rg, dst, wf, uf);
            LEAVE;
        });
    }
}

static void hook_mtl4_table_class(Class c) {
    CLAIM_GUARD(@"mtl4_argument_table", c);
    HOOK(c, "setAddress:atIndex:", ^void(id self, uint64_t a, NSUInteger idx) {
        ENTER(_n);
        if (outer) at_address(self, a, NOSTRIDE, idx);
        ((void (*)(id, SEL, uint64_t, NSUInteger))_o)(self, _s, a, idx);
        LEAVE;
    });
    HOOK(c, "setAddress:attributeStride:atIndex:", ^void(id self, uint64_t a, NSUInteger st, NSUInteger idx) {
        ENTER(_n);
        if (outer) at_address(self, a, st, idx);
        ((void (*)(id, SEL, uint64_t, NSUInteger, NSUInteger))_o)(self, _s, a, st, idx);
        LEAVE;
    });
    HOOK(c, "setResource:atBufferIndex:", ^void(id self, MTLResourceID r, NSUInteger idx) {
        ENTER(_n);
        if (outer) at_resource(self, 0, r._impl, idx);
        ((void (*)(id, SEL, MTLResourceID, NSUInteger))_o)(self, _s, r, idx);
        LEAVE;
    });
    HOOK(c, "setTexture:atIndex:", ^void(id self, MTLResourceID r, NSUInteger idx) {
        ENTER(_n);
        if (outer) at_resource(self, 1, r._impl, idx);
        ((void (*)(id, SEL, MTLResourceID, NSUInteger))_o)(self, _s, r, idx);
        LEAVE;
    });
    HOOK(c, "setSamplerState:atIndex:", ^void(id self, MTLResourceID r, NSUInteger idx) {
        ENTER(_n);
        if (outer) at_resource(self, 2, r._impl, idx);
        ((void (*)(id, SEL, MTLResourceID, NSUInteger))_o)(self, _s, r, idx);
        LEAVE;
    });
}

static void hook_mtl4_encoder_class(Class c) {
    CLAIM_GUARD(@"mtl4_compute_encoder", c);
    hook_texture_blits(c);
    hook_icb_blits(c);
    HOOK(c, "setComputePipelineState:", ^void(id self, id pso) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e) e->pso = pso; }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        ENC_LEAVE;
    });
    HOOK(c, "setArgumentTable:", ^void(id self, id t) {
        ENC_ENTER(_n);
        if (outer) {
            objc_setAssociatedObject(self, kAT, at_state(t), OBJC_ASSOCIATION_RETAIN);
            objc_setAssociatedObject(self, kATObj, t, OBJC_ASSOCIATION_RETAIN);
        }
        ((void (*)(id, SEL, id))_o)(self, _s, t);
        ENC_LEAVE;
    });
    HOOK(c, "setThreadgroupMemoryLength:atIndex:", ^void(id self, NSUInteger len, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e && idx < MAXB) { e->tgmem[idx] = len; e->tgset[idx] = YES; } }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, len, idx);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreads:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) mtl4_dispatch(self, @"threads", g, t, nil);
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreadgroups:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) mtl4_dispatch(self, @"threadgroups", g, t, nil);
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        ENC_LEAVE;
    });
    HOOK(c, "endEncoding", ^void(id self) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            if (e && e->cb) {
                LOCK;
                if (e->cb->activeM4Eid == e->eid) e->cb->activeM4Eid = 0;
                UNLOCK;
            }
            enc_event(self, @"end", nil);
        }
        ((void (*)(id, SEL))_o)(self, _s);
        ENC_LEAVE;
    });
    HOOK(c, "barrierAfterEncoderStages:beforeEncoderStages:visibilityOptions:", ^void(id self, NSUInteger after, NSUInteger before, NSUInteger vis) {
        ENC_ENTER(_n);
        if (outer) {
            mtl4_barrier(enc_state(self), after, before, vis);
            enc_event(self, @"barrier", @{@"after": @(after), @"before": @(before), @"vis": @(vis)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, after, before, vis);
        ENC_LEAVE;
    });
    HOOK(c, "barrierAfterQueueStages:beforeStages:visibilityOptions:", ^void(id self, NSUInteger afterQ, NSUInteger before, NSUInteger vis) {
        ENC_ENTER(_n);
        if (outer)
            enc_event(self, @"q_barrier", @{@"kind": @"consumer", @"after": @(afterQ), @"before": @(before), @"vis": @(vis)});
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, afterQ, before, vis);
        ENC_LEAVE;
    });
    HOOK(c, "barrierAfterStages:beforeQueueStages:visibilityOptions:", ^void(id self, NSUInteger after, NSUInteger beforeQ, NSUInteger vis) {
        ENC_ENTER(_n);
        if (outer)
            enc_event(self, @"q_barrier", @{@"kind": @"producer", @"after": @(after), @"before": @(beforeQ), @"vis": @(vis)});
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, after, beforeQ, vis);
        ENC_LEAVE;
    });
    HOOK(c, "updateFence:afterEncoderStages:", ^void(id self, id f, NSUInteger after) {
        ENC_ENTER(_n);
        if (outer && f) enc_event(self, @"fence_update", @{@"fence": @(obj_uid(f)), @"stages": @(after)});
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, after);
        ENC_LEAVE;
    });
    HOOK(c, "waitForFence:beforeEncoderStages:", ^void(id self, id f, NSUInteger before) {
        ENC_ENTER(_n);
        if (outer && f) enc_event(self, @"fence_wait", @{@"fence": @(obj_uid(f)), @"stages": @(before)});
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, before);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreadgroupsWithIndirectBuffer:threadsPerThreadgroup:", ^void(id self, uint64_t a, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) mtl4_indirect(self, a, t, NO);
        ((void (*)(id, SEL, uint64_t, MTLSize))_o)(self, _s, a, t);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreadsWithIndirectBuffer:", ^void(id self, uint64_t a) {
        ENC_ENTER(_n);
        if (outer) mtl4_indirect(self, a, MTLSizeMake(0, 0, 0), YES);
        ((void (*)(id, SEL, uint64_t))_o)(self, _s, a);
        ENC_LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:withRange:", ^void(id self, id icb, NSRange rg) {
        ENC_ENTER(_n);
        if (outer) (void)mtl4_execute(self, icb, rg, @"range");
        ((void (*)(id, SEL, id, NSRange))_o)(self, _s, icb, rg);
        ENC_LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:indirectBuffer:", ^void(id self, id icb, uint64_t a) {
        ENC_ENTER(_n);
        if (outer) {
            uint64_t base = 0;
            id<MTLBuffer> ab = lookup_gpu_address(a, &base);
            if (ab) emit_indirect_read(self, @"icb_range", ab, (NSUInteger)(a - base), 8);
            id<MTLBuffer> ib = nil;
            NSUInteger ioff = 0;
            RecICB *s = icb_state(icb);
            const uint32_t *r = mtl4_args_info(self, a, 2, &ib, &ioff);     // location, length
            BOOL resolved = NO;
            if (r && s) {
                uint32_t rv[2];
                int gsup = guard_suppress_push();
                memcpy(rv, r, 8);
                guard_suppress_pop(gsup);
                if (rv[0] <= s->maxCount && rv[1] <= s->maxCount - rv[0] && rv[1] > 0) {
                    uint64_t h = snap_hash((const uint8_t *)rv, 8);
                    NSArray *icbSeqs = mtl4_execute(self, icb, NSMakeRange(rv[0], rv[1]), @"indirect-range");
                    RecEnc *e = enc_state(self);
                    if (e && e->cb && ib && icbSeqs.count) {
                        LOCK;
                        for (NSNumber *sq in icbSeqs)
                            [e->cb->checks addObject:@[sq, wbox(ib), @(ioff), @(8), @(h), @"*indirect*"]];
                        UNLOCK;
                    }
                    if (e && (ib ?: ab)) touch(e->cb, ib ?: ab);
                    resolved = YES;
                }
            }
            if (!resolved) {
                if (ab) {
                    RecEnc *e = enc_state(self);
                    if (mtl4_recorded(e)) {
                        @autoreleasepool {
                            __attribute__((objc_precise_lifetime)) NSString *w = mtl4_bind(self, e);
                            t_m4 = w;
                            execute_icb_pending(self, icb, ab, (NSUInteger)(a - base));
                            t_m4 = nil;
                        }
                        touch(e->cb, ab);
                    }
                } else {
                    note_unsupported(@"executeCommandsInBuffer with a GPU-written range (not recorded)");
                }
            }
        }
        ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, icb, a);
        ENC_LEAVE;
    });
    // ---- the copy and fill commands Metal 4 folds into the compute encoder
    HOOK(c, "copyFromBuffer:sourceOffset:toBuffer:destinationOffset:size:", ^void(id self, id src, NSUInteger so, id dst, NSUInteger dof, NSUInteger sz) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            mtl4_blit_op(e);
            if (src) { register_buffer(src); if (e) touch_read(e->cb, src); }
            if (dst) { register_buffer(dst); if (e) touch(e->cb, dst); }
            if (g_events_on) enc_event(self, @"blit", @{@"op": @"copy", @"src": bref(src), @"src_off": @(so),
                                                        @"dst": bref(dst), @"dst_off": @(dof), @"size": @(sz)});
        }
        ((void (*)(id, SEL, id, NSUInteger, id, NSUInteger, NSUInteger))_o)(self, _s, src, so, dst, dof, sz);
        ENC_LEAVE;
    });
    HOOK(c, "fillBuffer:range:value:", ^void(id self, id buf, NSRange rg, uint8_t v) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            mtl4_blit_op(e);
            if (buf) { register_buffer(buf); if (e) touch(e->cb, buf); }
            if (g_events_on) enc_event(self, @"blit", @{@"op": @"fill", @"dst": bref(buf), @"dst_off": @(rg.location),
                                                        @"size": @(rg.length), @"value": @(v)});
        }
        ((void (*)(id, SEL, id, NSRange, uint8_t))_o)(self, _s, buf, rg, v);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTensor:sourceOrigin:sourceDimensions:toTensor:destinationOrigin:destinationDimensions:",
         ^void(id self, id src, id so, id sd, id dst, id dor, id dd) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, 0, 0);
        ((void (*)(id, SEL, id, id, id, id, id, id))_o)(self, _s, src, so, sd, dst, dor, dd);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTensor:sourceOrigin:sourceDimensions:sourcePlane:toTensor:destinationOrigin:destinationDimensions:destinationPlane:",
         ^void(id self, id src, id so, id sd, NSInteger sp, id dst, id dor, id dd, NSInteger dp) {
        ENC_ENTER(_n);
        if (outer) blit_copy_tensor_planes(self, src, sp, dst, dp);
        ((void (*)(id, SEL, id, id, id, NSInteger, id, id, id, NSInteger))_o)(self, _s, src, so, sd, sp, dst, dor, dd, dp);
        ENC_LEAVE;
    });
    // ---- acceleration structure build/refit/copy folded into MTL4ComputeCommandEncoder
    if (@available(macOS 26.0, *)) {
        void (^touch_accel_scratch)(id, uint64_t) = ^(id encObj, uint64_t scratchAddr) {
            RecEnc *e = enc_state(encObj);
            if (!e) return;
            if (scratchAddr) {
                uint64_t base = 0;
                id<MTLBuffer> sb = lookup_gpu_address(scratchAddr, &base);
                if (sb) touch(e->cb, sb);
            }
            LOCK; [e->group addObject:@(-1)]; e->m4stages |= MTLStageAccelerationStructure; UNLOCK;
        };
        HOOK(c, "buildAccelerationStructure:descriptor:scratchBuffer:",
             ^void(id self, id accel, id desc, MTL4BufferRange scratch) {
            ENC_ENTER(_n);
            if (outer) {
                record_accel_build(accel, desc);
                touch_accel_scratch(self, scratch.bufferAddress);
            }
            ((void (*)(id, SEL, id, id, MTL4BufferRange))_o)(self, _s, accel, desc, scratch);
            ENC_LEAVE;
        });
        HOOK(c, "refitAccelerationStructure:descriptor:destination:scratchBuffer:",
             ^void(id self, id src, id desc, id dst, MTL4BufferRange scratch) {
            ENC_ENTER(_n);
            if (outer) {
                record_accel_build(dst ?: src, desc);
                touch_accel_scratch(self, scratch.bufferAddress);
            }
            ((void (*)(id, SEL, id, id, id, MTL4BufferRange))_o)(self, _s, src, desc, dst, scratch);
            ENC_LEAVE;
        });
        HOOK(c, "refitAccelerationStructure:descriptor:destination:scratchBuffer:options:",
             ^void(id self, id src, id desc, id dst, MTL4BufferRange scratch, NSUInteger opts) {
            ENC_ENTER(_n);
            if (outer) {
                record_accel_build(dst ?: src, desc);
                touch_accel_scratch(self, scratch.bufferAddress);
            }
            ((void (*)(id, SEL, id, id, id, MTL4BufferRange, NSUInteger))_o)(self, _s, src, desc, dst, scratch, opts);
            ENC_LEAVE;
        });
        HOOK(c, "copyAccelerationStructure:toAccelerationStructure:", ^void(id self, id src, id dst) {
            ENC_ENTER(_n);
            if (outer && src && dst) {
                register_rid_kind(src, RID_ACCEL);
                register_rid_kind(dst, RID_ACCEL);
                LOCK;
                NSDictionary *cd = objc_getAssociatedObject(src, kAccelDesc);
                objc_setAssociatedObject(dst, kAccelDesc, cd, OBJC_ASSOCIATION_RETAIN);
                UNLOCK;
            }
            ((void (*)(id, SEL, id, id))_o)(self, _s, src, dst);
            ENC_LEAVE;
        });
        HOOK(c, "copyAndCompactAccelerationStructure:toAccelerationStructure:", ^void(id self, id src, id dst) {
            ENC_ENTER(_n);
            if (outer && src && dst) {
                register_rid_kind(src, RID_ACCEL);
                register_rid_kind(dst, RID_ACCEL);
                LOCK;
                NSDictionary *cd = objc_getAssociatedObject(src, kAccelDesc);
                objc_setAssociatedObject(dst, kAccelDesc, cd, OBJC_ASSOCIATION_RETAIN);
                UNLOCK;
            }
            ((void (*)(id, SEL, id, id))_o)(self, _s, src, dst);
            ENC_LEAVE;
        });
        HOOK(c, "writeCompactedAccelerationStructureSize:toBuffer:", ^void(id self, id accel, MTL4BufferRange buf) {
            ENC_ENTER(_n);
            if (outer) {
                if (accel) register_rid_kind(accel, RID_ACCEL);
                touch_accel_scratch(self, buf.bufferAddress);
            }
            ((void (*)(id, SEL, id, MTL4BufferRange))_o)(self, _s, accel, buf);
            ENC_LEAVE;
        });
    }
}

// ---- MTL4Compiler: library and pipeline provenance
static NSDictionary *mtl4_lib_prov(id desc) {
    NSString *src = nil;
    MTLCompileOptions *o = nil;
    if (@available(macOS 26.0, *)) {
        @try {
            MTL4LibraryDescriptor *ld = (MTL4LibraryDescriptor *)desc;
            src = [ld source];
            o = [ld options];
        } @catch (NSException *ex) {}
    }
    return @{@"library_kind": @"source", @"source": src ?: @"", @"compile_options": compile_options_dict(o)};
}
// Extract provenance for one MTL4 function descriptor (LibraryFunctionDescriptor or SpecializedFunctionDescriptor).
static NSDictionary *mtl4_fn_desc_entry(id fd, BOOL isPrivate, BOOL *complete, NSMutableOrderedSet *libs) {
    id lib = nil;
    NSString *name = nil, *specName = nil;
    MTLFunctionConstantValues *cv = nil;
    if (@available(macOS 26.0, *)) {
        @try {
            if ([fd isKindOfClass:NSClassFromString(@"MTL4SpecializedFunctionDescriptor")]) {
                cv = [(MTL4SpecializedFunctionDescriptor *)fd constantValues];
                if ([fd respondsToSelector:@selector(specializedName)]) specName = [fd specializedName];
                fd = [(MTL4SpecializedFunctionDescriptor *)fd functionDescriptor];
            }
            if ([fd isKindOfClass:NSClassFromString(@"MTL4LibraryFunctionDescriptor")]) {
                lib = [(MTL4LibraryFunctionDescriptor *)fd library];
                name = [(MTL4LibraryFunctionDescriptor *)fd name];
            }
        } @catch (NSException *ex) { lib = nil; }
    }
    if (!lib || !name) { *complete = NO; return nil; }
    NSDictionary *lp = get_prov(lib);
    NSMutableDictionary *e = [NSMutableDictionary dictionary];
    e[@"name"] = specName.length ? specName : name;
    if (specName.length && ![specName isEqualToString:name]) e[@"function"] = name;
    if (isPrivate) e[@"private"] = @YES;
    for (NSString *k in @[@"library_kind", @"library_path", @"library_origin", @"compile_options"])
        if (lp[k]) e[k] = lp[k];
    // Store inline source in linked_functions entries so linked_blob remains self-contained across mtlrec_rotate().
    if ([lp[@"source"] isKindOfClass:[NSString class]]) e[@"source"] = lp[@"source"];
    if ([lp[@"library_path"] isKindOfClass:[NSString class]]) [libs addObject:lp[@"library_path"]];
    if (lp[@"caller_image"]) [libs addObject:lp[@"caller_image"]];
    NSDictionary *consts = resolve_function_constants(nil, lib, name, fcv_snapshot(cv));
    if (consts.count) e[@"function_constants"] = consts;
    if (!e[@"source"] && !e[@"source_blob"] && ![lp[@"library_path"] isKindOfClass:[NSString class]])
        *complete = NO;
    return e;
}
static NSArray *mtl4_pso_source(id desc, BOOL dynamic) {
    id fd = nil, lib = nil;
    MTLFunctionConstantValues *cv = nil;
    NSString *name = nil;
    NSMutableArray *linkedFns = [NSMutableArray array];
    NSMutableDictionary *linkedGroups = [NSMutableDictionary dictionary];
    NSMutableOrderedSet *linkedLibs = [NSMutableOrderedSet orderedSet];
    NSMutableDictionary *popts = [NSMutableDictionary dictionary];
    BOOL hasStaticLink = NO, staticComplete = YES;
    if (@available(macOS 26.0, *)) {
        @try {
            MTL4ComputePipelineDescriptor *cd = (MTL4ComputePipelineDescriptor *)desc;
            fd = [cd computeFunctionDescriptor];
            MTL4StaticLinkingDescriptor *link = [cd staticLinkingDescriptor];
            if ([fd isKindOfClass:NSClassFromString(@"MTL4SpecializedFunctionDescriptor")]) {
                cv = [(MTL4SpecializedFunctionDescriptor *)fd constantValues];
                fd = [(MTL4SpecializedFunctionDescriptor *)fd functionDescriptor];
            }
            if ([fd isKindOfClass:NSClassFromString(@"MTL4LibraryFunctionDescriptor")]) {
                lib = [(MTL4LibraryFunctionDescriptor *)fd library];
                name = [(MTL4LibraryFunctionDescriptor *)fd name];
            }
            if (link) {
                if (link.functionDescriptors.count || link.privateFunctionDescriptors.count || link.groups.count)
                    hasStaticLink = YES;
                for (id lfd in link.functionDescriptors) {
                    NSDictionary *ent = mtl4_fn_desc_entry(lfd, NO, &staticComplete, linkedLibs);
                    if (ent) [linkedFns addObject:ent];
                }
                for (id lfd in link.privateFunctionDescriptors) {
                    NSDictionary *ent = mtl4_fn_desc_entry(lfd, YES, &staticComplete, linkedLibs);
                    if (ent) [linkedFns addObject:ent];
                }
                for (NSString *gk in link.groups) {
                    NSMutableArray *gnames = [NSMutableArray array];
                    for (id gfd in link.groups[gk]) {
                        id cur = gfd;
                        NSString *gn = nil;
                        if ([cur isKindOfClass:NSClassFromString(@"MTL4SpecializedFunctionDescriptor")]) {
                            if ([cur respondsToSelector:@selector(specializedName)]) gn = [cur specializedName];
                            if (!gn.length) cur = [(MTL4SpecializedFunctionDescriptor *)cur functionDescriptor];
                        }
                        if (!gn.length && [cur respondsToSelector:@selector(name)]) gn = [cur name];
                        [gnames addObject:gn ?: @""];
                    }
                    linkedGroups[gk] = gnames;
                }
            }
            if ([cd respondsToSelector:@selector(maxTotalThreadsPerThreadgroup)] && cd.maxTotalThreadsPerThreadgroup > 0)
                popts[@"maxTotalThreadsPerThreadgroup"] = @(cd.maxTotalThreadsPerThreadgroup);
            if ([cd respondsToSelector:@selector(threadGroupSizeIsMultipleOfThreadExecutionWidth)] &&
                cd.threadGroupSizeIsMultipleOfThreadExecutionWidth)
                popts[@"threadGroupSizeIsMultipleOfThreadExecutionWidth"] = @YES;
            if ([cd respondsToSelector:@selector(maxCallStackDepth)]) {
                NSUInteger mcs = ((NSUInteger (*)(id, SEL))objc_msgSend)(cd, @selector(maxCallStackDepth));
                if (mcs > 1) popts[@"maxCallStackDepth"] = @(mcs);
            }
        } @catch (NSException *ex) { lib = nil; }
    }
    if (!lib || !name) return nil;
    NSDictionary *consts = fcv_snapshot(cv);
    NSDictionary *linkInfo = hasStaticLink ? @{
        @"fns": linkedFns, @"groups": linkedGroups, @"libs": linkedLibs.array,
        @"complete": @(staticComplete && !dynamic),
    } : @{};
    return @[lib, name, consts ?: @{}, @(dynamic), linkInfo, popts];
}
static void mtl4_pso_created(id pso, NSArray *src, NSString *img) {
    if (!pso || !src) return;
    id lib = src[0];
    BOOL prev_ours = t_ours;
    t_depth++;
    t_ours = YES;
    id<MTLFunction> fn = [(id<MTLLibrary>)lib newFunctionWithName:src[1]];   // its constants' reflection
    t_ours = prev_ours;
    t_depth--;
    fn_created(fn, lib, src[1], src[2]);
    pso_created(pso, fn, img);
    BOOL dyn = [src[3] boolValue];
    NSDictionary *linkInfo = src.count > 4 ? src[4] : @{};
    NSDictionary *popts = src.count > 5 ? src[5] : @{};
    if (!dyn && !linkInfo.count && !popts.count) return;
    NSMutableDictionary *p = [get_prov(pso) mutableCopy] ?: [NSMutableDictionary dictionary];
    if (popts.count) p[@"pipeline_options"] = popts;
    if (linkInfo.count) {
        NSArray *fns = linkInfo[@"fns"];
        NSDictionary *groups = linkInfo[@"groups"];
        BOOL complete = [linkInfo[@"complete"] boolValue];
        NSMutableDictionary *spec = [NSMutableDictionary dictionaryWithObject:fns forKey:@"linked_functions"];
        if (groups.count) spec[@"linked_groups"] = groups;
        NSData *j = nil;
        if (g_blobs_on) {
            @try {
                j = [NSJSONSerialization dataWithJSONObject:spec options:NSJSONWritingSortedKeys error:nil];
            } @catch (NSException *ex) {
                j = nil;
            }
        }
        long lgen = atomic_load_explicit(&g_gen, memory_order_acquire);
        NSString *bid = j ? store_blob(j.bytes, j.length) : nil;
        if (bid) {
            p[@"linked_blob"] = bid;
            p[@"linked_blob_data"] = j;
            p[@"linked_blob_gen"] = @(lgen);
        } else {
            [p addEntriesFromDictionary:spec];
        }
        if (p[@"code_key"]) {
            NSString *lh = bid ?: json_sha256(spec);
            p[@"code_key"] = lh && [p[@"code_key"] isKindOfClass:[NSString class]]
                ? [p[@"code_key"] stringByAppendingFormat:@"|linked:%@", lh] : [NSNull null];
        }
        p[@"linked_libraries"] = linkInfo[@"libs"] ?: @[];
        p[@"note"] = complete ? @"linked-functions" : @"linked-functions(unsupported)";
        if (!complete) note_unsupported(@"compute pipeline with linkedFunctions that cannot be rebuilt");
    } else if (dyn) {
        note_unsupported(@"compute pipeline with linkedFunctions");
        p[@"note"] = @"linked-functions(unsupported)";
    }
    set_prov(pso, p);
}
static NSDictionary *mtl4_binfn_desc_prov(id desc, NSString *archPath, NSString *img) {
    NSMutableDictionary *p = [NSMutableDictionary dictionary];
    id fd = nil;
    @try {
        if (desc && [desc respondsToSelector:@selector(functionDescriptor)]) fd = [desc functionDescriptor];
    } @catch (NSException *ex) {}
    if (fd) {
        id lib = nil;
        if (@available(macOS 26.0, *)) {
            @try {
                if ([fd isKindOfClass:NSClassFromString(@"MTL4SpecializedFunctionDescriptor")])
                    fd = [(MTL4SpecializedFunctionDescriptor *)fd functionDescriptor];
                if ([fd isKindOfClass:NSClassFromString(@"MTL4LibraryFunctionDescriptor")])
                    lib = [(MTL4LibraryFunctionDescriptor *)fd library];
            } @catch (NSException *ex) {}
        }
        NSDictionary *lp = lib ? get_prov(lib) : nil;
        if (lp) [p addEntriesFromDictionary:lp];
    }
    if (!p[@"library_path"] && archPath.length) {
        p[@"library_kind"] = @"metallib";
        p[@"library_path"] = archPath;
        p[@"library_origin"] = @"MTL4Archive";
    }
    if (img && !p[@"caller_image"]) p[@"caller_image"] = img;
    return p;
}
static void mtl4_binfn_attach(id bfn, NSDictionary *baseProv) {
    if (!bfn) return;
    NSMutableDictionary *p = [baseProv mutableCopy] ?: [NSMutableDictionary dictionary];
    NSString *name = nil;
    @try { name = [(id)bfn name]; } @catch (NSException *ex) {}
    if (name.length) p[@"name"] = name;
    objc_setAssociatedObject(bfn, kBinFnProv, p, OBJC_ASSOCIATION_RETAIN);
}
static void mtl4_binfn_created(id bfn, id desc, NSString *archPath, NSString *img) {
    if (!bfn) return;
    mtl4_binfn_attach(bfn, mtl4_binfn_desc_prov(desc, archPath, img));
}
static void mtl4_archive_pso_created(id pso, id arch, id desc, BOOL dynamic, NSString *img) {
    if (!pso) return;
    NSArray *src = mtl4_pso_source(desc, dynamic);
    if (src) {
        mtl4_pso_created(pso, src, img);
        NSMutableDictionary *p = [get_prov(pso) mutableCopy] ?: [NSMutableDictionary dictionary];
        p[@"binary_archives"] = @1;
        set_prov(pso, p);
        return;
    }
    NSString *archPath = objc_getAssociatedObject(arch, kArchPath);
    NSString *name = nil;
    MTLFunctionConstantValues *cv = nil;
    BOOL hasStaticLink = NO;
    if (@available(macOS 26.0, *)) {
        @try {
            MTL4ComputePipelineDescriptor *cd = (MTL4ComputePipelineDescriptor *)desc;
            id fd = [cd computeFunctionDescriptor];
            if ([fd isKindOfClass:NSClassFromString(@"MTL4SpecializedFunctionDescriptor")]) {
                cv = [(MTL4SpecializedFunctionDescriptor *)fd constantValues];
                fd = [(MTL4SpecializedFunctionDescriptor *)fd functionDescriptor];
            }
            if ([fd respondsToSelector:@selector(name)]) name = [fd name];
            MTL4StaticLinkingDescriptor *link = [cd staticLinkingDescriptor];
            if (link && (link.functionDescriptors.count || link.privateFunctionDescriptors.count || link.groups.count))
                hasStaticLink = YES;
        } @catch (NSException *ex) {}
    }
    NSMutableDictionary *p = [NSMutableDictionary dictionary];
    p[@"kernel"] = name ?: @"";
    p[@"binary_archives"] = @1;
    if (archPath.length) {
        p[@"library_kind"] = @"metallib";
        p[@"library_path"] = archPath;
        p[@"library_origin"] = @"MTL4Archive";
    }
    NSDictionary *rawConsts = fcv_snapshot(cv);
    BOOL unresolvedNamedConst = NO;
    if (rawConsts.count) {
        for (NSString *k in rawConsts) if ([k hasPrefix:@"name:"]) { unresolvedNamedConst = YES; break; }
        p[@"function_constants"] = rawConsts;
    }
    if (img) p[@"caller_image"] = img;
    if (dynamic || hasStaticLink) {
        p[@"note"] = @"linked-functions(unsupported)";
        note_unsupported(@"MTL4Archive compute pipeline with linked functions");
    } else if (unresolvedNamedConst) {
        p[@"note"] = @"named-constants(unsupported)";
        note_unsupported(@"MTL4Archive compute pipeline with unresolved named function constants");
    }
    NSDictionary *ps = pso_pipeline_stats(pso);
    if (ps) p[@"pipeline_stats"] = ps;
    if (g_dedupe_n > 0 || g_max_bytes > 0) p[@"code_key"] = code_key(p) ?: [NSNull null];
    set_prov(pso, p);
    register_pso_rid(pso);
    hook_pso_class(object_getClass(pso));
}
static void hook_mtl4_archive_class(Class c) {
    CLAIM_GUARD(@"mtl4_archive", c);
    HOOK(c, "newComputePipelineStateWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) mtl4_archive_pso_created((__bridge id)r, self, desc, NO, _img);
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:dynamicLinkingDescriptor:error:", ^void *(id self, id desc, id dl, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, void *))_o)(self, _s, desc, dl, err);
        if (outer && r) mtl4_archive_pso_created((__bridge id)r, self, desc, dl != nil, _img);
        LEAVE; return r;
    });
    HOOK(c, "newBinaryFunctionWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) mtl4_binfn_created((__bridge id)r, desc, objc_getAssociatedObject(self, kArchPath), _img);
        LEAVE; return r;
    });
}
static void hook_mtl4_compiler_class(Class c) {
    CLAIM_GUARD(@"mtl4_compiler", c);
    HOOK(c, "newLibraryWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) lib_created((__bridge id)r, mtl4_lib_prov(desc), _img);
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithDescriptor:completionHandler:", ^void *(id self, id desc, MTLNewLibraryCompletionHandler h) {
        ENTER(_n); CALLER;
        NSDictionary *p = mtl4_lib_prov(desc);
        MTLNewLibraryCompletionHandler w = ^(id<MTLLibrary> lib, NSError *e) {
            if (lib) lib_created(lib, p, _img);
            AS_PROGRAM(h(lib, e));
        };
        void *r = ((void *(*)(id, SEL, id, id))_o)(self, _s, desc, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newDynamicLibrary:error:", ^void *(id self, id lib, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, lib, err);
        if (outer && r) dylib_created((__bridge id)r, get_prov(lib), nil);
        LEAVE; return r;
    });
    HOOK(c, "newDynamicLibrary:completionHandler:", ^void *(id self, id lib, void (^h)(id, NSError *)) {
        ENTER(_n);
        NSDictionary *lp = get_prov(lib);
        void (^w)(id, NSError *) = ^(id dl, NSError *e) {
            if (dl) dylib_created(dl, lp, nil);
            AS_PROGRAM(h(dl, e));
        };
        void *r = ((void *(*)(id, SEL, id, id))_o)(self, _s, lib, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newDynamicLibraryWithURL:error:", ^void *(id self, NSURL *url, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, url, err);
        if (outer && r) dylib_created((__bridge id)r, nil, url.path);
        LEAVE; return r;
    });
    HOOK(c, "newDynamicLibraryWithURL:completionHandler:", ^void *(id self, NSURL *url, void (^h)(id, NSError *)) {
        ENTER(_n);
        NSString *path = [url.path copy];
        void (^w)(id, NSError *) = ^(id dl, NSError *e) {
            if (dl) dylib_created(dl, nil, path);
            AS_PROGRAM(h(dl, e));
        };
        void *r = ((void *(*)(id, SEL, id, id))_o)(self, _s, url, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newBinaryFunctionWithDescriptor:compilerTaskOptions:error:", ^void *(id self, id desc, id opt, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, void *))_o)(self, _s, desc, opt, err);
        if (outer && r) mtl4_binfn_created((__bridge id)r, desc, nil, _img);
        LEAVE; return r;
    });
    HOOK(c, "newBinaryFunctionWithDescriptor:compilerTaskOptions:completionHandler:", ^void *(id self, id desc, id opt, void (^h)(id, NSError *)) {
        ENTER(_n); CALLER;
        NSDictionary *bp = outer ? mtl4_binfn_desc_prov(desc, nil, _img) : nil;
        void (^w)(id, NSError *) = ^(id bfn, NSError *e) {
            if (bfn) mtl4_binfn_attach(bfn, bp);
            if (h) AS_PROGRAM(h(bfn, e));
        };
        void *r = ((void *(*)(id, SEL, id, id, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:compilerTaskOptions:error:", ^void *(id self, id desc, id opt, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, void *))_o)(self, _s, desc, opt, err);
        if (outer && r) mtl4_pso_created((__bridge id)r, mtl4_pso_source(desc, NO), _img);
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:dynamicLinkingDescriptor:compilerTaskOptions:error:", ^void *(id self, id desc, id dl, id opt, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, id, void *))_o)(self, _s, desc, dl, opt, err);
        if (outer && r) mtl4_pso_created((__bridge id)r, mtl4_pso_source(desc, dl != nil), _img);
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:compilerTaskOptions:completionHandler:", ^void *(id self, id desc, id opt, MTLNewComputePipelineStateCompletionHandler h) {
        ENTER(_n); CALLER;
        NSArray *src = mtl4_pso_source(desc, NO);
        MTLNewComputePipelineStateCompletionHandler w = ^(id<MTLComputePipelineState> p, NSError *e) {
            mtl4_pso_created(p, src, _img);
            AS_PROGRAM(h(p, e));
        };
        void *r = ((void *(*)(id, SEL, id, id, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:dynamicLinkingDescriptor:compilerTaskOptions:completionHandler:", ^void *(id self, id desc, id dl, id opt, MTLNewComputePipelineStateCompletionHandler h) {
        ENTER(_n); CALLER;
        NSArray *src = mtl4_pso_source(desc, dl != nil);
        MTLNewComputePipelineStateCompletionHandler w = ^(id<MTLComputePipelineState> p, NSError *e) {
            mtl4_pso_created(p, src, _img);
            AS_PROGRAM(h(p, e));
        };
        void *r = ((void *(*)(id, SEL, id, id, id, id))_o)(self, _s, desc, dl, opt, outer ? w : h);
        LEAVE; return r;
    });
}
#else
static BOOL mtl4_copy(id enc, RecEnc *e, uint64_t addr, NSUInteger words, id seq, NSDictionary *extra) {
    (void)enc; (void)e; (void)addr; (void)words; (void)seq; (void)extra;
    return NO;
}
static void encode_mtl4_gpu_snapshots(id enc, RecEnc *e, id seq, NSDictionary *extra) {
    (void)enc; (void)e; (void)seq; (void)extra;
}
static void hook_device_mtl4(Class c) { (void)c; }
static void mtl4_blit_op(RecEnc *e) { (void)e; }
#endif

// --------------------------------------------------------------------------- shared events
// The program reading a shared event's value (or waiting for it on the CPU) learns that the
// GPU work signalled up to that value has finished. The program setting the value releases GPU
// work that waits for it: CPU work before the call is ordered before that GPU work.
@interface RecEventSeen : NSObject { @public
    os_unfair_lock lock;
    BOOL init;
    uint64_t val;
} @end
@implementation RecEventSeen @end

static void hook_event_class(Class c) {
    CLAIM_GUARD(@"event", c);
    HOOK(c, "setSignaledValue:", ^void(id self, uint64_t v) {
        ENTER(_n);
        if (outer) emit(@{@"ev": @"host_signal", @"event": @(obj_uid(self)), @"value": @(v)});
        ((void (*)(id, SEL, uint64_t))_o)(self, _s, v);
        LEAVE;
    });
    HOOK(c, "signaledValue", ^uint64_t(id self) {
        ENTER(_n);
        uint64_t v = ((uint64_t (*)(id, SEL))_o)(self, _s);
        if (outer && g_events_on) {
            static const void *kSeen = &kSeen;
            RecEventSeen *seen = objc_getAssociatedObject(self, kSeen);
            if (!seen) {
                LOCK;
                seen = objc_getAssociatedObject(self, kSeen);
                if (!seen) {
                    seen = [RecEventSeen new];
                    objc_setAssociatedObject(self, kSeen, seen, OBJC_ASSOCIATION_RETAIN);
                }
                UNLOCK;
            }
            uint64_t ev_uid = obj_uid(self);
            os_unfair_lock_lock(&seen->lock);
            if (!seen->init || seen->val < v) {
                seen->init = YES;
                seen->val = v;
                emit(@{@"ev": @"host_event", @"event": @(ev_uid), @"value": @(v)});
            }
            os_unfair_lock_unlock(&seen->lock);
            if (g_guard) mtl4_unprotect_completed();
        }
        LEAVE; return v;
    });
    HOOK(c, "waitUntilSignaledValue:timeoutMS:", ^BOOL(id self, uint64_t v, uint64_t ms) {
        ENTER(_n);
        BOOL r = ((BOOL (*)(id, SEL, uint64_t, uint64_t))_o)(self, _s, v, ms);
        if (outer && r) {
            if (g_guard) mtl4_unprotect_completed();
            emit(@{@"ev": @"host_event", @"event": @(obj_uid(self)), @"value": @(v)});
        }
        LEAVE; return r;
    });
    HOOK(c, "notifyListener:atValue:block:", ^void(id self, id listener, uint64_t v, MTLSharedEventNotificationBlock block) {
        ENTER(_n);
        MTLSharedEventNotificationBlock pass = block;
        if (outer && !t_ours && block) {
            MTLSharedEventNotificationBlock copy = [block copy];
            pass = ^(id<MTLSharedEvent> ev, uint64_t value) {
                atomic_fetch_add(&g_handlers, 1);
                t_depth++;
                if (g_events_on) {
                    uint64_t seen = value >= v ? value : v;
                    emit(@{@"ev": @"host_event", @"event": @(obj_uid(ev)), @"value": @(seen), @"via": @"notify"});
                }
                t_depth--;
                atomic_fetch_sub(&g_handlers, 1);
                AS_PROGRAM(copy(ev, value));
            };
        }
        ((void (*)(id, SEL, id, uint64_t, MTLSharedEventNotificationBlock))_o)(self, _s, listener, v, pass);
        LEAVE;
    });
}

// --------------------------------------------------------------------------- init / exit
// Where the program ran, for the start line's "env": its executable, its
// Python (Py_GetVersion, when the executable is a Python), macOS version and build, the GPU and
// its highest Apple GPU family, and the Metal framework's version. A few cheap calls, once per
// process image; library versions come from the library manifest instead.
static NSDictionary *g_env;
static NSString *path_string(const char *p);
static NSString *sysctl_string(const char *name) {
    char buf[256];
    size_t n = sizeof buf;
    return sysctlbyname(name, buf, &n, NULL, 0) == 0 && n > 0 ? @(buf) : nil;
}
static NSDictionary *start_env(id<MTLDevice> dev) {
    NSMutableDictionary *env = [NSMutableDictionary dictionary];
    char exe[PATH_MAX];
    uint32_t n = sizeof exe;
    if (_NSGetExecutablePath(exe, &n) == 0) env[@"executable"] = path_string(exe);
    const char *(*py_version)(void) = (const char *(*)(void))dlsym(RTLD_DEFAULT, "Py_GetVersion");
    const char *pv = py_version ? py_version() : NULL;
    if (pv) env[@"python"] = [[@(pv) componentsSeparatedByString:@" "] firstObject];
    env[@"macos"] = sysctl_string("kern.osproductversion") ?: [NSNull null];
    env[@"macos_build"] = sysctl_string("kern.osversion") ?: [NSNull null];
    env[@"gpu"] = dev.name ?: (id)[NSNull null];
    env[@"gpu_family"] = [NSNull null];
    for (NSInteger f = MTLGPUFamilyApple1 + 15; f >= MTLGPUFamilyApple1; f--)
        if ([dev supportsFamily:(MTLGPUFamily)f]) {
            env[@"gpu_family"] = [NSString stringWithFormat:@"apple%ld", (long)(f - MTLGPUFamilyApple1 + 1)];
            break;
        }
    env[@"metal"] = [[NSBundle bundleWithIdentifier:@"com.apple.Metal"]
                     objectForInfoDictionaryKey:@"CFBundleShortVersionString"] ?: [NSNull null];
    return env;
}

static void write_meta(NSString *phase) {
    NSMutableDictionary *counts = [NSMutableDictionary dictionary];
    LOCK;
    for (id k in g_counts) counts[k] = @([g_counts countForObject:k]);
    NSMutableDictionary *classes = [NSMutableDictionary dictionaryWithCapacity:g_classes.count];
    for (id k in g_classes) classes[k] = [g_classes[k] copy];
    NSMutableDictionary *m = [NSMutableDictionary dictionaryWithDictionary:
        @{@"phase": phase, @"classes": classes, @"counts": counts,
          @"unsupported": [g_unsupported copy],
          @"dispatches": @(atomic_load_explicit(&g_seq, memory_order_relaxed)),
          @"command_buffers": @(atomic_load_explicit(&g_cbid, memory_order_relaxed))}];
    UNLOCK;
    if ([phase isEqualToString:@"start"])
        [m addEntriesFromDictionary:@{@"format": @MTLREC_FORMAT, @"format_version": @MTLREC_FORMAT_VERSION,
                                      @"commit_recheck": @YES,
                                      @"requires": @[@"snapshot-validity", @"blob-store", @"icb-range", @"mtl4-order", @"aligned-chunks"]}];
    if ([phase isEqualToString:@"start"] && g_env) m[@"env"] = g_env;
    if ([phase isEqualToString:@"start"] && g_shared_blobs_path) m[@"blobs_path"] = g_shared_blobs_path;
    if (g_census && ![phase isEqualToString:@"start"]) m[@"census"] = census_dict();
    if ([phase isEqualToString:@"exit"] && atomic_load(&g_meta_lost) &&
        !write_line(&g_meta, @{@"phase": @"note", @"what": @"write-failed", @"file": @"meta"}))
        return;
    write_line(&g_meta, m);
}

// A C string from the program as an NSString: when it is not UTF-8, every non-ASCII byte
// becomes "\xHH".
static NSString *label_string(const char *s) {
    if (!s) return @"";
    NSString *r = [NSString stringWithUTF8String:s];
    if (r) return r;
    NSMutableString *m = [NSMutableString string];
    for (const unsigned char *p = (const unsigned char *)s; *p; p++)
        if (*p < 0x80) [m appendFormat:@"%c", *p];
        else [m appendFormat:@"\\x%02x", *p];
    return m;
}

// Callable from the recorded program (e.g. ctypes.CDLL(None).mtlrec_mark(b"op")): writes
// {"phase": "mark", "label": .., "seq": <seq of the next dispatch>} to the meta file.
__attribute__((visibility("default"))) void mtlrec_mark(const char *label) {
    if (!g_meta_on) return;
    @autoreleasepool {
        LOCK;
        long seq = atomic_load_explicit(&g_seq, memory_order_relaxed);
        write_line(&g_meta, @{@"phase": @"mark", @"label": label_string(label), @"seq": @(seq)});
        UNLOCK;
    }
}

// --------------------------------------------------------------------------- tensor extents
// Called from the recorded program (airlean/pyhook/_airlean_torch_extents.py, through ctypes) around
// each aten op: push/pop the storage extent of every read-only MPS input. While pushed, every
// binding of that MTLBuffer gets "extent": [0, nbytes], "extent_src": "torch-input".
// A storage that is alive owns its MTLBuffer (PyTorch's MPS allocator gives every block its
// own MTLBuffer), so the extent is exact for the duration of the op.
__attribute__((visibility("default"))) void mtlrec_extent_push(unsigned long long buf, unsigned long long nbytes) {
    if (!atomic_load_explicit(&g_recording, memory_order_acquire) || !buf) return;
    @autoreleasepool {
        LOCK;
        if (!g_extents) { UNLOCK; return; }
        uint64_t baddr = 0;
        NSUInteger blen = 0;
        long buid = bufreg_live_meta_locked(buf, &baddr, &blen);
        NSArray *e = g_extents[@(buf)];
        BOOL same = e && (e.count < 3 || [e[2] longValue] == buid);
        long n = same ? [e[0] longValue] : 0;
        unsigned long long nb = same ? MAX([e[1] unsignedLongLongValue], nbytes) : nbytes;
        g_extents[@(buf)] = @[@(n + 1), @(nb), @(buid), @(baddr), @(blen)];
        atomic_store_explicit(&g_extents_count, g_extents.count, memory_order_release);
        UNLOCK;
    }
}

__attribute__((visibility("default"))) void mtlrec_extent_pop(unsigned long long buf) {
    if (!atomic_load_explicit(&g_recording, memory_order_acquire) || !buf) return;
    @autoreleasepool {
        LOCK;
        if (!g_extents) { UNLOCK; return; }
        NSArray *e = g_extents[@(buf)];
        if (e) {
            long n = [e[0] longValue] - 1;
            if (n <= 0) [g_extents removeObjectForKey:@(buf)];
            else g_extents[@(buf)] = @[@(n), e[1], e.count > 2 ? e[2] : @0, e.count > 3 ? e[3] : @0, e.count > 4 ? e[4] : @0];
            atomic_store_explicit(&g_extents_count, g_extents.count, memory_order_release);
        }
        UNLOCK;
    }
}

// Sequence number of the next dispatch (so the caller can bracket an op).
__attribute__((visibility("default"))) long mtlrec_seq(void) {
    if (!atomic_load_explicit(&g_recording, memory_order_acquire)) return -1;
    return atomic_load_explicit(&g_seq, memory_order_relaxed);
}

// The storage of an op's result, known only after the op returned: written to the meta file as
// {"phase": "extent", "buffer", "nbytes", "seq_lo", "seq_hi"}; the loader attaches it to the
// bindings of that MTLBuffer in dispatches [seq_lo, seq_hi) as "torch-output".
__attribute__((visibility("default"))) void mtlrec_extent_out(unsigned long long buf, unsigned long long nbytes, long seq_lo) {
    if (!g_meta_on || !buf || seq_lo < 0) return;
    @autoreleasepool {
        LOCK;
        long seq = atomic_load_explicit(&g_seq, memory_order_relaxed);
        if (seq > seq_lo) {
            write_line(&g_meta, @{@"phase": @"extent", @"buffer": [NSString stringWithFormat:@"0x%llx", buf],
                                  @"nbytes": @(nbytes), @"seq_lo": @(seq_lo), @"seq_hi": @(seq)});
        }
        UNLOCK;
    }
}

// ------------------------------------------------------------------- process start, end, children
// The analysis trusts a recording only when it saw every process that did GPU work end (an
// "exit" or "exec" meta line from each image with a start line), no child was started where the
// recorder cannot follow, and the recorder was loaded before the program ran (lean/AIRLean/Rec/Recording.lean).
static atomic_bool g_started, g_ended; // this image wrote its start line / its exit or exec line
static atomic_bool g_rotating;         // true across mtlrec_rotate exit->start swap
static char *g_self_path;              // the path dyld loaded this dylib from
static dev_t g_self_dev;               // stat(g_self_path) cached at init for symlink-safe child_env
static ino_t g_self_ino;
static BOOL g_self_stat_ok;
static void *g_sigusr1_src;            // retained dispatch_source_t stored as void* so fork_child avoids ARC release
static BOOL g_sigusr1_installed;       // true when mtlrec_init installed mtlrec_sigusr1_handler for g_sigusr1_src
static void mtlrec_sigusr1_handler(int sig) { (void)sig; }

// A program may exit right after committing its last command buffers: their completion
// handlers write the GPU-side snapshots and after-snapshots. Wait for them, at most
// EXIT_WAIT_NS in all; the ones still running are named by a note {what: "unwaited",
// command_buffers} (their GPU copies are missing, so those bindings read as inexact).
#define EXIT_WAIT_NS 2000000000ull
static void wait_committed(void) {
    if (!g_live_cbs) return;
    LOCK;
    NSArray *live = g_live_cbs.allObjects;
    UNLOCK;
    uint64_t end = clock_gettime_nsec_np(CLOCK_UPTIME_RAW) + EXIT_WAIT_NS;
    NSMutableArray *left = [NSMutableArray array];
    for (RecCB *s in live) {
        if (!s->committed) continue;
        while (!s->finished && clock_gettime_nsec_np(CLOCK_UPTIME_RAW) < end) usleep(1000);
        if (!s->finished) [left addObject:@(s->cbid)];
    }
    if (left.count) write_line(&g_meta, @{@"phase": @"note", @"what": @"unwaited", @"command_buffers": left});
}
static void at_exit(void) {
    if (!atomic_load_explicit(&g_started, memory_order_acquire) ||
        getpid() != atomic_load_explicit(&g_pid, memory_order_relaxed)) return;
    if (atomic_exchange_explicit(&g_ended, true, memory_order_seq_cst)) return;
    if (g_sigusr1_src) dispatch_source_cancel((__bridge dispatch_source_t)g_sigusr1_src);
    while (atomic_load_explicit(&g_rotate_inflight, memory_order_seq_cst) > 0) usleep(1000);
    @autoreleasepool { wait_committed(); guard_unprotect_all(); write_meta(@"exit"); }
}

// Text for the exec, spawn, _exit and SIGTERM paths, which also run in a fork child about to exec
// and in a signal handler: async-signal-safe, so no stdio (snprintf may take a lock or allocate),
// no allocation and no Objective-C. A Txt appends to a fixed buffer; `cut` says it was full.
typedef struct { char *p; size_t n, cap; BOOL cut; } Txt;
static void t_mem(Txt *t, const char *s, size_t len) {
    if (t->n + len >= t->cap) { t->cut = YES; len = t->cap - t->n - 1; }
    memcpy(t->p + t->n, s, len);
    t->n += len;
    t->p[t->n] = 0;
}
static void t_str(Txt *t, const char *s) { t_mem(t, s, strlen(s)); }
static void t_num(Txt *t, long long v) {
    char d[24], *q = d + sizeof d;
    unsigned long long u = v < 0 ? 0ull - (unsigned long long)v : (unsigned long long)v;
    *--q = 0;
    do *--q = (char)('0' + u % 10); while (u /= 10);
    if (v < 0) *--q = '-';
    t_str(t, q);
}
// `s` as a JSON string (quoted), cut at UTF-8 codepoint boundaries; invalid bytes escaped as `\\xHH`.
static void t_json(Txt *t, const char *s) {
    static const char hexd[] = "0123456789abcdef";
    t_str(t, "\"");
    for (const unsigned char *p = (const unsigned char *)s; p && *p;) {
        unsigned char c = *p;
        char e[7];
        const char *out = e;
        size_t olen = 0, adv = 1;
        if (c == '"' || c == '\\') { e[0] = '\\'; e[1] = (char)c; olen = 2; }
        else if (c < 0x20) { memcpy(e, "\\u00", 4); e[4] = hexd[c >> 4]; e[5] = hexd[c & 15]; olen = 6; }
        else if (c < 0x80) { e[0] = (char)c; olen = 1; }
        else {
            BOOL c1 = (p[1] & 0xC0) == 0x80, c2 = c1 && (p[2] & 0xC0) == 0x80, c3 = c2 && (p[3] & 0xC0) == 0x80;
            if (c >= 0xC2 && c <= 0xDF && c1) adv = 2;
            else if (c2 && ((c == 0xE0 && p[1] >= 0xA0) || (c == 0xED && p[1] <= 0x9F) ||
                            ((c >= 0xE1 && c <= 0xEC) || c == 0xEE || c == 0xEF))) adv = 3;
            else if (c3 && ((c == 0xF0 && p[1] >= 0x90) || (c == 0xF4 && p[1] <= 0x8F) ||
                            (c >= 0xF1 && c <= 0xF3))) adv = 4;
            if (adv > 1) { out = (const char *)p; olen = adv; }
            else { e[0] = '\\'; e[1] = '\\'; e[2] = 'x'; e[3] = hexd[c >> 4]; e[4] = hexd[c & 15]; olen = 5; }
        }
        if (t->n + olen + 2 >= t->cap) { t->cut = YES; break; }
        t_mem(t, out, olen);
        p += adv;
    }
    t_str(t, "\"");
}

// A meta line from exec/spawn/_exit/signal paths (async-signal-safe, own fd in case fds were closed).
typedef struct { const char *out_path, *meta_path; pid_t pid; uint64_t epoch; } RawMetaTarget;
static _Atomic(char *) g_meta_path;
static _Atomic(RawMetaTarget *) g_meta_target;
static RawMetaTarget g_fork_meta_target;
static void publish_meta_target(const char *out_path, const char *meta_path) {
    atomic_store_explicit(&g_out_path, (char *)out_path, memory_order_release);
    atomic_store_explicit(&g_meta_path, (char *)meta_path, memory_order_release);
    if (!out_path && !meta_path) { atomic_store_explicit(&g_meta_target, NULL, memory_order_release); return; }
    RawMetaTarget *mt = malloc(sizeof *mt);
    if (!mt) return;
    *mt = (RawMetaTarget){out_path, meta_path, atomic_load_explicit(&g_pid, memory_order_relaxed),
                          atomic_load_explicit(&g_epoch, memory_order_relaxed)};
    atomic_store_explicit(&g_meta_target, mt, memory_order_release);
}
static BOOL raw_meta(const char *body, BOOL wait) {
    RawMetaTarget *mt = atomic_load_explicit(&g_meta_target, memory_order_acquire);
    const char *mp = mt ? mt->meta_path : atomic_load_explicit(&g_meta_path, memory_order_acquire);
    if (!mp) return NO;
    pid_t pid = mt ? mt->pid : atomic_load_explicit(&g_pid, memory_order_relaxed);
    uint64_t epoch = mt ? mt->epoch : atomic_load_explicit(&g_epoch, memory_order_relaxed);
    char line[4 * PATH_MAX];
    Txt t = {line, 0, sizeof line, NO};
    t_str(&t, "{"); t_str(&t, body);
    t_str(&t, ",\"pid\":"); t_num(&t, (long long)pid);
    t_str(&t, ",\"epoch\":"); t_num(&t, (long long)epoch);
    t_str(&t, "}\n");
    int fd = -1;
    if (!t.cut) {
        do { fd = open(mp, O_RDWR | O_APPEND | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK); } while (fd < 0 && errno == EINTR);
    }
    if (fd < 0) return NO;
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_uid != geteuid() || st.st_nlink != 1 ||
        (st.st_mode & 0022) != 0) {
        close(fd);
        return NO;
    }
    int fl = fcntl(fd, F_GETFL);
    if (fl < 0 || fcntl(fd, F_SETFL, fl & ~O_NONBLOCK) < 0) {
        close(fd);
        return NO;
    }
    BOOL locked = wait ? (flock_retry(fd, LOCK_EX) == 0) : (flock(fd, LOCK_EX | LOCK_NB) == 0);
    for (int i = 0; !locked && !wait && i < 200; i++) {
        struct timespec ms = {0, 1000000};
        nanosleep(&ms, NULL);
        locked = (flock(fd, LOCK_EX | LOCK_NB) == 0);
    }
    BOOL ok = NO;
    if (locked) {
        off_t end = lseek(fd, 0, SEEK_END);
        (void)truncate_torn_line(fd, &end, YES, NO);
        size_t written = 0;
        while (written < t.n) {
            ssize_t w = write(fd, line + written, t.n - written);
            if (w < 0) { if (errno == EINTR) continue; break; }
            written += (size_t)w;
        }
        ok = (written == t.n);
        if (!ok && end >= 0) (void)ftruncate(fd, end);
        (void)flock_retry(fd, LOCK_UN);
    }
    close(fd);
    return ok;
}

static BOOL raw_emit_clean_exit(const char *sig_name) {
    long seq = atomic_load_explicit(&g_seq, memory_order_seq_cst);
    long cbs = atomic_load_explicit(&g_cbid, memory_order_seq_cst);
    if (!atomic_load_explicit(&g_started, memory_order_acquire) ||
        atomic_load_explicit(&g_rotating, memory_order_acquire) ||
        getpid() != atomic_load_explicit(&g_pid, memory_order_relaxed) ||
        g_census || atomic_load(&g_unsupported_any) || atomic_load(&g_meta_lost) ||
        atomic_load(&g_active_cbs) != 0 ||
        atomic_exchange_explicit(&g_ended, true, memory_order_seq_cst)) return NO;
    char body[192];
    Txt t = {body, 0, sizeof body, NO};
    t_str(&t, "\"phase\":\"exit\",\"unsupported\":[],\"dispatches\":"); t_num(&t, seq);
    t_str(&t, ",\"command_buffers\":"); t_num(&t, cbs);
    if (sig_name) { t_str(&t, ",\"signal\":\""); t_str(&t, sig_name); t_str(&t, "\""); }
    BOOL ok = !t.cut && raw_meta(body, NO);
    if (!ok) atomic_store_explicit(&g_ended, false, memory_order_release);
    return ok;
}

// Async-signal-safe _exit() hook (no ObjC, locks, GCD, or malloc).
static void mtlrec__exit(int status) {
    if (g_meta_on && atomic_load_explicit(&g_started, memory_order_acquire) &&
        !atomic_load_explicit(&g_ended, memory_order_acquire) &&
        !atomic_load_explicit(&g_rotating, memory_order_acquire) &&
        getpid() == atomic_load_explicit(&g_pid, memory_order_relaxed) &&
        !g_census && !atomic_load(&g_unsupported_any) && !atomic_load(&g_meta_lost)) {
        for (int i = 0; i < 100 && atomic_load(&g_active_cbs) > 0; i++) {
            struct timespec ms = {0, 1000000};
            nanosleep(&ms, NULL);
        }
        (void)raw_emit_clean_exit(NULL);
    }
    _exit(status);
}

// SIGTERM ends a process without atexit (multiprocessing's Pool.terminate, a launcher stopping
// its workers). When the program left SIGTERM at its default at start, this handler writes the
// image's exit line ("signal": "SIGTERM") and lets the signal end the process as before; but
// only when that line can claim a complete recording: no recorded GPU work open
// (g_active_cbs), no unsupported API use, no census (the line carries neither), no meta line
// lost (g_meta_lost: its write-failed note would be missing), and the meta file's lock free
// within 200 ms (a thread may be halfway through a line: maybe this one). Otherwise it writes
// nothing, and the image without an exit line makes the run untrusted. Async-signal-safe (see
// Txt). It reads g_seq before g_active_cbs, and a dispatch makes its command buffer active
// before it takes its seq: a dispatch another thread records meanwhile comes after the exit
// line's count (recording.gaps names it).
static const char *crash_sig_name(int sig) {
    switch (sig) {
        case SIGABRT: return "SIGABRT";
        case SIGSEGV: return "SIGSEGV";
        case SIGBUS:  return "SIGBUS";
        case SIGINT:  return "SIGINT";
        case SIGHUP:  return "SIGHUP";
        default:      return "SIGNAL";
    }
}

// Async-signal-safe crash / interrupt handler (G1): writes a `"phase":"crashed"` record with
// the signal name, dispatch count, command-buffer count and active (uncompleted) command-buffer
// count, then restores SIG_DFL and re-raises the signal so the process dies identically.
static void on_crash_signal(int sig) {
    int saved = errno;
    long seq = atomic_load_explicit(&g_seq, memory_order_seq_cst);
    long cbs = atomic_load_explicit(&g_cbid, memory_order_seq_cst);
    long active = atomic_load(&g_active_cbs);
    if (atomic_load_explicit(&g_started, memory_order_acquire) &&
        !atomic_load_explicit(&g_rotating, memory_order_acquire) &&
        getpid() == atomic_load_explicit(&g_pid, memory_order_relaxed) &&
        !atomic_exchange_explicit(&g_ended, true, memory_order_seq_cst)) {
        char body[256];
        Txt t = {body, 0, sizeof body, NO};
        t_str(&t, "\"phase\":\"crashed\",\"signal\":\"");
        t_str(&t, crash_sig_name(sig));
        t_str(&t, "\",\"dispatches\":");
        t_num(&t, seq);
        t_str(&t, ",\"command_buffers\":");
        t_num(&t, cbs);
        t_str(&t, ",\"active_cbs\":");
        t_num(&t, active);
        if (t.cut || !raw_meta(body, NO)) atomic_store_explicit(&g_ended, false, memory_order_release);
    }
    signal(sig, SIG_DFL);
    raise(sig);
    errno = saved;
}

static void on_sigterm(int sig) {
    int saved = errno;
    (void)raw_emit_clean_exit("SIGTERM");
    signal(sig, SIG_DFL);
    raise(sig);           // blocked until this handler returns, then ends the process
    errno = saved;
}
// dyld removes DYLD_* variables for SIP-protected programs, and from the environment they pass
// on: whatever a protected shell or launcher starts runs without the recorder. Other protected
// programs (compilers, git) start nothing that uses the GPU.
static BOOL protected_launcher(const char *path) {
    static const char *dirs[] = {"/bin/", "/sbin/", "/usr/bin/", "/usr/sbin/", "/usr/libexec/", "/System/"};
    static const char *names[] = {"sh", "bash", "zsh", "dash", "ksh", "csh", "tcsh", "env", "xargs",
                                  "nohup", "time", "arch", "xcrun", "python3"};
    BOOL prot = NO;
    for (size_t i = 0; i < sizeof dirs / sizeof *dirs; i++) prot |= !strncmp(path, dirs[i], strlen(dirs[i]));
    const char *base = strrchr(path, '/');
    base = base ? base + 1 : path;
    for (size_t i = 0; prot && i < sizeof names / sizeof *names; i++) if (!strcmp(base, names[i])) return YES;
    return NO;
}
// Async-signal-safe / fork-safe check for whether `path` is a Mach-O signed with the hardened
// runtime (CS_RUNTIME) or CS_RESTRICT without the allow-dyld-environment-variables entitlement
// (dyld strips DYLD_INSERT_LIBRARIES for such children).
static BOOL hardened_binary(const char *path) {
    if (!path || !*path) return NO;
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return NO;
    uint32_t magic = 0;
    if (pread(fd, &magic, sizeof magic, 0) != (ssize_t)sizeof magic) { close(fd); return NO; }
    off_t slice_off = 0;
    if (magic == FAT_CIGAM || magic == FAT_MAGIC) {
        struct fat_header fh;
        if (pread(fd, &fh, sizeof fh, 0) != (ssize_t)sizeof fh) { close(fd); return NO; }
        uint32_t nfat = (magic == FAT_CIGAM) ? ntohl(fh.nfat_arch) : fh.nfat_arch;
        if (nfat > 32) nfat = 32;
        BOOL found = NO;
        for (uint32_t i = 0; i < nfat; i++) {
            struct fat_arch fa;
            if (pread(fd, &fa, sizeof fa, (off_t)(sizeof fh + i * sizeof fa)) != (ssize_t)sizeof fa) break;
            cpu_type_t ct = (magic == FAT_CIGAM) ? (cpu_type_t)ntohl((uint32_t)fa.cputype) : fa.cputype;
            if (ct == CPU_TYPE_ARM64) {
                slice_off = (off_t)((magic == FAT_CIGAM) ? ntohl(fa.offset) : fa.offset);
                found = YES;
                break;
            }
        }
        if (!found) { close(fd); return NO; }
        if (pread(fd, &magic, sizeof magic, slice_off) != (ssize_t)sizeof magic) { close(fd); return NO; }
    }
    if (magic != MH_MAGIC_64) { close(fd); return NO; }
    struct mach_header_64 mh;
    if (pread(fd, &mh, sizeof mh, slice_off) != (ssize_t)sizeof mh) { close(fd); return NO; }
    uint32_t sig_off = 0, sig_sz = 0;
    off_t lcoff = slice_off + (off_t)sizeof mh;
    uint32_t ncmds = mh.ncmds < 4096 ? mh.ncmds : 4096;
    for (uint32_t i = 0; i < ncmds; i++) {
        struct load_command lc;
        if (pread(fd, &lc, sizeof lc, lcoff) != (ssize_t)sizeof lc || lc.cmdsize < sizeof lc) break;
        if (lc.cmd == LC_CODE_SIGNATURE && lc.cmdsize >= sizeof(struct linkedit_data_command)) {
            struct linkedit_data_command ldc;
            if (pread(fd, &ldc, sizeof ldc, lcoff) == (ssize_t)sizeof ldc) {
                sig_off = ldc.dataoff;
                sig_sz = ldc.datasize;
            }
            break;
        }
        lcoff += lc.cmdsize;
    }
    if (!sig_off || sig_sz < 12) { close(fd); return NO; }
    uint32_t sb[3];   // magic, length, count (big-endian)
    if (pread(fd, sb, sizeof sb, slice_off + (off_t)sig_off) != (ssize_t)sizeof sb ||
        ntohl(sb[0]) != 0xfade0cc0u) {
        close(fd);
        return NO;
    }
    uint32_t count = ntohl(sb[2]);
    if (count > 32) count = 32;
    BOOL restricted = NO, allows_dyld = NO;
    for (uint32_t i = 0; i < count; i++) {
        uint32_t idx[2];   // type, offset (big-endian)
        if (pread(fd, idx, sizeof idx, slice_off + (off_t)sig_off + 12 + (off_t)(i * 8)) != (ssize_t)sizeof idx) break;
        uint32_t btype = ntohl(idx[0]), boff = ntohl(idx[1]);
        if (btype == 0 && sig_sz >= 16 && boff <= sig_sz - 16) {   // CSSLOT_CODEDIRECTORY
            uint32_t cd[4];   // magic, length, version, flags
            if (pread(fd, cd, sizeof cd, slice_off + (off_t)sig_off + (off_t)boff) == (ssize_t)sizeof cd &&
                ntohl(cd[0]) == 0xfade0c02u) {
                uint32_t flags = ntohl(cd[3]);
                if (flags & (0x00010000u | 0x00000800u)) restricted = YES;   // CS_RUNTIME | CS_RESTRICT
            }
        } else if (btype == 5 && sig_sz >= 8 && boff <= sig_sz - 8) {   // CSSLOT_ENTITLEMENTS
            uint32_t eh[2];   // magic, length
            if (pread(fd, eh, sizeof eh, slice_off + (off_t)sig_off + (off_t)boff) == (ssize_t)sizeof eh &&
                ntohl(eh[0]) == 0xfade7171u) {
                uint32_t elen = ntohl(eh[1]);
                if (elen > 8 && elen <= 16384 && elen <= sig_sz && boff <= sig_sz - elen) {
                    char ent[16385];
                    size_t nread = elen - 8;
                    if (pread(fd, ent, nread, slice_off + (off_t)sig_off + (off_t)boff + 8) == (ssize_t)nread) {
                        ent[nread] = '\0';
                        const char *ent_key = "com.apple.security.cs.allow-dyld-environment-variables";
                        size_t ent_key_len = strlen(ent_key);
                        const char *end = ent + nread;
                        const char *p = ent;
                        while (p < end) {
                            if (!strncmp(p, "<!--", 4)) {
                                const char *cmt_end = strstr(p + 4, "-->");
                                if (!cmt_end) break;
                                p = cmt_end + 3;
                                continue;
                            }
                            if (!strncmp(p, "<key>", 5)) {
                                const char *ks = p + 5;
                                while (ks < end && (*ks == ' ' || *ks == '\t' || *ks == '\r' || *ks == '\n')) ks++;
                                if ((size_t)(end - ks) >= ent_key_len && !strncmp(ks, ent_key, ent_key_len)) {
                                    const char *kend = ks + ent_key_len;
                                    while (kend < end && (*kend == ' ' || *kend == '\t' || *kend == '\r' || *kend == '\n')) kend++;
                                    if ((size_t)(end - kend) >= 6 && !strncmp(kend, "</key>", 6)) {
                                        const char *v = kend + 6;
                                        while (v < end) {
                                            if (!strncmp(v, "<!--", 4)) {
                                                const char *cmt_end = strstr(v + 4, "-->");
                                                if (!cmt_end) break;
                                                v = cmt_end + 3;
                                                continue;
                                            }
                                            if (!strncmp(v, "<key>", 5) || !strncmp(v, "</dict>", 7)) break;
                                            if (!strncmp(v, "<false", 6)) {
                                                char fc = v[6];
                                                if (fc == '/' || fc == '>' || fc == ' ' || fc == '\t' ||
                                                    fc == '\r' || fc == '\n') break;
                                            }
                                            if (!strncmp(v, "<true", 5)) {
                                                char tc = v[5];
                                                if (tc == '/' || tc == '>' || tc == ' ' || tc == '\t' ||
                                                    tc == '\r' || tc == '\n') {
                                                    allows_dyld = YES;
                                                    break;
                                                }
                                            }
                                            v++;
                                        }
                                        break;
                                    }
                                }
                                p += 5;
                                continue;
                            }
                            p++;
                        }
                    }
                }
            }
        }
    }
    close(fd);
    return restricted && !allows_dyld;
}
// Does a child with this environment load the recorder and write to this recording?
static BOOL env_records(char *const envp[]) {
    BOOL dyld = NO, out = NO;
    RawMetaTarget *mt = atomic_load_explicit(&g_meta_target, memory_order_acquire);
    const char *op = mt ? mt->out_path : atomic_load_explicit(&g_out_path, memory_order_acquire);
    for (char *const *e = envp; e && *e; e++) {
        if (!strncmp(*e, "MTLREC_OUT=", 11)) out = op && !strcmp(*e + 11, op);
        else if (!strncmp(*e, "DYLD_INSERT_LIBRARIES=", 22)) {
            dyld = NO;
            if (g_self_path) {
                size_t self_len = strlen(g_self_path);
                for (const char *p = *e + 22; *p;) {
                    const char *c = strchr(p, ':');
                    size_t len = c ? (size_t)(c - p) : strlen(p);
                    if (len == self_len && !strncmp(p, g_self_path, len)) {
                        dyld = YES;
                        break;
                    }
                    if (!c) break;
                    p = c + 1;
                }
            }
        }
    }
    return dyld && out;
}
// A program image starts at `path` with `argv` and `envp`: replacing this image (exec) or as a
// child. Returns whether it wrote this image's exec line (not in a fork or vfork child: no start
// line). excluded: child_env removed the recorder from envp. The note of a protected
// `PROGRAM -c CMD` also names CMD ("cmd", cut to fit) and its length in bytes ("cmd_len"): the
// analysis reads which programs a shell ran (recording._gpu_free_shell).
static BOOL child_note(const char *path, char *const argv[], char *const envp[], BOOL exec, BOOL excluded) {
    if (!g_meta_on || !path) return NO;
    char body[2 * PATH_MAX + 1024 + 256];    // the path, why, and a -c command cut to 1 KiB
    long seq = atomic_load_explicit(&g_seq, memory_order_seq_cst);
    BOOL ends = NO;
    if (exec && atomic_load_explicit(&g_started, memory_order_acquire) &&
        !atomic_load_explicit(&g_rotating, memory_order_acquire) &&
        getpid() == atomic_load_explicit(&g_pid, memory_order_relaxed) &&
        !g_census && !atomic_load(&g_unsupported_any) && atomic_load(&g_active_cbs) == 0) {
        BOOL can_emit = YES;
        if (atomic_load(&g_meta_lost)) {
            can_emit = raw_meta("\"phase\":\"note\",\"what\":\"write-failed\",\"file\":\"meta\"", YES);
        }
        if (can_emit && !atomic_exchange_explicit(&g_ended, true, memory_order_seq_cst)) {
            Txt t = {body, 0, sizeof body - 32, NO};    // the path is cut to leave room for the count
            t_str(&t, "\"phase\":\"exec\",\"path\":");
            t_json(&t, path);
            t.cap = sizeof body;
            t_str(&t, ",\"dispatches\":");
            t_num(&t, seq);
            if (!t.cut && raw_meta(body, YES)) {
                ends = YES;
            } else {
                atomic_store_explicit(&g_ended, false, memory_order_release);
                atomic_store(&g_meta_lost, true);
            }
        }
    }
    const char *why = protected_launcher(path) ? "protected" : excluded ? "excluded" :
                      !env_records(envp) ? "environment" : hardened_binary(path) ? "hardened" : NULL;
    if (why) {
        Txt t = {body, 0, 2 * PATH_MAX + 96, NO};     // the path is cut to leave room for the rest
        t_str(&t, "\"phase\":\"note\",\"what\":\"unrecorded-child\",\"path\":");
        t_json(&t, path);
        t.cap = sizeof body;
        t_str(&t, ",\"why\":\"");
        t_str(&t, why);
        t_str(&t, "\"");
        if (!strcmp(why, "protected") && argv && argv[0] && argv[1] && !strcmp(argv[1], "-c") && argv[2]) {
            t_str(&t, ",\"cmd\":");
            t.cap = t.n + 1024;
            t_json(&t, argv[2]);
            t.cap = sizeof body;
            t_str(&t, ",\"cmd_len\":");
            t_num(&t, (long long)strlen(argv[2]));
        }
        if (!raw_meta(body, YES)) atomic_store(&g_meta_lost, true);     // a spawn: this image's exit line says so
    }
    return ends;
}
// The exec returned (it failed): this image goes on, and writes its exit line later.
static void exec_failed(BOOL ended) {
    if (!ended) return;
    if (!raw_meta("\"phase\":\"exec-failed\"", YES)) atomic_store(&g_meta_lost, true);
    atomic_store_explicit(&g_ended, false, memory_order_release);
}
// MTLREC_CHILDREN (read at start): 0 all, 1 python, 2 none.
static int g_children;
// The environment for a child at `path`: `envp`, or for a child MTLREC_CHILDREN leaves out a
// copy in `out` without MTLREC_OUT and without this dylib in DYLD_INSERT_LIBRARIES (its other
// libraries stay, in `dyld`). No allocation: this also runs in a fork child about to exec. When
// the copy does not fit, `envp` (the child is recorded after all). An exec of this image itself
// is not a child: callers pass it here only from a fork or vfork child, or for a spawn.
enum { CHILD_ENV_MAX = 2048, CHILD_DYLD_MAX = 4 * PATH_MAX };
static char *const *child_env(const char *path, char *const envp[], char **out, char *dyld, BOOL *excluded) {
    *excluded = NO;
    if (!g_children || !envp || !path) return envp;
    const char *base = strrchr(path, '/');
    base = base ? base + 1 : path;
    if (g_children == 1 && !strncmp(base, "python", 6)) return envp;
    size_t n = 0, k = 0;
    for (char *const *e = envp; *e; e++) {
        if (n + 1 >= CHILD_ENV_MAX) return envp;
        if (!strncmp(*e, "MTLREC_OUT=", 11)) continue;
        if (!strncmp(*e, "DYLD_INSERT_LIBRARIES=", 22) && g_self_path) {
            // the entries other than this dylib, in `dyld`
            memcpy(dyld, "DYLD_INSERT_LIBRARIES=", 23);
            k = 22;
            for (const char *p = *e + 22; *p;) {
                const char *c = strchr(p, ':');
                size_t len = c ? (size_t)(c - p) : strlen(p);
                BOOL mine = len == strlen(g_self_path) && !strncmp(p, g_self_path, len);
                if (!mine && g_self_stat_ok && len > 0 && len < PATH_MAX) {
                    char cand[PATH_MAX];
                    memcpy(cand, p, len);
                    cand[len] = 0;
                    struct stat st;
                    if (stat(cand, &st) == 0 && st.st_dev == g_self_dev && st.st_ino == g_self_ino) mine = YES;
                }
                if (!mine && len) {
                    if (k + len + 2 >= CHILD_DYLD_MAX) return envp;
                    if (k > 22) dyld[k++] = ':';
                    memcpy(dyld + k, p, len);
                    k += len;
                    dyld[k] = 0;
                }
                p += len + (c != NULL);
            }
            if (k > 22) out[n++] = dyld;
            continue;
        }
        out[n++] = *e;
    }
    out[n] = NULL;
    *excluded = YES;
    return out;
}
// A child, not an exec of this image: a fork or vfork child (no start line, or another pid).
static BOOL in_child(void) {
    return !atomic_load_explicit(&g_started, memory_order_acquire) ||
           getpid() != atomic_load_explicit(&g_pid, memory_order_relaxed);
}

static int mtlrec_execve(const char *path, char *const argv[], char *const envp[]) {
    char *env[CHILD_ENV_MAX], dyld[CHILD_DYLD_MAX];
    BOOL excluded = NO;
    if (in_child()) envp = child_env(path, envp, env, dyld, &excluded);
    BOOL ended = child_note(path, argv, envp, YES, excluded);
    // SIGUSR1 uses the caught C handler mtlrec_sigusr1_handler (never SIG_IGN), so POSIX
    // automatically resets it to SIG_DFL on execve without mutating the parent's disposition.
    int r = execve(path, argv, envp);
    int err = errno;
    exec_failed(ended);
    errno = err;
    return r;
}
static BOOL spawn_execs(const posix_spawnattr_t *attr) {
    short f = 0;
    return attr && posix_spawnattr_getflags(attr, &f) == 0 && (f & POSIX_SPAWN_SETEXEC);
}
static int mtlrec_spawn_common(BOOL use_path, pid_t *pid, const char *file, const char *note_path,
                               const posix_spawn_file_actions_t *fa, const posix_spawnattr_t *attr,
                               char *const argv[], char *const envp[]) {
    int saved_errno = errno;
    char *env[CHILD_ENV_MAX], dyld[CHILD_DYLD_MAX];
    BOOL exec = spawn_execs(attr), excluded = NO;
    if (!exec || in_child()) envp = child_env(note_path, envp, env, dyld, &excluded);
    BOOL ended = exec && child_note(note_path, argv, envp, YES, excluded);
    // SIGUSR1 is caught by mtlrec_sigusr1_handler (never SIG_IGN), so posix_spawn resets it to
    // SIG_DFL in the child regardless of whether attr is NULL or non-NULL.
    errno = saved_errno;
    int r = use_path ? posix_spawnp(pid, file, fa, attr, argv, envp)
                     : posix_spawn(pid, file, fa, attr, argv, envp);
    int call_errno = errno;
    if (exec) exec_failed(ended);
    else if (r == 0) child_note(note_path, argv, envp, NO, excluded);
    errno = call_errno;
    return r;
}
static int mtlrec_posix_spawn(pid_t *pid, const char *path, const posix_spawn_file_actions_t *fa,
                              const posix_spawnattr_t *attr, char *const argv[], char *const envp[]) {
    return mtlrec_spawn_common(NO, pid, path, path, fa, attr, argv, envp);
}
// posix_spawnp searches PATH for a name without '/'; the note names the program found.
static int mtlrec_posix_spawnp(pid_t *pid, const char *file, const posix_spawn_file_actions_t *fa,
                               const posix_spawnattr_t *attr, char *const argv[], char *const envp[]) {
    int saved_errno = errno;
    char found[PATH_MAX];
    const char *path = file;
    const char *dirs = getenv("PATH");
    for (const char *d = dirs ? dirs : "/usr/bin:/bin"; file && *file && !strchr(file, '/');) {
        const char *e = strchr(d, ':');
        int n = e ? (int)(e - d) : (int)strlen(d);
        Txt t = {found, 0, sizeof found, NO};
        t_mem(&t, n ? d : ".", n ? (size_t)n : 1);
        t_str(&t, "/");
        t_str(&t, file);
        struct stat st;
        if (!t.cut && stat(found, &st) == 0 && S_ISREG(st.st_mode) && access(found, X_OK) == 0) {
            path = found;
            break;
        }
        if (!e) break;
        d = e + 1;
    }
    errno = saved_errno;
    return mtlrec_spawn_common(YES, pid, file, path, fa, attr, argv, envp);
}
#define DYLD_INTERPOSE(NEW, OLD) \
    __attribute__((used)) static const struct { const void *replacement, *replacee; } interpose_##OLD \
    __attribute__((section("__DATA,__interpose"))) = {(const void *)(uintptr_t)&NEW, (const void *)(uintptr_t)&OLD};
DYLD_INTERPOSE(mtlrec__exit, _exit)
DYLD_INTERPOSE(mtlrec_execve, execve)
DYLD_INTERPOSE(mtlrec_posix_spawn, posix_spawn)
DYLD_INTERPOSE(mtlrec_posix_spawnp, posix_spawnp)

// Was this dylib loaded through DYLD_INSERT_LIBRARIES at launch? A recorder loaded later
// (dlopen) missed the GPU work and the Metal objects made before it.
static BOOL inserted_at_launch(void) {
    const char *ins = getenv("DYLD_INSERT_LIBRARIES");
    struct stat me, st;
    if (!ins || !g_self_path || stat(g_self_path, &me) != 0) return NO;
    char one[PATH_MAX];
    for (const char *p = ins;;) {
        const char *e = strchr(p, ':');
        size_t n = e ? (size_t)(e - p) : strlen(p);
        if (n < sizeof one) {
            memcpy(one, p, n);
            one[n] = 0;
            if (stat(one, &st) == 0 && st.st_dev == me.st_dev && st.st_ino == me.st_ino) return YES;
        }
        if (!e) return NO;
        p = e + 1;
    }
}

// Recording files are created 0600 and folders 0700: snapshots hold the program's data.
// O_RDWR ("a+") allows pread() under LOCK_EX to detect and truncate a torn trailing line or
// incomplete blob record left by a crashed prior writer before appending.
static FILE *open_private_ex(const char *p, BOOL *out_created) {
    if (out_created) *out_created = NO;
    int fd = -1;
    BOOL created = NO;
    for (int attempt = 0; attempt < 8; attempt++) {
        do { fd = open(p, O_RDWR | O_APPEND | O_CREAT | O_EXCL | O_CLOEXEC | O_NOFOLLOW, 0600); } while (fd < 0 && errno == EINTR);
        if (fd >= 0) {
            created = YES;
            break;
        }
        if (errno != EEXIST) return NULL;
        do { fd = open(p, O_RDWR | O_APPEND | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK); } while (fd < 0 && errno == EINTR);
        if (fd >= 0) {
            created = NO;
            break;
        }
        if (errno != ENOENT) return NULL;
    }
    if (fd < 0) return NULL;
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_uid != geteuid() ||
        st.st_nlink != 1 || fchmod(fd, 0600) != 0) {
        close(fd);
        return NULL;
    }
    if (!created) {
        int fl = fcntl(fd, F_GETFL);
        if (fl < 0 || fcntl(fd, F_SETFL, fl & ~O_NONBLOCK) < 0) {
            close(fd);
            return NULL;
        }
    }
    FILE *f = fdopen(fd, "a+");
    if (!f) {
        close(fd);
        return NULL;
    }
    if (out_created) *out_created = created;
    return f;
}
static FILE *open_private(const char *p) {
    return open_private_ex(p, NULL);
}
static FILE *open_shared_blobs(const char *p) {
    int fd;
    do { fd = open(p, O_RDWR | O_APPEND | O_CREAT | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK, 0600); } while (fd < 0 && errno == EINTR);
    if (fd < 0) return NULL;
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_uid != geteuid() ||
        st.st_nlink != 1 || fchmod(fd, 0600) != 0) {
        close(fd);
        return NULL;
    }
    int fl = fcntl(fd, F_GETFL);
    if (fl < 0 || fcntl(fd, F_SETFL, fl & ~O_NONBLOCK) < 0) {
        close(fd);
        return NULL;
    }
    FILE *f = fdopen(fd, "a+");
    if (!f) close(fd);
    return f;
}

// Paths are bytes: never through a format string, which reads %s in the system encoding.
static FILE *open_side_ex(const char *out, const char *suffix, BOOL *out_created) {
    char p[PATH_MAX];
    if (snprintf(p, sizeof p, "%s%s", out, suffix) >= (int)sizeof p) return NULL;
    return open_private_ex(p, out_created);
}
static FILE *open_side(const char *out, const char *suffix) {
    return open_side_ex(out, suffix, NULL);
}
static NSString *path_string(const char *p) {
    if (!p) return @"";
    NSString *s = [[NSFileManager defaultManager] stringWithFileSystemRepresentation:p length:strlen(p)];
    return s ?: label_string(p);
}

static void init_lock(void) {
    pthread_mutexattr_t a;
    pthread_mutexattr_init(&a);
    pthread_mutexattr_settype(&a, PTHREAD_MUTEX_RECURSIVE);
    pthread_mutex_init(&g_lock, &a);
    pthread_mutex_init(&g_hook_lock, &a);
    pthread_mutex_init(&g_cb_init_lock, NULL);
    pthread_cond_init(&g_cb_init_cond, NULL);
    pthread_mutex_init(&g_commit_lock, NULL);
    pthread_mutex_init(&g_blob_lock, NULL);
    pthread_mutex_init(&g_stage_lock, NULL);
}

static void new_epoch(void) {
    atomic_store_explicit(&g_pid, getpid(), memory_order_relaxed);
    atomic_store_explicit(&g_epoch, clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW), memory_order_relaxed);
}

// fork(): the lock is held across it, so no other thread is half-way through a line or a map.
// Lock order: g_hook_lock -> g_cb_init_lock -> g_commit_lock -> g_stage_lock -> g_blob_lock -> g_lock -> g_guard_spin.
// The child has only the forking thread: it gets a fresh lock, a new epoch, and its own open
// file descriptions (shared ones would make flock() order nothing between parent and child).
// Its counters continue the parent's. Metal itself does not work in a fork child.
static void fork_prepare(void) {
    pthread_mutex_lock(&g_hook_lock);
    pthread_mutex_lock(&g_cb_init_lock);
    pthread_mutex_lock(&g_commit_lock);
    pthread_mutex_lock(&g_stage_lock);
    pthread_mutex_lock(&g_blob_lock);
    LOCK;
    g_fork_guard_locked = g_guard;
    if (g_fork_guard_locked) guard_spin_lock_nosig(&g_fork_guard_mask);
}
static void fork_parent(void) {
    if (g_fork_guard_locked) {
        g_fork_guard_locked = NO;
        guard_spin_unlock_nosig(&g_fork_guard_mask);
    }
    UNLOCK;
    pthread_mutex_unlock(&g_blob_lock);
    pthread_mutex_unlock(&g_stage_lock);
    pthread_mutex_unlock(&g_commit_lock);
    pthread_mutex_unlock(&g_cb_init_lock);
    pthread_mutex_unlock(&g_hook_lock);
}
static void lazy_reopen_file_locked(FILE **fp) {
    const char *out_path = atomic_load_explicit(&g_out_path, memory_order_acquire);
    if (!out_path) return;
    if (fp == &g_out) *fp = open_side(out_path, "");
    else if (fp == &g_meta && g_meta_on) *fp = open_side(out_path, ".meta.jsonl");
    else if (fp == &g_events && g_events_on) *fp = open_side(out_path, ".events.jsonl");
    else if (fp == &g_after && g_after_on) *fp = open_side(out_path, ".after.jsonl");
    else if (fp == &g_gpu && g_gpu_on) *fp = open_side(out_path, ".gpu.jsonl");
}
static void lazy_reopen_blobs_locked(void) {
    if (g_blobs || !g_blobs_on) return;
    const char *out_path = atomic_load_explicit(&g_out_path, memory_order_acquire);
    g_blobs = g_shared_blobs_cpath ? open_shared_blobs(g_shared_blobs_cpath)
                                   : (out_path ? open_side(out_path, ".blobs") : NULL);
    g_blob_known_end = -1;
}
static void fork_child(void) {
    init_lock();
    guard_reset_child();
    new_epoch();
    RawMetaTarget *prev_mt = atomic_load_explicit(&g_meta_target, memory_order_acquire);
    g_fork_meta_target.out_path = prev_mt ? prev_mt->out_path : atomic_load_explicit(&g_out_path, memory_order_acquire);
    g_fork_meta_target.meta_path = prev_mt ? prev_mt->meta_path : atomic_load_explicit(&g_meta_path, memory_order_acquire);
    g_fork_meta_target.pid = atomic_load_explicit(&g_pid, memory_order_relaxed);
    g_fork_meta_target.epoch = atomic_load_explicit(&g_epoch, memory_order_relaxed);
    atomic_store_explicit(&g_meta_target, &g_fork_meta_target, memory_order_release);
    atomic_store_explicit(&g_started, false, memory_order_release);
    atomic_store_explicit(&g_ended, false, memory_order_release);   // no start line in this image
    atomic_store_explicit(&g_rotating, false, memory_order_release);
    atomic_store_explicit(&g_rotate_inflight, 0, memory_order_release);
    if (g_sigusr1_installed) {
        struct sigaction cur;
        if (sigaction(SIGUSR1, NULL, &cur) == 0 && cur.sa_handler == mtlrec_sigusr1_handler) {
            struct sigaction dfl = {0};
            dfl.sa_handler = SIG_DFL;
            sigemptyset(&dfl.sa_mask);
            sigaction(SIGUSR1, &dfl, NULL);   // libdispatch sources do not survive fork(); restore default SIGUSR1
        }
        g_sigusr1_installed = NO;
    }
    g_sigusr1_src = NULL; // plain void* store: never invokes ARC _objc_release after fork()
    // Async-signal-safe cleanup: close raw fds and clear FILE* globals without touching stdio locks
    // or allocator. Any post-fork write before exec lazily reopens its own independent description.
    FILE **files[] = {&g_out, &g_meta, &g_events, &g_after, &g_gpu, &g_blobs};
    for (int i = 0; i < 6; i++) {
        if (*files[i]) {
            int fd = fileno(*files[i]);
            if (fd >= 0) close(fd);
            *files[i] = NULL;
        }
    }
    g_blob_known_end = -1;
    atomic_store_explicit(&g_forked_closed, true, memory_order_release);
}

// ------------------------------------------------------------------- in-process API
// Called from the recorded program through ctypes (airlean/client.py; docs/usage.md).
//
// mtlrec_pause / mtlrec_resume: while paused, the calling thread's Metal calls pass through
// unrecorded, like the recorder's own nested calls; pauses nest. Other threads go on being
// recorded. AIRLean pauses around its own in-process analysis. GPU work of a paused thread is
// missing from the recording without a note: pause only around work that is not to be checked.
__attribute__((visibility("default"))) void mtlrec_pause(void) { t_depth++; }
__attribute__((visibility("default"))) void mtlrec_resume(void) { if (t_depth > 0) t_depth--; }

// Range extents: from mtlrec_extent_range(buf, offset, nbytes) until mtlrec_extent_range_end(buf,
// offset), a binding of the MTLBuffer `buf` whose offset lies in [offset, offset + nbytes) gets
// "extent": [offset, offset + nbytes], "extent_src": "annotation", unless a tensor extent applies:
// the program says the kernel may address only those bytes through it (ggml tensors share one
// MTLBuffer). The newest range holding the offset wins. A read outside it is reported as
// "oob-annotated", per the program's annotation, never CONFIRMED (lean/AIRLean/Sem/Finder.lean).
__attribute__((visibility("default"))) void mtlrec_extent_range(unsigned long long buf, unsigned long long offset,
                                                                unsigned long long nbytes) {
    if (!atomic_load_explicit(&g_recording, memory_order_acquire) || !buf || offset + nbytes < offset) return;
    @autoreleasepool {
        LOCK;
        if (!g_ranges) { UNLOCK; return; }
        uint64_t baddr = 0;
        NSUInteger blen = 0;
        long buid = bufreg_live_meta_locked(buf, &baddr, &blen);
        NSMutableArray *a = g_ranges[@(buf)];
        if (!a) g_ranges[@(buf)] = a = [NSMutableArray array];
        [a addObject:@[@(offset), @(offset + nbytes), @(buid), @(baddr), @(blen)]];
        atomic_store_explicit(&g_ranges_count, g_ranges.count, memory_order_release);
        UNLOCK;
    }
}
__attribute__((visibility("default"))) void mtlrec_extent_range_end(unsigned long long buf, unsigned long long offset) {
    if (!atomic_load_explicit(&g_recording, memory_order_acquire) || !buf) return;
    @autoreleasepool {
        LOCK;
        if (!g_ranges) { UNLOCK; return; }
        NSMutableArray *a = g_ranges[@(buf)];
        for (NSInteger i = (NSInteger)a.count - 1; i >= 0; i--)
            if ([a[(NSUInteger)i][0] unsignedLongLongValue] == offset) { [a removeObjectAtIndex:(NSUInteger)i]; break; }
        if (a && !a.count) [g_ranges removeObjectForKey:@(buf)];
        atomic_store_explicit(&g_ranges_count, g_ranges.count, memory_order_release);
        UNLOCK;
    }
}
static void range_extent(id<MTLBuffer> b, NSUInteger off, NSUInteger alloc, NSMutableDictionary *bb) {
    if (atomic_load_explicit(&g_ranges_count, memory_order_acquire) == 0) return;
    LOCK;
    for (NSArray *r in [g_ranges[@((uintptr_t)(__bridge void *)b)] reverseObjectEnumerator]) {
        if (!extent_matches_buf_locked(b, r, 2)) continue;
        unsigned long long lo = [r[0] unsignedLongLongValue], hi = [r[1] unsignedLongLongValue];
        if (lo <= off && off < hi && hi <= alloc) {
            bb[@"extent"] = @[r[0], r[1]];
            bb[@"extent_src"] = @"annotation";
            break;
        }
    }
    UNLOCK;
}

// mtlrec_rotate(path): go on recording into the recording `path` (and its side files) as a new
// process image. The current files get this image's exit line; `path` gets a start line with a new epoch, counters from 0 (seq, events n, the snapshot
// budget, dedupe), a blob store of its own, the library manifest lines again and the late-load
// note if there was one.
// Buffers write their "buffer" event again in the new file when next used. Returns 0; -1 when
// not recording here (no recorder, a fork child) or path is empty; -2 when GPU work recorded
// in the current files has not completed after 5 s (its late lines -- GPU snapshots, after
// snapshots, invalid lines -- would land in the new image under seqs of the old one); -3
// when `path` cannot be opened. The caller makes sure no other thread encodes GPU work during
// the call and no command buffer or encoder of the program stays open across it (airlean/analyze.py
// synchronizes MLX and PyTorch first). Old path strings are not freed: exec and spawn hooks
// may read them without the lock.
static BOOL g_late;                     // the recorder was loaded after the program started
static char *g_out_base;                // initial MTLREC_OUT path (read-only after mtlrec_init)
static atomic_long g_rotate_seq;        // auto-numbered segment counter for SIGUSR1 rotation
__attribute__((visibility("default"))) int mtlrec_rotate(const char *path);

static char *read_rotate_target(void) {
    if (!g_out_base || !*g_out_base) return NULL;
    char *ctl = NULL;
    if (asprintf(&ctl, "%s.rotate-target", g_out_base) < 0 || !ctl) return NULL;
    int fd;
    do { fd = open(ctl, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK); } while (fd < 0 && errno == EINTR);
    if (fd < 0) {
        free(ctl);
        return NULL;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_uid != geteuid() ||
        st.st_nlink != 1 || (st.st_mode & 0022) != 0 || st.st_size <= 0 || st.st_size >= PATH_MAX) {
        close(fd);
        free(ctl);
        return NULL;
    }
    int fl = fcntl(fd, F_GETFL);
    if (fl < 0 || fcntl(fd, F_SETFL, fl & ~O_NONBLOCK) < 0) {
        close(fd);
        free(ctl);
        return NULL;
    }
    char buf[PATH_MAX];
    size_t got = 0;
    while (got < sizeof(buf) - 1) {
        ssize_t nr = read(fd, buf + got, sizeof(buf) - 1 - got);
        if (nr < 0) {
            if (errno == EINTR) continue;
            close(fd);
            free(ctl);
            return NULL;
        }
        if (nr == 0) break;
        got += (size_t)nr;
    }
    if (got == sizeof(buf) - 1) {
        char extra = 0;
        ssize_t nr;
        do { nr = read(fd, &extra, 1); } while (nr < 0 && errno == EINTR);
        if (nr != 0) {
            close(fd);
            free(ctl);
            return NULL;
        }
    }
    close(fd);
    struct stat st2;
    if (lstat(ctl, &st2) == 0 && st2.st_dev == st.st_dev && st2.st_ino == st.st_ino) {
        unlink(ctl);
    }
    free(ctl);
    if (got == 0 || memchr(buf, '\0', got) != NULL) return NULL;
    buf[got] = '\0';
    size_t n = got;
    if (n > 0 && buf[n - 1] == '\n') {
        buf[--n] = '\0';
    }
    if (n == 0) return NULL;
    if (buf[0] == ' ' || buf[n - 1] == ' ') return NULL;
    for (size_t i = 0; i < n; i++) {
        unsigned char c = (unsigned char)buf[i];
        if (c < 32 || c == 127) return NULL;
    }
    return strdup(buf);
}

static char *next_segment_path(void) {
    char *explicit_target = read_rotate_target();
    if (explicit_target) return explicit_target;
    if (!g_out_base || !*g_out_base) return NULL;
    long seg = atomic_fetch_add(&g_rotate_seq, 1) + 1;
    size_t len = strlen(g_out_base);
    char *out = NULL;
    if (len > 6 && strcmp(g_out_base + len - 6, ".jsonl") == 0) {
        if (asprintf(&out, "%.*s.seg%ld.jsonl", (int)(len - 6), g_out_base, seg) < 0) return NULL;
    } else {
        if (asprintf(&out, "%s.seg%ld", g_out_base, seg) < 0) return NULL;
    }
    return out;
}

static void rotate_from_signal(void) {
    atomic_fetch_add_explicit(&g_rotate_inflight, 1, memory_order_seq_cst);
    if (atomic_load_explicit(&g_started, memory_order_acquire) &&
        !atomic_load_explicit(&g_ended, memory_order_seq_cst) &&
        getpid() == atomic_load_explicit(&g_pid, memory_order_relaxed)) {
        char *next_path = next_segment_path();
        if (next_path) {
            int rc = mtlrec_rotate(next_path);
            if (rc != 0 && rc != -1 && !atomic_load_explicit(&g_ended, memory_order_acquire)) {
                write_line(&g_meta, @{@"phase": @"note", @"what": @"rotate-failed",
                                      @"path": path_string(next_path), @"why": [NSString stringWithFormat:@"rc=%d", rc]});
            }
            free(next_path);
        }
    }
    atomic_fetch_sub_explicit(&g_rotate_inflight, 1, memory_order_seq_cst);
}

__attribute__((visibility("default"))) int mtlrec_rotate(const char *path) {
    if (!atomic_load_explicit(&g_recording, memory_order_acquire) || !path || !*path ||
        !atomic_load_explicit(&g_started, memory_order_acquire) ||
        atomic_load_explicit(&g_ended, memory_order_acquire) ||
        getpid() != atomic_load_explicit(&g_pid, memory_order_relaxed)) return -1;
    @autoreleasepool {
        for (int i = 0;; i++) {
            pthread_mutex_lock(&g_blob_lock);   // before LOCK, as in fork_prepare
            LOCK;
            if (!g_out || !atomic_load_explicit(&g_started, memory_order_acquire) ||
                atomic_load_explicit(&g_ended, memory_order_acquire) ||
                getpid() != atomic_load_explicit(&g_pid, memory_order_relaxed)) {
                UNLOCK;
                pthread_mutex_unlock(&g_blob_lock);
                return -1;
            }
            if (g_npend == 0 && !g_pend_lost && atomic_load(&g_handlers) == 0 &&
                atomic_load(&g_active_cbs) == 0 && g_opaque == 0) break;   // keeps the locks
            UNLOCK;
            pthread_mutex_unlock(&g_blob_lock);
            if (i >= 500) return -2;
            usleep(10000);
        }
        // Pre-open all new files and allocate paths before mutating or closing anything so a
        // mid-rotate open failure leaves the current recording intact.
        FILE *out = open_private(path);
        char *new_out_path = out ? strdup(path) : NULL;
        char *meta_path = NULL;
        if (new_out_path && asprintf(&meta_path, "%s.meta.jsonl", path) < 0) meta_path = NULL;
        FILE **files[] = {&g_meta, &g_events, &g_after, &g_gpu, &g_blobs};
        const char *suffix[] = {".meta.jsonl", ".events.jsonl", ".after.jsonl", ".gpu.jsonl", ".blobs"};
        int nrot = g_shared_blobs_path ? 4 : 5;
        FILE *new_files[5] = {NULL, NULL, NULL, NULL, NULL};
        BOOL ok = (out != NULL && new_out_path != NULL && meta_path != NULL);
        for (int i = 0; ok && i < nrot; i++) {
            if (*files[i]) {
                new_files[i] = open_side(path, suffix[i]);
                if (!new_files[i]) ok = NO;
            }
        }
        if (!ok) {
            for (int i = 0; i < nrot; i++) if (new_files[i]) fclose(new_files[i]);
            if (out) fclose(out);
            free(new_out_path);
            free(meta_path);
            UNLOCK;
            pthread_mutex_unlock(&g_blob_lock);
            return -3;
        }
        if (g_guard) guard_drain_traps();
        atomic_store_explicit(&g_rotating, true, memory_order_seq_cst);
        write_line(&g_meta, @{@"phase": @"note", @"what": @"rotated", @"path": path_string(path)});
        write_meta(@"exit");
        atomic_store(&g_meta_lost, false);
        for (int i = 0; i < g_census_used; i++) atomic_store(&g_census_n[i], 0);   // the new image counts its own
        fclose(g_out);
        g_out = out;
        for (int i = 0; i < nrot; i++)
            if (*files[i]) {
                fclose(*files[i]);
                *files[i] = new_files[i];
            }
        NSArray *savedSrcs = nil;
        if (!g_shared_blobs_path) {
            // the new store holds none of the old one's blobs: preserve cached source/dag texts
            savedSrcs = g_src_blobs.count ? [g_src_blobs.allKeys copy] : nil;
            blobset_clear(&g_blob_set);
            g_blob_known_end = -1;
            [g_src_blobs removeAllObjects];
        }
        new_epoch();
        publish_meta_target(new_out_path, meta_path);
        atomic_store_explicit(&g_seq, 0, memory_order_release);
        atomic_store_explicit(&g_evn, 0, memory_order_release);
        atomic_store_explicit(&g_out_bytes, 0, memory_order_relaxed);
        atomic_store_explicit(&g_budget_reserved, 0, memory_order_relaxed);
        atomic_fetch_add_explicit(&g_gen, 1, memory_order_acq_rel);
        if (savedSrcs.count && g_blobs) {
            for (NSString *src in savedSrcs) {
                NSData *u = [src dataUsingEncoding:NSUTF8StringEncoding];
                NSString *bid = u ? store_blob_locked(u.bytes, u.length) : nil;
                if (bid) g_src_blobs[src] = bid;
            }
        }
        [g_sigs removeAllObjects];
        [g_counts removeAllObjects];
        [g_unsupported removeAllObjects];
        atomic_store(&g_unsupported_any, false);
        write_meta(@"start");
        for (NSDictionary *l in g_liblines) write_line(&g_meta, l);
        if (g_late) write_line(&g_meta, @{@"phase": @"note", @"what": @"late-load"});
        atomic_store_explicit(&g_rotating, false, memory_order_seq_cst);
        UNLOCK;
        pthread_mutex_unlock(&g_blob_lock);
    }
    return 0;
}

__attribute__((constructor)) static void mtlrec_init(void) {
    const char *out = getenv("MTLREC_OUT");
    if (!out || !*out) return;
    @autoreleasepool {
        init_lock();
        new_epoch();
        Dl_info self;
        if (dladdr((const void *)&g_lock, &self) && self.dli_fname) {
            g_self_path = strdup(self.dli_fname);
            struct stat st;
            if (g_self_path && stat(g_self_path, &st) == 0) {
                g_self_dev = st.st_dev;
                g_self_ino = st.st_ino;
                g_self_stat_ok = YES;
            }
        }
        BOOL out_created = NO, meta_created = NO;
        g_out = open_private_ex(out, &out_created);
        if (!g_out) { fprintf(stderr, "[mtlrec] cannot open %s\n", out); return; }
        char *init_out_path = strdup(out);
        g_out_base = strdup(out);
        g_meta = open_side_ex(out, ".meta.jsonl", &meta_created);
        g_meta_on = (g_meta != NULL);
        char *mp = NULL;
        if (asprintf(&mp, "%s.meta.jsonl", out) < 0) mp = NULL;
        publish_meta_target(init_out_path, mp);
        const char *s = getenv("MTLREC_EVENTS");
        if (!(s && strcmp(s, "0") == 0))
            g_events = open_side(out, ".events.jsonl");
        g_events_on = (g_events != NULL);
        s = getenv("MTLREC_SNAPSHOT");
        g_snapshot = s && *s && strcmp(s, "0") != 0;
        s = getenv("MTLREC_SNAPSHOT_PRIVATE");
        g_snap_private = g_snapshot && !(s && strcmp(s, "0") == 0);
        s = getenv("MTLREC_AFTER");
        g_after_on = s && *s && strcmp(s, "0") != 0;
        if (g_after_on) {
            g_after = open_side(out, ".after.jsonl");
            if (!g_after) g_after_on = NO;
        }
        s = getenv("MTLREC_GPU_ERROR_STATUS");
        g_encoder_status = s && *s && strcmp(s, "0") != 0;
        s = getenv("MTLREC_GPU_SNAPSHOT");
        if (!g_snapshot || !s || !*s) {
            g_gpu_snap = g_snapshot ? 1 : 0;
        } else {
            errno = 0;
            char *end = NULL;
            long v = strtol(s, &end, 10);
            if (errno == 0 && end && end != s && *end == '\0' && v >= 0 && v <= INT_MAX) {
                g_gpu_snap = (int)v;
            } else {
                g_gpu_snap = 1;
            }
        }
        if (g_gpu_snap) g_gpu = open_side(out, ".gpu.jsonl");
        g_gpu_on = (g_gpu != NULL);
        s = getenv("MTLREC_GPU_INFLIGHT");
        if (s && s[0] >= '0' && s[0] <= '9') {
            errno = 0;
            char *end = NULL;
            unsigned long long v = strtoull(s, &end, 10);
            unsigned long long max_cap = 16ull << 30;
            if (errno == 0 && end && end != s && *end == '\0' && v > 0) {
                g_gpu_inflight_max = (v > max_cap) ? max_cap : v;
            }
        }
        g_src_blobs = [NSMutableDictionary new];
        s = getenv("MTLREC_BLOB_CODEC");
        if (s && *s) {
            if (strcmp(s, "zlib") == 0) g_blob_codec = 1;
            else if (strcmp(s, "shuffle-zlib") == 0 || strcmp(s, "shuffle4-zlib") == 0) {
                g_blob_codec = 2;
                g_blob_level = 6;
            } else if (strcmp(s, "shuffle2-zlib") == 0) {
                g_blob_codec = 4;
                g_blob_level = 6;
            } else if (strcmp(s, "lz4") == 0) g_blob_codec = 3;
            else g_blob_codec = 0;
        }
        s = getenv("MTLREC_BLOB_LEVEL");
        if (s && *s) {
            long lv = strtol(s, NULL, 10);
            if (lv >= 1 && lv <= 9) g_blob_level = (int)lv;
        }
        if (g_snapshot || g_after_on) {
            const char *bf = getenv("MTLREC_BLOB_FILE");
            if (bf && *bf) {
                g_blobs = open_shared_blobs(bf);
                if (g_blobs) {
                    g_shared_blobs_path = path_string(bf);
                    g_shared_blobs_cpath = strdup(bf);
                    preload_blob_ids(g_blobs);
                }
            }
            if (!g_blobs) g_blobs = open_side(out, ".blobs");
        }
        g_blobs_on = (g_blobs != NULL);
        atomic_store_explicit(&g_recording, true, memory_order_release);
        g_copy_psos = [NSMutableArray array];
        s = getenv("MTLREC_SNAPSHOT_MAX");
        if (s && *s) g_snap_max = strtoull(s, NULL, 10);
        s = getenv("MTLREC_SNAPSHOT_WINDOW");
        g_snap_window = !(s && strcmp(s, "0") == 0);
        s = getenv("MTLREC_MAX_BYTES");
        if (s && *s) g_max_bytes = strtoull(s, NULL, 10);
        s = getenv("MTLREC_DEDUPE_N");
        if (s && *s) g_dedupe_n = strtol(s, NULL, 10);
        g_sigs = [NSCountedSet new];
        g_keepsigs = [NSMutableSet new];
        s = getenv("MTLREC_KEEP_KERNELS");
        if (s && *s) {
            g_keep_kernels = [NSMutableSet new];
            g_keep_patterns = [NSMutableArray new];
            for (NSString *k in [@(s) componentsSeparatedByString:@","]) {
                NSString *t = [k stringByTrimmingCharactersInSet:[NSCharacterSet whitespaceCharacterSet]];
                if (!t.length) continue;
                if ([t containsString:@"*"] || [t containsString:@"?"] || [t containsString:@"["])
                    [g_keep_patterns addObject:t];
                else
                    [g_keep_kernels addObject:t];
            }
            if (!g_keep_patterns.count) g_keep_patterns = nil;
            if (!g_keep_kernels.count) g_keep_kernels = nil;
        }
        s = getenv("MTLREC_CHILDREN");
        g_children = !s || !strcmp(s, "all") ? 0 : !strcmp(s, "python") ? 1 : !strcmp(s, "none") ? 2 : 0;
        if (s && g_children == 0 && strcmp(s, "all"))
            fprintf(stderr, "[mtlrec] MTLREC_CHILDREN=%s is not all, python or none: all children are recorded\n", s);
        s = getenv("MTLREC_CENSUS");
        g_census = s && *s && strcmp(s, "0") != 0;
        g_census_done = [NSMutableSet new];
        s = getenv("MTLREC_TRACE");
        g_trace = s && *s && strcmp(s, "0") != 0;
        s = getenv("MTLREC_LIBDIR");
        g_libdir = (s && *s) ? path_string(s) : [[path_string(out) stringByDeletingLastPathComponent] stringByAppendingPathComponent:@"libs"];
        g_waits = [NSMutableArray array];
        g_enq = [NSHashTable weakObjectsHashTable];
        g_extents = [NSMutableDictionary new];
        g_ranges = [NSMutableDictionary new];
        atomic_store_explicit(&g_extents_count, 0, memory_order_release);
        atomic_store_explicit(&g_ranges_count, 0, memory_order_release);
        g_live_cbs = [NSHashTable weakObjectsHashTable];
        g_rsets = [NSHashTable weakObjectsHashTable];
        g_icbreg = [NSMutableDictionary new];
        g_psoreg = [NSMutableDictionary new];
        g_bufreg = NULL;
        g_bufreg_n = 0; g_bufreg_cap = 0; g_bufreg_dead = 0; g_bufreg_dirty = NO;
        atomic_store_explicit(&g_va_lo, 0, memory_order_release);
        atomic_store_explicit(&g_va_hi, 0, memory_order_release);
        g_counts = [NSCountedSet new];
        g_hooked = [NSMutableSet new];
        g_ourImps = [NSMutableSet new];
        g_classes = [NSMutableDictionary new];
        g_unsupported = [NSMutableArray new];
        g_libfiles = [NSMutableSet new];
        g_liblines = [NSMutableArray new];

        // Discover the concrete classes by creating dummy objects (before hooking).
        const char *no_gpu_env = getenv("AIRLEAN_NO_GPU");
        BOOL skip_gpu = (no_gpu_env && *no_gpu_env && strcmp(no_gpu_env, "0") != 0);
        id<MTLDevice> dev = skip_gpu ? nil : MTLCreateSystemDefaultDevice();
        if (dev && [[dev name] rangeOfString:@"Paravirtual" options:NSCaseInsensitiveSearch].location != NSNotFound) {
            dev = nil;
        }
        if (!dev) {
            fprintf(stderr, "[mtlrec] no Metal device\n");
            atomic_store_explicit(&g_recording, false, memory_order_release);
            struct stat out_st, meta_st;
            BOOL unlink_out = (out_created && g_out && fstat(fileno(g_out), &out_st) == 0 && S_ISREG(out_st.st_mode) && out_st.st_size == 0);
            BOOL unlink_meta = (meta_created && g_meta && fstat(fileno(g_meta), &meta_st) == 0 && S_ISREG(meta_st.st_mode) && meta_st.st_size == 0);
            FILE **to_close[] = {&g_out, &g_meta, &g_events, &g_after, &g_gpu, &g_blobs};
            for (size_t ci = 0; ci < sizeof(to_close) / sizeof(to_close[0]); ci++) {
                if (*to_close[ci]) { fclose(*to_close[ci]); *to_close[ci] = NULL; }
            }
            struct stat chk;
            if (unlink_out && lstat(out, &chk) == 0 && chk.st_dev == out_st.st_dev &&
                chk.st_ino == out_st.st_ino && chk.st_size == 0) {
                unlink(out);
            }
            if (unlink_meta && mp && lstat(mp, &chk) == 0 && chk.st_dev == meta_st.st_dev &&
                chk.st_ino == meta_st.st_ino && chk.st_size == 0) {
                unlink(mp);
            }
            g_meta_on = NO; g_children = 0;
            g_events_on = NO; g_after_on = NO; g_gpu_on = NO; g_blobs_on = NO;
            RawMetaTarget *old_mt = atomic_load_explicit(&g_meta_target, memory_order_relaxed);
            publish_meta_target(NULL, NULL);
            free(old_mt);
            free(init_out_path);
            free(mp);
            free(g_out_base);
            g_out_base = NULL;
            return;
        }
        id<MTLCommandQueue> q = [dev newCommandQueue];
        id<MTLCommandBuffer> cb = [q commandBuffer];
        id<MTLComputeCommandEncoder> ce = [cb computeCommandEncoder];
        Class ceClass = object_getClass(ce);
        [ce endEncoding];
        id<MTLComputeCommandEncoder> ce2 = [cb computeCommandEncoderWithDispatchType:MTLDispatchTypeConcurrent];
        Class ce2Class = object_getClass(ce2);
        [ce2 endEncoding];
        id<MTLBlitCommandEncoder> be = [cb blitCommandEncoder];
        Class beClass = object_getClass(be);
        [be endEncoding];
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:@"kernel void mtlrec_dummy(device int *a [[buffer(0)]]) { a[0] = 1; }"
                                               options:nil error:&err];
        MTLFunctionConstantValues *cv = [MTLFunctionConstantValues new];
        MTLHeapDescriptor *hd = [MTLHeapDescriptor new];
        hd.size = 1 << 16;
        id<MTLHeap> heap = [dev newHeapWithDescriptor:hd];
        MTLIndirectCommandBufferDescriptor *icd = [MTLIndirectCommandBufferDescriptor new];
        icd.commandTypes = MTLIndirectCommandTypeConcurrentDispatch;
        icd.inheritBuffers = NO;
        icd.inheritPipelineState = NO;
        icd.maxKernelBufferBindCount = 1;
        id<MTLIndirectCommandBuffer> icb = [dev newIndirectCommandBufferWithDescriptor:icd maxCommandCount:1 options:0];
        id icmd = icb ? [icb indirectComputeCommandAtIndex:0] : nil;
        id<MTLSharedEvent> sev = [dev newSharedEvent];
        id rset = nil;
        if (@available(macOS 15.0, *)) rset = [dev newResidencySetWithDescriptor:[MTLResidencySetDescriptor new] error:nil];

        for (id<MTLDevice> d in MTLCopyAllDevices()) hook_device_class(object_getClass(d));
        hook_device_class(object_getClass(dev));
        hook_queue_class(object_getClass(q));
        hook_cb_class(object_getClass(cb));
        hook_compute_encoder_class(ceClass);
        hook_compute_encoder_class(ce2Class);
        hook_blit_encoder_class(beClass);
        if (lib) hook_library_class(object_getClass(lib));
        hook_fcv_class(object_getClass(cv));
        hook_fcv_class([MTLFunctionConstantValues class]);
        if (heap) hook_heap_class(object_getClass(heap));
        if (icb) hook_icb_class(object_getClass(icb));
        if (icmd) hook_icmd_class(object_getClass(icmd));
        if (sev) hook_event_class(object_getClass(sev));
        if (rset) hook_residency_set_class(object_getClass(rset));
        t_depth++;            // the recorder's own queries (start_env): not the program's
        g_env = start_env(dev);
        write_meta(@"start");
        t_depth--;
        atomic_store_explicit(&g_started, true, memory_order_release);
        if (!inserted_at_launch()) {
            g_late = YES;
            fprintf(stderr, "[mtlrec] loaded after the program started: earlier GPU work is not recorded\n");
            write_line(&g_meta, @{@"phase": @"note", @"what": @"late-load"});
        }
        atexit(at_exit);
        struct sigaction term;
        if (!sigaction(SIGTERM, NULL, &term) && term.sa_handler == SIG_DFL) {
            term = (struct sigaction){.sa_handler = on_sigterm};
            sigaction(SIGTERM, &term, NULL);
        }
        static const int crash_sigs[] = {SIGABRT, SIGSEGV, SIGBUS};
        for (size_t i = 0; i < sizeof(crash_sigs) / sizeof(crash_sigs[0]); i++) {
            struct sigaction cur;
            if (!sigaction(crash_sigs[i], NULL, &cur) && cur.sa_handler == SIG_DFL) {
                struct sigaction sa = {.sa_handler = on_crash_signal};
                sigaction(crash_sigs[i], &sa, NULL);
            }
        }
        // Install guard_handler AFTER on_crash_signal so genuine SIGBUS/SIGSEGV faults chain to on_crash_signal.
        s = getenv("MTLREC_GUARD");
        if (s && *s && strcmp(s, "0") != 0 && g_events_on) {
            g_guard = YES;
            guard_install();
        }
        const char *rsig = getenv("MTLREC_ROTATE_SIGNAL");
        if (!(rsig && strcmp(rsig, "0") == 0)) {
            struct sigaction usr1;
            if (!sigaction(SIGUSR1, NULL, &usr1) && usr1.sa_handler == SIG_DFL) {
                dispatch_queue_t rq = dispatch_queue_create("org.airlean.mtlrec.rotate", DISPATCH_QUEUE_SERIAL);
                dispatch_source_t src = dispatch_source_create(DISPATCH_SOURCE_TYPE_SIGNAL, SIGUSR1, 0, rq);
                if (src) {
                    struct sigaction sa = {0};
                    sa.sa_handler = mtlrec_sigusr1_handler;
                    sa.sa_flags = SA_RESTART;
                    sigemptyset(&sa.sa_mask);
                    if (sigaction(SIGUSR1, &sa, NULL) == 0) {
                        g_sigusr1_installed = YES;
                        dispatch_source_set_event_handler(src, ^{ rotate_from_signal(); });
                        dispatch_resume(src);
                        g_sigusr1_src = (__bridge_retained void *)src;
                    } else {
                        dispatch_source_cancel(src);
                        dispatch_resume(src);
                    }
                }
            }
        }
        pthread_atfork(fork_prepare, fork_parent, fork_child);
    }
}
