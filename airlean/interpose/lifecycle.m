// lifecycle.m — Init/exit, exported C ABI (mtlrec_*), tensor extents, process lifecycle & rotation
#import "internal.h"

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
MTLREC_INTERNAL void lazy_reopen_file_locked(FILE **fp) {
    const char *out_path = atomic_load_explicit(&g_out_path, memory_order_acquire);
    if (!out_path) return;
    if (fp == &g_out) *fp = open_side(out_path, "");
    else if (fp == &g_meta && g_meta_on) *fp = open_side(out_path, ".meta.jsonl");
    else if (fp == &g_events && g_events_on) *fp = open_side(out_path, ".events.jsonl");
    else if (fp == &g_after && g_after_on) *fp = open_side(out_path, ".after.jsonl");
    else if (fp == &g_gpu && g_gpu_on) *fp = open_side(out_path, ".gpu.jsonl");
}
MTLREC_INTERNAL void lazy_reopen_blobs_locked(void) {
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
MTLREC_INTERNAL void range_extent(id<MTLBuffer> b, NSUInteger off, NSUInteger alloc, NSMutableDictionary *bb) {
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
