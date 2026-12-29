// provenance.m — Hook plumbing, API census, provenance, gpuResourceID, render PSOs, VFTs & dylibs
#import "internal.h"

// --------------------------------------------------------------------------- hook plumbing

static void census_wrap(Class c);
MTLREC_INTERNAL IMP prep_hook(Class c, SEL s) {
    Method m = class_getInstanceMethod(c, s);
    if (!m) return NULL;
    IMP cur = method_getImplementation(m);
    LOCK;
    BOOL ours = [g_ourImps containsObject:[NSValue valueWithPointer:(const void *)cur]];
    UNLOCK;
    return ours ? NULL : cur;   // inherited from an already-hooked superclass: covered
}
MTLREC_INTERNAL void install_hook(Class c, SEL s, id block) {
    Method m = class_getInstanceMethod(c, s);
    IMP imp = imp_implementationWithBlock(block);
    LOCK; [g_ourImps addObject:[NSValue valueWithPointer:(const void *)imp]]; UNLOCK;
    class_replaceMethod(c, s, imp, method_getTypeEncoding(m));
}
MTLREC_INTERNAL BOOL claim(NSString *cat, Class c) {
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
MTLREC_INTERNAL int g_census;
static IMP g_census_imp[CENSUS_N];
static Class g_census_cls[CENSUS_N];
static SEL g_census_sel[CENSUS_N];
MTLREC_INTERNAL _Atomic unsigned long long g_census_n[CENSUS_N];
MTLREC_INTERNAL int g_census_used;
static BOOL g_census_full;                 // the table ran out: some methods are not counted
MTLREC_INTERNAL NSMutableSet *g_census_done;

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
MTLREC_INTERNAL NSDictionary *census_dict(void) {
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


MTLREC_INTERNAL const void *kIOQueueSerial = &kIOQueueSerial;

// --------------------------------------------------------------------------- provenance
static NSArray *dylib_list(NSArray *ls);
MTLREC_INTERNAL NSDictionary *compile_options_dict(MTLCompileOptions *o) {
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

MTLREC_INTERNAL void set_prov(id obj, NSDictionary *prov) {
    if (obj && prov) objc_setAssociatedObject(obj, kProv, prov, OBJC_ASSOCIATION_RETAIN);
}
MTLREC_INTERNAL NSDictionary *get_prov(id obj) { return obj ? objc_getAssociatedObject(obj, kProv) : nil; }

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

MTLREC_INTERNAL NSString *save_lib_data(NSData *data) {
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
MTLREC_INTERNAL NSMutableSet *g_libfiles;
MTLREC_INTERNAL NSMutableArray *g_liblines;
MTLREC_INTERNAL void manifest_library(NSString *path) {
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
MTLREC_INTERNAL void lib_created(id lib, NSDictionary *prov, NSString *img) {
    if (!lib) return;
    if (!prov[@"library_origin"]) manifest_library(prov[@"library_path"]);
    set_prov(lib, with_caller(prov, img));
    hook_library_class(object_getClass(lib));
}

// function provenance = library provenance + name + constants
MTLREC_INTERNAL NSDictionary *resolve_function_constants(id fn, id lib, NSString *name, NSDictionary *constsByKey) {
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

MTLREC_INTERNAL void fn_created(id fn, id lib, NSString *name, NSDictionary *constsByKey) {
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
MTLREC_INTERNAL BOOL kernel_is_kept(NSString *k) {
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

MTLREC_INTERNAL NSString *json_sha256(id obj) {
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

MTLREC_INTERNAL NSString *code_key(NSDictionary *p) {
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
MTLREC_INTERNAL NSString *system_caller(void *ra) {
    Dl_info info;
    if (!ra || !dladdr(ra, &info) || !info.dli_fname || strncmp(info.dli_fname, "/System/", 8)) return nil;
    if (strstr(info.dli_fname, "/Metal.framework/") || strstr(info.dli_fname, "/MetalTools.framework/")
        || !strncmp(info.dli_fname, "/System/Library/Extensions/", 27)) return nil;   // the API, its layers, the driver
    return @(info.dli_fname);
}
// The image outside /System/ that called a hooked method (libtorch passing its metallib as data):
// airlean/analyze.py / lean/AIRLean/Rec/Recording.lean consumer tracks the loader image. nil for /System/ callers.
MTLREC_INTERNAL NSString *loader_image(void *ra) {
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

MTLREC_INTERNAL NSError *err_from_out(void *err) {
    if (!err) return nil;
    id obj = *(__unsafe_unretained id *)err;
    return [obj isKindOfClass:[NSError class]] ? (NSError *)obj : nil;
}

MTLREC_INTERNAL void record_build_failure(NSString *kind, NSString *api, NSString *name,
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

MTLREC_INTERNAL void pso_failed(NSString *api, id fn, NSString *img, NSError *err) {
    NSDictionary *fp = fn ? get_prov(fn) : nil;
    NSString *name = [fp[@"kernel"] isKindOfClass:[NSString class]] ? fp[@"kernel"] : nil;
    if (!name.length && fn) {
        @try { name = [(id<MTLFunction>)fn name]; } @catch (NSException *ex) {}
    }
    NSString *lp = [fp[@"library_path"] isKindOfClass:[NSString class]] ? fp[@"library_path"] : nil;
    NSString *ci = [fp[@"caller_image"] isKindOfClass:[NSString class]] ? fp[@"caller_image"] : img;
    record_build_failure(@"pipeline", api, name, lp, ci, err);
}

MTLREC_INTERNAL void fn_failed(NSString *api, id lib, NSString *name, NSError *err) {
    NSDictionary *lp = lib ? get_prov(lib) : nil;
    NSString *path = [lp[@"library_path"] isKindOfClass:[NSString class]] ? lp[@"library_path"] : nil;
    NSString *ci = [lp[@"caller_image"] isKindOfClass:[NSString class]] ? lp[@"caller_image"] : nil;
    record_build_failure(@"function", api, name, path, ci, err);
}

MTLREC_INTERNAL NSDictionary *pso_pipeline_stats(id pso) {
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
MTLREC_INTERNAL void pso_created(id pso, id fn, NSString *img) {
    pso_created_base(pso, fn, img, YES);
}
static BOOL store_text_blob(NSString *s) {
    NSData *u = [s dataUsingEncoding:NSUTF8StringEncoding];
    return u && store_blob(u.bytes, u.length) != nil;
}
MTLREC_INTERNAL void ensure_linked_blob(id pso, NSDictionary *prov, NSMutableDictionary *d) {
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
MTLREC_INTERNAL NSDictionary *dag_prov(id dag, NSArray *fns) {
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

MTLREC_INTERNAL NSDictionary *stitched_prov(MTLStitchedLibraryDescriptor *desc) {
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
MTLREC_INTERNAL void pso_desc_created(id pso, MTLComputePipelineDescriptor *desc, NSString *img) {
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
static NSMapTable *g_rid_maps[RID_KIND_COUNT];
static const void *kRidTag = &kRidTag;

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

MTLREC_INTERNAL void register_rid_kind(id obj, int kind) {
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

MTLREC_INTERNAL void register_resource_obj(id obj) {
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
    } else if ([obj conformsToProtocol:@protocol(MTLRenderPipelineState)]) {
        register_rid_kind(obj, RID_RENDER_PSO);
    } else if (![obj conformsToProtocol:@protocol(MTLBuffer)] &&
               [obj respondsToSelector:@selector(gpuResourceID)]) {
        register_rid_kind(obj, RID_OTHER);
    }
}

MTLREC_INTERNAL id lookup_rid_kind(uint64_t rid, int kind) {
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

MTLREC_INTERNAL NSDictionary *vertex_descriptor_dict(MTLVertexDescriptor *vd) {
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

MTLREC_INTERNAL void render_pso_created(id pso, MTLRenderPipelineDescriptor *desc, NSString *img) {
    if (!pso) return;
    hook_pso_ift_class(object_getClass(pso));
    register_rid_kind(pso, RID_RENDER_PSO);
    if (!desc) return;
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
    uint8_t colorWriteMask = 0;
    BOOL rasterEnabled = NO;
    BOOL hasFrag = NO;
    @try {
        rasterEnabled = desc.isRasterizationEnabled;
        hasFrag = (desc.fragmentFunction != nil);
        for (NSUInteger i = 0; i < 8; i++) {
            MTLRenderPipelineColorAttachmentDescriptor *ca = desc.colorAttachments[i];
            if (!ca || ca.pixelFormat == MTLPixelFormatInvalid) continue;
            MTLColorWriteMask wm = ca.writeMask;
            [colors addObject:@{
                @"index": @(i),
                @"pixel_format": @((NSUInteger)ca.pixelFormat),
                @"write_mask": @((NSUInteger)wm),
            }];
            if (rasterEnabled && hasFrag && wm != MTLColorWriteMaskNone) {
                colorWriteMask |= (uint8_t)(1u << i);
            }
        }
    } @catch (NSException *ex) {}
    if (!rasterEnabled || !hasFrag) colorWriteMask = 0;
    NSMutableDictionary *pipe = [NSMutableDictionary dictionary];
    pipe[@"color_attachments"] = colors;
    pipe[@"color_write_mask"] = @(colorWriteMask);
    pipe[@"depth_attachment_pixel_format"] = @((NSUInteger)desc.depthAttachmentPixelFormat);
    pipe[@"stencil_attachment_pixel_format"] = @((NSUInteger)desc.stencilAttachmentPixelFormat);
    pipe[@"raster_sample_count"] = @(desc.rasterSampleCount ?: 1);
    pipe[@"rasterization_enabled"] = @(rasterEnabled);
    pipe[@"input_primitive_topology"] = @((NSUInteger)desc.inputPrimitiveTopology);
    p[@"color_write_mask"] = @(colorWriteMask);
    p[@"pipeline"] = pipe;
    set_prov(pso, p);
}

MTLREC_INTERNAL void mesh_pso_created(id pso, id descObj, NSString *img) {
    if (!pso) return;
    hook_pso_ift_class(object_getClass(pso));
    register_rid_kind(pso, RID_RENDER_PSO);
    if (!descObj) return;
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
        uint8_t colorWriteMask = 0;
        BOOL rasterEnabled = NO;
        BOOL hasFrag = NO;
        @try {
            rasterEnabled = desc.isRasterizationEnabled;
            hasFrag = (desc.fragmentFunction != nil);
            for (NSUInteger i = 0; i < 8; i++) {
                MTLRenderPipelineColorAttachmentDescriptor *ca = desc.colorAttachments[i];
                if (!ca || ca.pixelFormat == MTLPixelFormatInvalid) continue;
                MTLColorWriteMask wm = ca.writeMask;
                [colors addObject:@{
                    @"index": @(i),
                    @"pixel_format": @((NSUInteger)ca.pixelFormat),
                    @"write_mask": @((NSUInteger)wm),
                }];
                if (rasterEnabled && hasFrag && wm != MTLColorWriteMaskNone) {
                    colorWriteMask |= (uint8_t)(1u << i);
                }
            }
        } @catch (NSException *ex) {}
        if (!rasterEnabled || !hasFrag) colorWriteMask = 0;
        NSMutableDictionary *pipe = [NSMutableDictionary dictionary];
        pipe[@"color_attachments"] = colors;
        pipe[@"color_write_mask"] = @(colorWriteMask);
        pipe[@"depth_attachment_pixel_format"] = @((NSUInteger)desc.depthAttachmentPixelFormat);
        pipe[@"stencil_attachment_pixel_format"] = @((NSUInteger)desc.stencilAttachmentPixelFormat);
        pipe[@"raster_sample_count"] = @(desc.rasterSampleCount ?: 1);
        pipe[@"rasterization_enabled"] = @(rasterEnabled);
        pipe[@"payload_memory_length"] = @(desc.payloadMemoryLength);
        pipe[@"max_total_threads_per_object_threadgroup"] = @(desc.maxTotalThreadsPerObjectThreadgroup);
        pipe[@"max_total_threads_per_mesh_threadgroup"] = @(desc.maxTotalThreadsPerMeshThreadgroup);
        p[@"color_write_mask"] = @(colorWriteMask);
        p[@"pipeline"] = pipe;
        set_prov(pso, p);
    }
}

MTLREC_INTERNAL void tile_pso_created(id pso, id descObj, NSString *img) {
    if (!pso) return;
    hook_pso_ift_class(object_getClass(pso));
    register_rid_kind(pso, RID_RENDER_PSO);
    if (!descObj) return;
    MTLTileRenderPipelineDescriptor *desc = (MTLTileRenderPipelineDescriptor *)descObj;
    NSMutableDictionary *p = [NSMutableDictionary dictionary];
    p[@"stage"] = @"tile";
    NSDictionary *tp = render_fn_prov(desc.tileFunction, img);
    if (tp) {
        p[@"tile_function"] = tp;
        for (NSString *k in @[@"kernel", @"library_kind", @"library_path", @"source",
                              @"compile_options", @"function_constants", @"caller_image", @"loader_image"])
            if (tp[k]) p[k] = tp[k];
    }
    NSMutableArray *colors = [NSMutableArray array];
    uint8_t colorWriteMask = 0;
    NSUInteger rasterSampleCount = 1;
    BOOL tgMatchesTile = NO;
    NSUInteger maxThreads = 0;
    @try {
        rasterSampleCount = desc.rasterSampleCount ?: 1;
        tgMatchesTile = desc.threadgroupSizeMatchesTileSize;
        if ([desc respondsToSelector:@selector(maxTotalThreadsPerThreadgroup)])
            maxThreads = desc.maxTotalThreadsPerThreadgroup;
        for (NSUInteger i = 0; i < 8; i++) {
            MTLTileRenderPipelineColorAttachmentDescriptor *ca = desc.colorAttachments[i];
            if (!ca || ca.pixelFormat == MTLPixelFormatInvalid) continue;
            [colors addObject:@{
                @"index": @(i),
                @"pixel_format": @((NSUInteger)ca.pixelFormat),
            }];
            // Do not assume every declared tile color attachment is written (read-only tile shaders
            // must declare matching attachment pixel formats without writing them).
        }
    } @catch (NSException *ex) {}
    NSMutableDictionary *pipe = [NSMutableDictionary dictionary];
    pipe[@"color_attachments"] = colors;
    pipe[@"color_write_mask"] = @(colorWriteMask);
    pipe[@"raster_sample_count"] = @(rasterSampleCount);
    pipe[@"threadgroup_size_matches_tile_size"] = @(tgMatchesTile);
    if (maxThreads > 0) pipe[@"max_total_threads_per_threadgroup"] = @(maxThreads);
    p[@"color_write_mask"] = @(colorWriteMask);
    p[@"pipeline"] = pipe;
    set_prov(pso, p);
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
@implementation RecVft
@end
@implementation RecVftUse
@end
MTLREC_INTERNAL const void *kVft = &kVft;
MTLREC_INTERNAL const void *kVftBind = &kVftBind;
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
MTLREC_INTERNAL void vft_unbind(RecEnc *e, NSUInteger idx) {
    if (!e) return;
    NSMutableDictionary *b = objc_getAssociatedObject(e, kVftBind);
    if (b) {
        [b removeObjectForKey:@(idx)];
        e->tables = b.count > 0;
    }
}

// The encoder state's table at buffer index idx (nil: none). Replaces any buffer/bytes/RT slot at idx.
MTLREC_INTERNAL void vft_bind(RecEnc *e, id table, NSUInteger idx) {
    if (!e || idx >= MAXB) return;
    e->bufs[idx] = nil;
    e->buf_uids[idx] = 0;
    e->bytes[idx] = nil;
    e->nilset[idx] = NO;
    [e->rtSlots removeIndex:idx];
    [e->rtIftSlots removeIndex:idx];
    [e->rtIftObjs removeObjectForKey:@(idx)];
    e->rtIft = (e->rtIftSlots.count > 0);
    [e->rtAccels removeObjectForKey:@(idx)];
    LOCK;
    e->accelUids[idx] = 0;
    e->accelUntracked[idx] = NO;
    UNLOCK;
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
MTLREC_INTERNAL void put_function_tables(NSMutableDictionary *d, RecEnc *e, long seq) {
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

MTLREC_INTERNAL void hook_pso_class(Class c) {
    CLAIM_GUARD(@"pso", c);
    hook_pso_ift_class(c);
    HOOK(c, "newVisibleFunctionTableWithDescriptor:", ^void *(id self, MTLVisibleFunctionTableDescriptor *desc) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id))_o)(self, _s, desc);
        if (outer && r) vft_created((__bridge id)r, self, desc.functionCount);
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

MTLREC_INTERNAL void dylib_created(id dyl, NSDictionary *lp, NSString *path) {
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
MTLREC_INTERNAL NSDictionary *offload_compile_options(NSDictionary *co, int depth) {
    if (![co isKindOfClass:[NSDictionary class]] || depth <= 0) return co;
    NSArray *libs = co[@"libraries"];
    if (![libs isKindOfClass:[NSArray class]] || !libs.count) return co;
    NSMutableDictionary *mc = [co mutableCopy];
    mc[@"libraries"] = offload_dylib_list(libs, depth - 1);
    return mc;
}
MTLREC_INTERNAL NSArray *offload_dylib_list(NSArray *ls, int depth) {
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

MTLREC_INTERNAL void hook_device_dylib(Class c) {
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

