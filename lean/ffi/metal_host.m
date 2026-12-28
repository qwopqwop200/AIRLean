/*
 * airlean-metal-host (lean/ffi/metal_host.m)
 *
 * Standalone Python-free Objective-C Metal host bridge for AIRLean.
 * Lives 100% outside Lean 4's TCB; communicates with Lean strictly over stdout JSON.
 *
 * Usage:
 *   airlean-metal-host --info
 *   airlean-metal-host --run <file.metallib> --kernel <name> --grid <N|WxHxD> --tg <T|TxTyTz>
 *                      [--buffers <K>] [--buf-bytes <B>]
 *   airlean-metal-host --record <out-dir> [--dylib <path>] [--quiet] [--no-snapshot] [--timeout <sec>] -- <cmd> [args...]
 *   airlean-metal-host --replay <spec.json>
 */

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <CommonCrypto/CommonDigest.h>
#include <crt_externs.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <mach-o/dyld.h>
#include <math.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

enum { kMaxMetalComputeBuffers = 31 };
static const NSUInteger kMaxMetalSetBytesLength = 4096;
static const unsigned long long kMaxMetalFunctionConstantIndex = 65535ULL;
static const NSUInteger kMaxReplayRepeats = 100;
static const NSUInteger kMaxReexecOutputBytes = 16U * 1024U * 1024U;
static const uint64_t kMaxSpecFileBytes = 256ULL * 1024ULL * 1024ULL;
static const double kDefaultReplayTimeoutSec = 60.0;
static const double kMaxTimeoutSec = 86400.0;
static const char *const kShaderValReexecEnv = "AIRLEAN_HOST_SHADER_VAL_REEXEC";

static void print_json(NSDictionary *dict) {
    NSError *err = nil;
    NSData *data = [NSJSONSerialization dataWithJSONObject:dict options:NSJSONWritingSortedKeys error:&err];
    if (!data || err) {
        fprintf(stdout, "{\"ok\":false,\"error\":\"json serialization failed\"}\n");
        return;
    }
    fwrite(data.bytes, 1, data.length, stdout);
    fputc('\n', stdout);
    fflush(stdout);
}

static int emit_error(NSString *errMsg, int code) {
    print_json(@{ @"ok": @NO, @"error": errMsg ?: @"unknown error" });
    return code;
}

static int emit_run_error(NSString *devName, NSString *kernelName, NSString *errMsg, int code) {
    NSMutableDictionary *d = [@{ @"ok": @NO, @"error": errMsg ?: @"unknown error" } mutableCopy];
    if (devName) d[@"device"] = devName;
    if (kernelName) d[@"kernel"] = kernelName;
    print_json(d);
    return code;
}

static int emit_record_error(NSString *outDir, NSString *dylib, NSString *errMsg, int code) {
    NSMutableDictionary *d = [@{ @"ok": @NO, @"error": errMsg ?: @"unknown error" } mutableCopy];
    if (outDir) d[@"out_dir"] = outDir;
    if (dylib) d[@"dylib"] = dylib;
    print_json(d);
    return code;
}

static int emit_replay_error(NSString *deviceName, NSString *gpuFamily, NSString *kernelName,
                             NSString *errMsg, NSString *svStderr, int code) {
    print_json(@{
        @"ok": @NO,
        @"device": deviceName ?: @"",
        @"gpu_family": gpuFamily ?: @"",
        @"kernel": kernelName ?: @"",
        @"status": @"error",
        @"error": errMsg ?: @"unknown replay error",
        @"shader_validation_stderr": svStderr ?: @"",
        @"elapsed_ns": @(0),
        @"max_total_threads_per_threadgroup": @(0),
        @"thread_execution_width": @(0),
        @"outputs": @[],
    });
    return code;
}

static NSString *format_exception(NSException *ex) {
    return [NSString stringWithFormat:@"uncaught %@: %@", ex.name ?: @"NSException", ex.reason ?: @""];
}

static void safe_end_encoding(id<MTLComputeCommandEncoder> enc, BOOL ended) {
    if (enc && !ended) {
        @try { [enc endEncoding]; } @catch (NSException *innerEx) { (void)innerEx; }
    }
}

static NSString *detect_apple_gpu_family(id<MTLDevice> device) {
    static const struct { NSInteger family; const char *label; } families[] = {
        { 1011, "Apple11" }, { 1010, "Apple10" }, { 1009, "Apple9" },
        { 1008, "Apple8"  }, { 1007, "Apple7"  },
    };
    for (size_t i = 0; i < sizeof(families) / sizeof(families[0]); i++) {
        if ([device supportsFamily:(MTLGPUFamily)families[i].family]) {
            return [NSString stringWithUTF8String:families[i].label];
        }
    }
    return @"Unknown";
}

static BOOL parse_size3(const char *arg, MTLSize *outSize) {
    if (!arg || !*arg) return NO;
    unsigned long long vals[3] = { 1, 1, 1 };
    const char *p = arg;
    for (int i = 0; i < 3; i++) {
        if (*p < '0' || *p > '9') return NO;
        errno = 0;
        char *end = NULL;
        unsigned long long v = strtoull(p, &end, 10);
        if (errno == ERANGE || end == p || v == 0) return NO;
        vals[i] = v;
        if (*end == '\0') break;
        if ((*end == 'x' || *end == 'X' || *end == ',') && i < 2) p = end + 1;
        else return NO;
    }
    *outSize = MTLSizeMake((NSUInteger)vals[0], (NSUInteger)vals[1], (NSUInteger)vals[2]);
    return YES;
}

static BOOL parse_uint_arg(const char *arg, NSUInteger *outVal, BOOL allowZero) {
    if (!arg || arg[0] < '0' || arg[0] > '9') return NO;
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(arg, &end, 10);
    if (errno == ERANGE || end == arg || *end != '\0' || (!allowZero && v == 0)) return NO;
    *outVal = (NSUInteger)v;
    return YES;
}

static BOOL parse_pos_double_arg(const char *arg, double *outVal, double maxVal) {
    if (!arg || !*arg || arg[0] == '-' || arg[0] == '+' || arg[0] == ' ' || arg[0] == '\t') return NO;
    errno = 0;
    char *end = NULL;
    double v = strtod(arg, &end);
    if (errno == ERANGE || !end || end == arg || *end != '\0' || !isfinite(v) || v <= 0.0 || v > maxVal) {
        return NO;
    }
    *outVal = v;
    return YES;
}

static BOOL is_json_bool(id obj) {
    return [obj isKindOfClass:[NSNumber class]] &&
           CFGetTypeID((__bridge CFTypeRef)obj) == CFBooleanGetTypeID();
}

static BOOL is_json_number_not_bool(id obj) {
    return [obj isKindOfClass:[NSNumber class]] &&
           CFGetTypeID((__bridge CFTypeRef)obj) != CFBooleanGetTypeID() &&
           ![obj isKindOfClass:[NSDecimalNumber class]];
}

static BOOL parse_strict_u64_key(NSString *keyStr, unsigned long long *outVal) {
    if (!keyStr || keyStr.length == 0) return NO;
    const char *s = keyStr.UTF8String;
    NSUInteger utf8Len = [keyStr lengthOfBytesUsingEncoding:NSUTF8StringEncoding];
    if (!s || utf8Len == 0 || s[0] < '0' || s[0] > '9') return NO;
    if (s[0] == '0' && utf8Len > 1) return NO;
    errno = 0;
    char *endPtr = NULL;
    unsigned long long v = strtoull(s, &endPtr, 10);
    if (errno == ERANGE || !endPtr || endPtr == s || *endPtr != '\0' ||
        (NSUInteger)(endPtr - s) != utf8Len) return NO;
    *outVal = v;
    return YES;
}

static BOOL parse_json_uint(id obj, NSUInteger *outVal, BOOL allowZero) {
    if (![obj isKindOfClass:[NSNumber class]] ||
        CFGetTypeID((__bridge CFTypeRef)obj) == CFBooleanGetTypeID() ||
        [obj isKindOfClass:[NSDecimalNumber class]]) {
        return NO;
    }
    NSNumber *num = (NSNumber *)obj;
    const char *ct = num.objCType;
    if (!ct || !ct[0]) return NO;
    switch (ct[0]) {
        case 'c': case 's': case 'i': case 'l': case 'q': {
            long long v = [num longLongValue];
            if (v < 0 || (!allowZero && v == 0)) return NO;
            *outVal = (NSUInteger)v;
            return YES;
        }
        case 'C': case 'S': case 'I': case 'L': case 'Q': {
            unsigned long long uv = [num unsignedLongLongValue];
            if (!allowZero && uv == 0) return NO;
#if !__LP64__
            if (uv > (unsigned long long)NSUIntegerMax) return NO;
#endif
            *outVal = (NSUInteger)uv;
            return YES;
        }
        case 'f': case 'd': {
            double d = [num doubleValue];
            if (!isfinite(d) || floor(d) != d || d < 0.0 || (!allowZero && d < 1.0) || d >= 9007199254740992.0) {
                return NO;
            }
            unsigned long long uv = (unsigned long long)d;
            if (!allowZero && uv == 0) return NO;
            *outVal = (NSUInteger)uv;
            return YES;
        }
        default:
            return NO;
    }
}

static NSData *decode_base64_strict(NSString *b64) {
    if (!b64) return nil;
    NSUInteger utf8Len = [b64 lengthOfBytesUsingEncoding:NSUTF8StringEncoding];
    const char *utf8 = b64.UTF8String;
    if (!utf8 || strlen(utf8) != utf8Len) return nil;
    BOOL hasWs = NO;
    for (NSUInteger i = 0; i < utf8Len; i++) {
        char c = utf8[i];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') { hasWs = YES; break; }
    }
    if (!hasWs) return [[NSData alloc] initWithBase64EncodedString:b64 options:0];
    char *clean = (char *)malloc((size_t)utf8Len + 1);
    if (!clean) return nil;
    size_t outIdx = 0;
    for (NSUInteger i = 0; i < utf8Len; i++) {
        char c = utf8[i];
        if (c != ' ' && c != '\t' && c != '\r' && c != '\n') clean[outIdx++] = c;
    }
    clean[outIdx] = '\0';
    NSString *cleanStr = [[NSString alloc] initWithBytesNoCopy:clean length:outIdx
                                                      encoding:NSUTF8StringEncoding freeWhenDone:YES];
    if (!cleanStr) { free(clean); return nil; }
    return [[NSData alloc] initWithBase64EncodedString:cleanStr options:0];
}

static BOOL validate_dispatch_geometry(id<MTLDevice> device, id<MTLComputePipelineState> pso,
                                       MTLSize grid, MTLSize tg, NSString **outErr) {
    if (grid.width > UINT32_MAX || grid.height > UINT32_MAX || grid.depth > UINT32_MAX) {
        *outErr = [NSString stringWithFormat:@"grid dimensions (%lux%lux%lu) exceed Metal uint32 limit",
                   (unsigned long)grid.width, (unsigned long)grid.height, (unsigned long)grid.depth];
        return NO;
    }
    MTLSize maxTG = device.maxThreadsPerThreadgroup;
    if (tg.width > maxTG.width || tg.height > maxTG.height || tg.depth > maxTG.depth) {
        *outErr = [NSString stringWithFormat:
                   @"threadgroup dimensions (%lux%lux%lu) exceed device maxThreadsPerThreadgroup (%lux%lux%lu)",
                   (unsigned long)tg.width, (unsigned long)tg.height, (unsigned long)tg.depth,
                   (unsigned long)maxTG.width, (unsigned long)maxTG.height, (unsigned long)maxTG.depth];
        return NO;
    }
    NSUInteger tgXY = 0, tgTotal = 0;
    if (__builtin_mul_overflow(tg.width, tg.height, &tgXY) ||
        __builtin_mul_overflow(tgXY, tg.depth, &tgTotal) ||
        tgTotal == 0 || tgTotal > pso.maxTotalThreadsPerThreadgroup) {
        *outErr = [NSString stringWithFormat:
                   @"threadgroup size (%lux%lux%lu) exceeds pipeline maxTotalThreadsPerThreadgroup (%lu)",
                   (unsigned long)tg.width, (unsigned long)tg.height, (unsigned long)tg.depth,
                   (unsigned long)pso.maxTotalThreadsPerThreadgroup];
        return NO;
    }
    return YES;
}

static BOOL ensure_parent_dir(NSString *path, NSString **outErr) {
    NSString *parent = [path stringByDeletingLastPathComponent];
    if (parent.length > 0 && ![parent isEqualToString:@"."]) {
        NSError *dirErr = nil;
        if (![[NSFileManager defaultManager] createDirectoryAtPath:parent
                                       withIntermediateDirectories:YES
                                                        attributes:nil
                                                             error:&dirErr]) {
            if (outErr) {
                *outErr = dirErr ? dirErr.localizedDescription
                                 : [NSString stringWithFormat:@"failed to create parent directory for %@", path];
            }
            return NO;
        }
    }
    return YES;
}

static NSString *current_executable_path(void) {
    uint32_t exeSize = 0;
    _NSGetExecutablePath(NULL, &exeSize);
    if (exeSize == 0) return nil;
    char *exeBuf = (char *)malloc((size_t)exeSize + 1);
    if (!exeBuf) return nil;
    NSString *res = nil;
    if (_NSGetExecutablePath(exeBuf, &exeSize) == 0) {
        exeBuf[exeSize] = '\0';
        res = [NSString stringWithUTF8String:exeBuf];
    }
    free(exeBuf);
    return res;
}

static void free_cstr_array(char **arr) {
    if (!arr) return;
    for (size_t i = 0; arr[i]; i++) free(arr[i]);
    free(arr);
}

static char **dup_argv(int count, const char *const items[]) {
    char **out = (char **)calloc((size_t)count + 1, sizeof(char *));
    if (!out) return NULL;
    for (int i = 0; i < count; i++) {
        if (!items[i] || !(out[i] = strdup(items[i]))) { free_cstr_array(out); return NULL; }
    }
    return out;
}

static char **dup_nsstrings(NSArray<NSString *> *items) {
    char **out = (char **)calloc((size_t)items.count + 1, sizeof(char *));
    if (!out) return NULL;
    for (NSUInteger i = 0; i < items.count; i++) {
        const char *u = items[i].UTF8String;
        if (!u || !(out[i] = strdup(u))) { free_cstr_array(out); return NULL; }
    }
    return out;
}

static pid_t waitpid_nointr(pid_t pid, int *status) {
    pid_t w = -1;
    do { w = waitpid(pid, status, 0); } while (w < 0 && errno == EINTR);
    return w;
}

static void terminate_pg_and_wait(pid_t pid, int *status) {
    if (pid <= 1) return;
    siginfo_t si;
    memset(&si, 0, sizeof(si));
    int wr = -1;
    do {
        wr = waitid(P_PID, (id_t)pid, &si, WEXITED | WNOWAIT | WNOHANG);
    } while (wr < 0 && errno == EINTR);
    if (wr < 0) return;
    if (wr == 0 && si.si_pid == pid) {
        // Child exited as an unreaped zombie, so its PGID cannot have been reused yet.
        (void)kill(-pid, SIGKILL);
        (void)waitpid_nointr(pid, status);
        return;
    }
    (void)kill(-pid, SIGTERM);
    uint64_t graceEnd = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) + 2000000000ULL;
    for (;;) {
        memset(&si, 0, sizeof(si));
        wr = waitid(P_PID, (id_t)pid, &si, WEXITED | WNOWAIT | WNOHANG);
        if (wr < 0) {
            if (errno == EINTR) continue;
            return;
        }
        if (wr == 0 && si.si_pid == pid) {
            (void)kill(-pid, SIGKILL);
            (void)waitpid_nointr(pid, status);
            return;
        }
        if (clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) >= graceEnd) break;
        (void)poll(NULL, 0, 20);
    }
    (void)kill(-pid, SIGKILL);
    (void)waitpid_nointr(pid, status);
}

static pid_t waitpid_with_timeout(pid_t pid, double timeoutSec, int *status, BOOL *outTimedOut) {
    *outTimedOut = NO;
    if (timeoutSec <= 0.0) return waitpid_nointr(pid, status);
    uint64_t deadline = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) + (uint64_t)(timeoutSec * 1e9);
    for (;;) {
        pid_t w = waitpid(pid, status, WNOHANG);
        if (w == pid) return w;
        if (w < 0) {
            if (errno == EINTR) continue;
            return w;
        }
        if (clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) >= deadline) {
            *outTimedOut = YES;
            terminate_pg_and_wait(pid, status);
            return pid;
        }
        (void)poll(NULL, 0, 20);
    }
}

static int cmd_info(void) {
    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    if (!device) {
        print_json(@{ @"ok": @NO, @"available": @NO, @"error": @"no default MTLDevice available" });
        return 1;
    }
    MTLSize maxTG = device.maxThreadsPerThreadgroup;
    print_json(@{
        @"ok": @YES,
        @"available": @YES,
        @"name": device.name ?: @"Unknown",
        @"registry_id": @(device.registryID),
        @"gpu_family": detect_apple_gpu_family(device),
        @"has_unified_memory": @(device.hasUnifiedMemory),
        @"max_threads_per_threadgroup": @{ @"width": @(maxTG.width), @"height": @(maxTG.height), @"depth": @(maxTG.depth) },
        @"max_threadgroup_memory_length": @(device.maxThreadgroupMemoryLength),
        @"recommended_max_working_set_size": @(device.recommendedMaxWorkingSetSize),
        @"max_buffer_length": @(device.maxBufferLength),
    });
    return 0;
}

static int cmd_run(const char *libPath, const char *kernelName,
                   MTLSize grid, MTLSize tg, NSUInteger numBuffers, NSUInteger bufBytes) {
    if (!libPath || !*libPath || !kernelName || !*kernelName) {
        return emit_error(@"--run requires non-empty metallib path and --kernel name", 2);
    }
    if (numBuffers > kMaxMetalComputeBuffers) {
        return emit_error([NSString stringWithFormat:@"--buffers (%lu) must be <= %lu",
                           (unsigned long)numBuffers, (unsigned long)kMaxMetalComputeBuffers], 2);
    }
    NSString *pathStr = [NSString stringWithUTF8String:libPath];
    if (!pathStr) return emit_error(@"invalid UTF-8 in --run metallib path", 2);
    NSURL *url = [NSURL fileURLWithPath:pathStr];
    if (!url) return emit_error(@"invalid --run metallib path", 2);
    NSString *fnName = [NSString stringWithUTF8String:kernelName];
    if (!fnName) return emit_error(@"invalid UTF-8 in --kernel name", 2);

    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    if (!device) return emit_error(@"no default MTLDevice available", 1);
    NSString *devName = device.name ?: @"Unknown";

    id<MTLComputeCommandEncoder> enc = nil;
    BOOL encEnded = NO;
    @try {
        if (numBuffers > 0 && bufBytes > device.maxBufferLength) {
            return emit_run_error(devName, fnName,
                                  [NSString stringWithFormat:@"--buf-bytes (%lu) exceeds device maxBufferLength (%lu)",
                                   (unsigned long)bufBytes, (unsigned long)device.maxBufferLength], 1);
        }
        NSError *err = nil;
        id<MTLLibrary> library = [device newLibraryWithURL:url error:&err];
        if (!library) return emit_run_error(devName, nil, err ? err.localizedDescription : @"failed to load metallib", 1);

        err = nil;
        MTLFunctionConstantValues *emptyFcv = [[MTLFunctionConstantValues alloc] init];
        id<MTLFunction> fn = [library newFunctionWithName:fnName constantValues:emptyFcv error:&err];
        if (!fn) {
            return emit_run_error(devName, fnName,
                                  err ? err.localizedDescription : [NSString stringWithFormat:@"kernel '%@' not found in metallib", fnName], 1);
        }
        if (fn.functionType != MTLFunctionTypeKernel) {
            return emit_run_error(devName, fnName, [NSString stringWithFormat:@"function '%@' is not a compute kernel", fnName], 1);
        }

        err = nil;
        id<MTLComputePipelineState> pso = [device newComputePipelineStateWithFunction:fn error:&err];
        if (!pso) return emit_run_error(devName, fnName, err ? err.localizedDescription : @"failed to build compute pipeline", 1);

        NSString *geomErr = nil;
        if (!validate_dispatch_geometry(device, pso, grid, tg, &geomErr)) {
            return emit_run_error(devName, fnName, geomErr ?: @"invalid dispatch geometry", 1);
        }

        NSMutableArray<id<MTLBuffer>> *buffers = [NSMutableArray arrayWithCapacity:numBuffers];
        for (NSUInteger i = 0; i < numBuffers; i++) {
            id<MTLBuffer> buf = [device newBufferWithLength:bufBytes options:MTLResourceStorageModeShared];
            if (!buf) return emit_run_error(devName, fnName, @"failed to allocate smoke buffer", 1);
            if (bufBytes > 0) {
                if (!buf.contents) return emit_run_error(devName, fnName, @"smoke buffer contents is NULL", 1);
                memset(buf.contents, 0, bufBytes);
            }
            [buffers addObject:buf];
        }

        id<MTLCommandQueue> queue = [device newCommandQueue];
        if (!queue) return emit_run_error(devName, fnName, @"failed to create command queue", 1);

        id<MTLCommandBuffer> cmdBuf = [queue commandBuffer];
        enc = [cmdBuf computeCommandEncoder];
        if (!cmdBuf || !enc) return emit_run_error(devName, fnName, @"failed to create command buffer or compute encoder", 1);

        for (NSUInteger i = 0; i < numBuffers; i++) [enc setBuffer:buffers[i] offset:0 atIndex:i];
        [enc setComputePipelineState:pso];
        [enc dispatchThreads:grid threadsPerThreadgroup:tg];
        [enc endEncoding];
        encEnded = YES;

        [cmdBuf commit];
        [cmdBuf waitUntilCompleted];

        BOOL completed = (cmdBuf.status == MTLCommandBufferStatusCompleted);
        NSMutableDictionary *out = [@{
            @"ok": @(completed),
            @"device": devName,
            @"gpu_family": detect_apple_gpu_family(device),
            @"kernel": fnName,
            @"grid": @[@(grid.width), @(grid.height), @(grid.depth)],
            @"threadgroup": @[@(tg.width), @(tg.height), @(tg.depth)],
            @"max_total_threads_per_threadgroup": @(pso.maxTotalThreadsPerThreadgroup),
            @"thread_execution_width": @(pso.threadExecutionWidth),
            @"status": completed ? @"completed" : @"error",
        } mutableCopy];
        if (cmdBuf.error) out[@"error"] = cmdBuf.error.localizedDescription;
        print_json(out);
        return completed ? 0 : 1;
    } @catch (NSException *ex) {
        safe_end_encoding(enc, encEnded);
        return emit_run_error(devName, fnName, format_exception(ex), 1);
    }
}

static BOOL is_trusted_regular_file(NSString *path) {
    if (!path || path.length == 0) return NO;
    const char *fsRep = path.fileSystemRepresentation;
    if (!fsRep || !*fsRep) return NO;
    struct stat st;
    if (lstat(fsRep, &st) != 0) return NO;
    if (!S_ISREG(st.st_mode) || st.st_uid != geteuid() || (st.st_mode & 0022) != 0) return NO;
    return access(fsRep, R_OK) == 0;
}

static BOOL is_trusted_dir(NSString *path) {
    if (!path || path.length == 0) return NO;
    const char *fsRep = path.fileSystemRepresentation;
    if (!fsRep || !*fsRep) return NO;
    struct stat st;
    if (lstat(fsRep, &st) != 0) return NO;
    return S_ISDIR(st.st_mode) && st.st_uid == geteuid() && (st.st_mode & 0022) == 0;
}

static BOOL unlink_stale_regular_file(NSString *path, NSString *label, NSString **outErr) {
    const char *fs = path.fileSystemRepresentation;
    if (!fs || !*fs) {
        if (outErr) *outErr = [NSString stringWithFormat:@"invalid %@ path", label];
        return NO;
    }
    struct stat st;
    if (lstat(fs, &st) != 0) {
        if (errno == ENOENT) return YES;
        if (outErr) *outErr = [NSString stringWithFormat:@"lstat failed for stale %@: %s", label, strerror(errno)];
        return NO;
    }
    if (!S_ISREG(st.st_mode)) {
        if (outErr) {
            *outErr = [NSString stringWithFormat:@"stale %@ is not a regular file (refusing symlink or special file)", label];
        }
        return NO;
    }
    if (unlink(fs) != 0 && errno != ENOENT) {
        if (outErr) *outErr = [NSString stringWithFormat:@"failed to unlink stale %@: %s", label, strerror(errno)];
        return NO;
    }
    return YES;
}

static BOOL write_file_atomic_private(NSString *path, const uint8_t *bytes, NSUInteger len, NSString **outErr) {
    const char *targetFs = path.fileSystemRepresentation;
    if (!targetFs || !*targetFs) {
        if (outErr) *outErr = @"invalid output dump_path";
        return NO;
    }
    struct stat st;
    if (lstat(targetFs, &st) == 0) {
        if (!S_ISREG(st.st_mode)) {
            if (outErr) *outErr = @"refusing to overwrite symlink or non-regular file at dump_path";
            return NO;
        }
    } else if (errno != ENOENT) {
        if (outErr) *outErr = [NSString stringWithFormat:@"lstat failed for dump_path: %s", strerror(errno)];
        return NO;
    }
    NSString *parent = [path stringByDeletingLastPathComponent];
    NSString *tmpl = (parent.length > 0 && ![parent isEqualToString:@"."])
        ? [parent stringByAppendingPathComponent:@".airlean-dump.XXXXXX"]
        : @".airlean-dump.XXXXXX";
    const char *tmplFs = tmpl.fileSystemRepresentation;
    if (!tmplFs) {
        if (outErr) *outErr = @"invalid temporary dump_path";
        return NO;
    }
    char *tmp = strdup(tmplFs);
    if (!tmp) {
        if (outErr) *outErr = @"out of memory creating temporary dump_path";
        return NO;
    }
    int fd = mkostemp(tmp, O_CLOEXEC);
    if (fd < 0) {
        int saved = errno;
        free(tmp);
        if (outErr) *outErr = [NSString stringWithFormat:@"mkostemp failed for dump_path: %s", strerror(saved)];
        return NO;
    }
    BOOL ok = (fchmod(fd, 0600) == 0);
    int failErrno = ok ? 0 : errno;
    const uint8_t *ptr = bytes;
    NSUInteger rem = len;
    while (ok && rem > 0) {
        ssize_t nw = write(fd, ptr, rem);
        if (nw < 0) {
            if (errno == EINTR) continue;
            ok = NO;
            failErrno = errno;
            break;
        }
        ptr += (NSUInteger)nw;
        rem -= (NSUInteger)nw;
    }
    if (close(fd) != 0 && ok) {
        ok = NO;
        failErrno = errno;
    }
    if (ok && lstat(targetFs, &st) == 0 && !S_ISREG(st.st_mode)) {
        ok = NO;
        failErrno = ELOOP;
    }
    if (ok && rename(tmp, targetFs) != 0) {
        ok = NO;
        failErrno = errno;
    }
    if (!ok) {
        unlink(tmp);
        if (outErr) {
            *outErr = (failErrno == ELOOP)
                ? @"refusing to overwrite symlink or non-regular file at dump_path"
                : [NSString stringWithFormat:@"failed to write output dump_path: %s", strerror(failErrno ? failErrno : EIO)];
        }
    }
    free(tmp);
    return ok;
}

static NSString *canonicalize_abs_path(NSString *path, BOOL tryRealpath) {
    if (!path || path.length == 0) return nil;
    if (tryRealpath) {
        const char *fsRep = path.fileSystemRepresentation;
        char resolved[PATH_MAX];
        if (fsRep && realpath(fsRep, resolved) != NULL) {
            NSString *abs = [[NSFileManager defaultManager]
                stringWithFileSystemRepresentation:resolved length:strlen(resolved)];
            if (abs.length > 0) return abs;
        }
    }
    NSURL *url = [NSURL fileURLWithPath:path];
    NSString *std = url ? url.standardizedURL.path : nil;
    return (std.length > 0) ? std : nil;
}

static NSString *find_newest_hashed_mtlrec(NSFileManager *fm, NSString *dirPath) {
    if (!is_trusted_dir(dirPath)) return nil;
    NSArray<NSString *> *entries = [fm contentsOfDirectoryAtPath:dirPath error:nil];
    NSString *bestPath = nil;
    NSDate *bestDate = nil;
    for (NSString *name in entries) {
        if (![name hasPrefix:@"libmtlrec-"] || ![name hasSuffix:@".dylib"]) continue;
        NSString *full = [dirPath stringByAppendingPathComponent:name];
        if (!is_trusted_regular_file(full)) continue;
        NSDate *mtime = [fm attributesOfItemAtPath:full error:nil][NSFileModificationDate];
        if (!bestPath || (mtime && (!bestDate || [mtime compare:bestDate] == NSOrderedDescending))) {
            bestPath = full;
            bestDate = mtime;
        }
    }
    return bestPath ? canonicalize_abs_path(bestPath, YES) : nil;
}

static NSString *resolve_interpose_dylib(const char *explicitPath, NSString **outErr) {
    NSFileManager *fm = [NSFileManager defaultManager];
    if (explicitPath && *explicitPath) {
        NSString *p = [NSString stringWithUTF8String:explicitPath];
        NSString *resolved = (p && is_trusted_regular_file(p)) ? canonicalize_abs_path(p, YES) : nil;
        if (resolved) return resolved;
        if (outErr) {
            *outErr = [NSString stringWithFormat:@"interpose dylib not found or untrusted: %@",
                       p ?: @"(invalid UTF-8)"];
        }
        return nil;
    }
    const char *envDylib = getenv("AIRLEAN_RECORDER_DYLIB");
    if (envDylib && *envDylib) {
        NSString *p = [NSString stringWithUTF8String:envDylib];
        NSString *resolved = (p && is_trusted_regular_file(p)) ? canonicalize_abs_path(p, YES) : nil;
        if (resolved) return resolved;
        if (outErr) {
            *outErr = [NSString stringWithFormat:@"AIRLEAN_RECORDER_DYLIB not found or untrusted: %@",
                       p ?: @"(invalid UTF-8)"];
        }
        return nil;
    }
    NSString *absExe = canonicalize_abs_path(current_executable_path(), YES);
    if (absExe.length > 0) {
        NSString *exeDir = [absExe stringByDeletingLastPathComponent];
        NSString *sibling = [exeDir stringByAppendingPathComponent:@"libmtlrec.dylib"];
        if (is_trusted_dir(exeDir) && is_trusted_regular_file(sibling)) return canonicalize_abs_path(sibling, YES);
        NSString *exeCacheDir = [[exeDir stringByDeletingLastPathComponent]
            stringByAppendingPathComponent:@"cache/record"];
        NSString *exeHashed = find_newest_hashed_mtlrec(fm, exeCacheDir);
        if (exeHashed) return exeHashed;
        NSString *exePlain = [exeCacheDir stringByAppendingPathComponent:@"libmtlrec.dylib"];
        if (is_trusted_dir(exeCacheDir) && is_trusted_regular_file(exePlain)) {
            return canonicalize_abs_path(exePlain, YES);
        }
    }
    const char *home = getenv("HOME");
    if (home && home[0] == '/') {
        NSString *homeStr = [NSString stringWithUTF8String:home];
        if (homeStr.length > 0) {
            NSString *cacheDir = [homeStr stringByAppendingPathComponent:@"Library/Caches/airlean/cache/record"];
            NSString *hashed = find_newest_hashed_mtlrec(fm, cacheDir);
            if (hashed) return hashed;
            NSString *plain = [cacheDir stringByAppendingPathComponent:@"libmtlrec.dylib"];
            if (is_trusted_dir(cacheDir) && is_trusted_regular_file(plain)) {
                return canonicalize_abs_path(plain, YES);
            }
        }
    }
    return nil;
}

static int cmd_record(const char *outDir, const char *dylibOpt, BOOL quiet, BOOL noSnapshot,
                      double timeoutSec, int cmdArgc, const char *cmdArgv[]) {
    if (!outDir || !*outDir || cmdArgc <= 0 || !cmdArgv || !cmdArgv[0] || !*cmdArgv[0]) {
        return emit_error(@"--record requires <out-dir> and -- <cmd> [args...]", 2);
    }
    NSString *outDirRaw = [NSString stringWithUTF8String:outDir];
    if (!outDirRaw) return emit_error(@"--record out-dir is not valid UTF-8", 2);
    NSString *outDirStr = canonicalize_abs_path(outDirRaw, NO);
    if (!outDirStr) return emit_error(@"invalid --record out-dir path", 2);

    NSString *dylibOptStr = nil;
    if (dylibOpt) {
        dylibOptStr = [NSString stringWithUTF8String:dylibOpt];
        if (!dylibOptStr) return emit_record_error(outDirStr, nil, @"--dylib path is not valid UTF-8", 2);
    }
    NSString *dylibErr = nil;
    NSString *dylibPath = resolve_interpose_dylib(dylibOpt, &dylibErr);
    if (!dylibPath) {
        NSString *msg = dylibErr ?: (dylibOptStr
            ? [NSString stringWithFormat:@"interpose dylib not found or untrusted: %@", dylibOptStr]
            : @"interpose dylib not found (checked AIRLEAN_RECORDER_DYLIB, <exe>/libmtlrec.dylib, <exe>/../cache/record/libmtlrec-*.dylib, $HOME/Library/Caches/airlean/cache/record/libmtlrec-*.dylib); pass --dylib <path>");
        return emit_record_error(outDirStr, nil, msg, 1);
    }
    if ([dylibPath containsString:@":"]) {
        return emit_record_error(outDirStr, dylibPath,
                                 @"interpose dylib path must not contain ':' (DYLD_INSERT_LIBRARIES delimiter)", 2);
    }

    NSString *dirErr = nil;
    if (!ensure_parent_dir(outDirStr, &dirErr)) {
        return emit_record_error(outDirStr, dylibPath, dirErr ?: @"failed to create output directory", 1);
    }

    NSString *unlinkErr = nil;
    if (!unlink_stale_regular_file(outDirStr, @"recording file", &unlinkErr)) {
        return emit_record_error(outDirStr, dylibPath, unlinkErr ?: @"failed to unlink stale recording file", 1);
    }
    NSString *metaPath = [outDirStr stringByAppendingString:@".meta.jsonl"];
    if (!unlink_stale_regular_file(metaPath, @"meta file", &unlinkErr)) {
        return emit_record_error(outDirStr, dylibPath, unlinkErr ?: @"failed to unlink stale meta file", 1);
    }
    for (NSString *suffix in @[ @".events.jsonl", @".gpu.jsonl", @".after.jsonl", @".blobs" ]) {
        NSString *sidePath = [outDirStr stringByAppendingString:suffix];
        NSString *label = [NSString stringWithFormat:@"sidecar file (%@)", suffix];
        if (!unlink_stale_regular_file(sidePath, label, &unlinkErr)) {
            return emit_record_error(outDirStr, dylibPath,
                                     unlinkErr ?: [NSString stringWithFormat:@"failed to unlink stale %@", label], 1);
        }
    }

    NSMutableArray<NSString *> *envList = [NSMutableArray array];
    NSString *existingInsert = nil;
    BOOL hasSnapshot = NO;
    char **env = *_NSGetEnviron();
    if (env) {
        for (char **ep = env; *ep; ep++) {
            NSString *entry = [NSString stringWithUTF8String:*ep];
            if (!entry) continue;
            if ([entry hasPrefix:@"DYLD_INSERT_LIBRARIES="]) {
                existingInsert = [entry substringFromIndex:[@"DYLD_INSERT_LIBRARIES=" length]];
                continue;
            }
            if ([entry hasPrefix:@"MTLREC_OUT="]) continue;
            if ([entry hasPrefix:@"MTLREC_SNAPSHOT="]) {
                if (noSnapshot) continue;
                hasSnapshot = YES;
            }
            [envList addObject:entry];
        }
    }
    struct stat dylibSt;
    BOOL haveDylibSt = (dylibPath.fileSystemRepresentation &&
                        stat(dylibPath.fileSystemRepresentation, &dylibSt) == 0);
    NSMutableArray<NSString *> *insertParts = [NSMutableArray arrayWithObject:dylibPath];
    if (existingInsert.length > 0) {
        for (NSString *part in [existingInsert componentsSeparatedByString:@":"]) {
            if (part.length == 0 || [part isEqualToString:dylibPath]) continue;
            if (haveDylibSt && part.fileSystemRepresentation) {
                struct stat partSt;
                if (stat(part.fileSystemRepresentation, &partSt) == 0 &&
                    partSt.st_dev == dylibSt.st_dev && partSt.st_ino == dylibSt.st_ino) {
                    continue;
                }
            }
            [insertParts addObject:part];
        }
    }
    NSString *insertVal = [insertParts componentsJoinedByString:@":"];
    [envList addObject:[NSString stringWithFormat:@"DYLD_INSERT_LIBRARIES=%@", insertVal]];
    [envList addObject:[NSString stringWithFormat:@"MTLREC_OUT=%@", outDirStr]];
    if (noSnapshot) {
        [envList addObject:@"MTLREC_SNAPSHOT=0"];
    } else if (!hasSnapshot) {
        [envList addObject:@"MTLREC_SNAPSHOT=1"];
    }

    char **spawnArgv = dup_argv(cmdArgc, cmdArgv);
    char **spawnEnvp = dup_nsstrings(envList);
    if (!spawnArgv || !spawnEnvp) {
        free_cstr_array(spawnArgv);
        free_cstr_array(spawnEnvp);
        return emit_record_error(outDirStr, dylibPath, @"out of memory duplicating posix_spawn argv/envp", 1);
    }

    posix_spawn_file_actions_t actions;
    int faRc = posix_spawn_file_actions_init(&actions);
    if (faRc != 0) {
        free_cstr_array(spawnArgv);
        free_cstr_array(spawnEnvp);
        return emit_record_error(outDirStr, dylibPath,
                                 [NSString stringWithFormat:@"posix_spawn_file_actions_init failed: %s", strerror(faRc)], 1);
    }
    if (quiet) {
        faRc = posix_spawn_file_actions_addopen(&actions, STDOUT_FILENO, "/dev/null", O_WRONLY, 0);
        if (faRc == 0) {
            faRc = posix_spawn_file_actions_addopen(&actions, STDERR_FILENO, "/dev/null", O_WRONLY, 0);
        }
    } else if (fcntl(STDERR_FILENO, F_GETFD) != -1) {
        faRc = posix_spawn_file_actions_adddup2(&actions, STDERR_FILENO, STDOUT_FILENO);
    } else {
        faRc = posix_spawn_file_actions_addopen(&actions, STDOUT_FILENO, "/dev/null", O_WRONLY, 0);
    }
    if (faRc != 0) {
        posix_spawn_file_actions_destroy(&actions);
        free_cstr_array(spawnArgv);
        free_cstr_array(spawnEnvp);
        return emit_record_error(outDirStr, dylibPath,
                                 [NSString stringWithFormat:@"posix_spawn_file_actions setup failed: %s", strerror(faRc)], 1);
    }

    posix_spawnattr_t attr;
    int attrRc = posix_spawnattr_init(&attr);
    if (attrRc != 0) {
        posix_spawn_file_actions_destroy(&actions);
        free_cstr_array(spawnArgv);
        free_cstr_array(spawnEnvp);
        return emit_record_error(outDirStr, dylibPath,
                                 [NSString stringWithFormat:@"posix_spawnattr_init failed: %s", strerror(attrRc)], 1);
    }
    attrRc = posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETPGROUP);
    if (attrRc == 0) attrRc = posix_spawnattr_setpgroup(&attr, 0);
    if (attrRc != 0) {
        posix_spawnattr_destroy(&attr);
        posix_spawn_file_actions_destroy(&actions);
        free_cstr_array(spawnArgv);
        free_cstr_array(spawnEnvp);
        return emit_record_error(outDirStr, dylibPath,
                                 [NSString stringWithFormat:@"posix_spawnattr setup failed: %s", strerror(attrRc)], 1);
    }

    pid_t pid = 0;
    int rc = posix_spawnp(&pid, spawnArgv[0], &actions, &attr, spawnArgv, spawnEnvp);
    posix_spawnattr_destroy(&attr);
    posix_spawn_file_actions_destroy(&actions);
    free_cstr_array(spawnArgv);
    free_cstr_array(spawnEnvp);
    if (rc != 0) {
        return emit_record_error(outDirStr, dylibPath,
                                 [NSString stringWithFormat:@"posix_spawnp failed: %s", strerror(rc)], 1);
    }

    int status = 0;
    BOOL timedOut = NO;
    if (waitpid_with_timeout(pid, timeoutSec, &status, &timedOut) < 0) {
        return emit_record_error(outDirStr, dylibPath,
                                 [NSString stringWithFormat:@"waitpid failed: %s", strerror(errno)], 1);
    }
    if (timedOut) {
        return emit_record_error(outDirStr, dylibPath, @"timeout", 1);
    }

    struct stat metaSt;
    BOOL hasMeta = metaPath.fileSystemRepresentation &&
                   lstat(metaPath.fileSystemRepresentation, &metaSt) == 0 &&
                   S_ISREG(metaSt.st_mode) && metaSt.st_size > 0;

    int exitCode = 0;
    BOOL childOk = NO;
    NSMutableDictionary *res = [@{ @"out_dir": outDirStr, @"dylib": dylibPath } mutableCopy];
    if (WIFEXITED(status)) {
        exitCode = WEXITSTATUS(status);
        childOk = (exitCode == 0);
    } else if (WIFSIGNALED(status)) {
        int sig = WTERMSIG(status);
        exitCode = -sig;
        res[@"signal"] = @(sig);
        childOk = NO;
    }
    res[@"exit_code"] = @(exitCode);

    if (!childOk) {
        res[@"ok"] = @NO;
        if (WIFSIGNALED(status)) {
            res[@"error"] = [NSString stringWithFormat:@"recorded process terminated by signal %d", WTERMSIG(status)];
        } else {
            res[@"error"] = hasMeta
                ? [NSString stringWithFormat:@"recorded process exited with code %d", exitCode]
                : [NSString stringWithFormat:@"recorded process exited with code %d and recorder dylib did not load (target may be SIP-protected or hardened)", exitCode];
        }
        print_json(res);
        return 1;
    }
    if (!hasMeta) {
        res[@"ok"] = @NO;
        res[@"error"] = @"recorder dylib did not load (target may be SIP-protected or hardened)";
        print_json(res);
        return 1;
    }
    res[@"ok"] = @YES;
    print_json(res);
    return 0;
}

static NSString *sha256_hex(const void *bytes, size_t len) {
    CC_SHA256_CTX ctx;
    CC_SHA256_Init(&ctx);
    const uint8_t *p = (const uint8_t *)bytes;
    while (len > 0) {
        CC_LONG chunk = (len > (size_t)0x10000000U) ? (CC_LONG)0x10000000U : (CC_LONG)len;
        CC_SHA256_Update(&ctx, p, chunk);
        p += chunk;
        len -= chunk;
    }
    unsigned char digest[CC_SHA256_DIGEST_LENGTH];
    CC_SHA256_Final(digest, &ctx);
    char hex[CC_SHA256_DIGEST_LENGTH * 2 + 1];
    static const char digits[] = "0123456789abcdef";
    for (int i = 0; i < CC_SHA256_DIGEST_LENGTH; i++) {
        hex[i * 2] = digits[(digest[i] >> 4) & 0xFU];
        hex[i * 2 + 1] = digits[digest[i] & 0xFU];
    }
    hex[CC_SHA256_DIGEST_LENGTH * 2] = '\0';
    return [NSString stringWithUTF8String:hex];
}

static BOOL parse_json_size3(id obj, MTLSize *outSize, MTLSize defaultVal) {
    if (!obj || [obj isKindOfClass:[NSNull class]]) { *outSize = defaultVal; return YES; }
    if (![obj isKindOfClass:[NSArray class]]) return NO;
    NSArray *arr = (NSArray *)obj;
    if (arr.count < 1 || arr.count > 3) return NO;
    NSUInteger vals[3] = { 1, 1, 1 };
    for (NSUInteger i = 0; i < arr.count; i++) {
        if (!parse_json_uint(arr[i], &vals[i], NO)) return NO;
    }
    *outSize = MTLSizeMake(vals[0], vals[1], vals[2]);
    return YES;
}

static BOOL parse_dispatch_kind(id dkObj, NSString *defaultKind, NSString **outKind, NSString **outErr) {
    NSString *dk = defaultKind;
    if (dkObj && ![dkObj isKindOfClass:[NSNull class]]) {
        if (![dkObj isKindOfClass:[NSString class]]) {
            *outErr = @"invalid 'dispatch_kind' (expected 'threads' or 'threadgroups')";
            return NO;
        }
        if ([(NSString *)dkObj length] > 0) dk = (NSString *)dkObj;
    }
    if (![dk isEqualToString:@"threads"] && ![dk isEqualToString:@"threadgroups"]) {
        *outErr = [NSString stringWithFormat:@"invalid dispatch_kind '%@' (expected 'threads' or 'threadgroups')", dk];
        return NO;
    }
    *outKind = dk;
    return YES;
}

static NSData *read_regular_file_bounded(NSString *path, uint64_t maxBytes, NSString **errOut);

static BOOL load_json_spec_file(const char *specPath, NSString *flagName, NSString *label,
                                NSDictionary **outSpec, NSData **outData, NSString **outErr, int *outCode) {
    if (!specPath || !*specPath) {
        *outErr = [NSString stringWithFormat:@"%@ requires <spec.json>", flagName];
        *outCode = 2;
        return NO;
    }
    NSString *specFile = [NSString stringWithUTF8String:specPath];
    if (!specFile) {
        *outErr = [NSString stringWithFormat:@"invalid UTF-8 in %@ spec path", label];
        *outCode = 2;
        return NO;
    }
    NSString *readErr = nil;
    NSData *specData = read_regular_file_bounded(specFile, kMaxSpecFileBytes, &readErr);
    if (!specData) {
        *outErr = readErr ?: [NSString stringWithFormat:@"failed to read %@ spec", label];
        *outCode = 1;
        return NO;
    }
    NSError *err = nil;
    id specObj = [NSJSONSerialization JSONObjectWithData:specData options:0 error:&err];
    if (![specObj isKindOfClass:[NSDictionary class]]) {
        *outErr = err ? err.localizedDescription : [NSString stringWithFormat:@"%@ spec must be a JSON object", label];
        *outCode = 1;
        return NO;
    }
    *outSpec = (NSDictionary *)specObj;
    if (outData) *outData = specData;
    return YES;
}

static BOOL parse_language_version_string(id obj, NSString *fieldName, NSUInteger *outVal, NSString **outErr) {
    if (![obj isKindOfClass:[NSString class]]) {
        *outErr = [NSString stringWithFormat:@"'compile_options.%@' must be a string", fieldName];
        return NO;
    }
    NSString *lv = [[(NSString *)obj stringByTrimmingCharactersInSet:
                     [NSCharacterSet whitespaceAndNewlineCharacterSet]] lowercaseString];
    for (NSString *pfx in @[ @"macos-metal", @"ios-metal", @"metal" ]) {
        if ([lv hasPrefix:pfx]) { lv = [lv substringFromIndex:pfx.length]; break; }
    }
    NSArray<NSString *> *parts = [lv componentsSeparatedByString:@"."];
    unsigned long long maj = 0, min = 0;
    if (parts.count != 2 || !parse_strict_u64_key(parts[0], &maj) ||
        !parse_strict_u64_key(parts[1], &min) || maj < 1 || maj > 10 || min > 20) {
        *outErr = [NSString stringWithFormat:@"invalid compile_options.%@: %@", fieldName, obj];
        return NO;
    }
    *outVal = ((NSUInteger)maj << 16) | (NSUInteger)min;
    return YES;
}

static BOOL parse_math_mode_value(id obj, NSInteger *outMode, NSString **outErr) {
    NSUInteger num = 0;
    if (parse_json_uint(obj, &num, YES)) {
        if (num <= 2) {
            *outMode = (NSInteger)num;
            return YES;
        }
        *outErr = [NSString stringWithFormat:@"invalid compile_options.mathMode: %lu", (unsigned long)num];
        return NO;
    }
    if ([obj isKindOfClass:[NSString class]]) {
        NSString *s = [[(NSString *)obj stringByTrimmingCharactersInSet:
                        [NSCharacterSet whitespaceAndNewlineCharacterSet]] lowercaseString];
        if ([s isEqualToString:@"safe"]) { *outMode = 0; return YES; }
        if ([s isEqualToString:@"relaxed"]) { *outMode = 1; return YES; }
        if ([s isEqualToString:@"fast"]) { *outMode = 2; return YES; }
        *outErr = [NSString stringWithFormat:@"invalid compile_options.mathMode: %@", obj];
        return NO;
    }
    *outErr = @"'compile_options.mathMode' must be an integer (0/1/2) or string (safe/relaxed/fast)";
    return NO;
}

static BOOL parse_math_fp_funcs_value(id obj, NSInteger *outVal, NSString **outErr) {
    NSUInteger num = 0;
    if (parse_json_uint(obj, &num, YES)) {
        if (num <= 1) {
            *outVal = (NSInteger)num;
            return YES;
        }
        *outErr = [NSString stringWithFormat:@"invalid compile_options.mathFloatingPointFunctions: %lu", (unsigned long)num];
        return NO;
    }
    if ([obj isKindOfClass:[NSString class]]) {
        NSString *s = [[(NSString *)obj stringByTrimmingCharactersInSet:
                        [NSCharacterSet whitespaceAndNewlineCharacterSet]] lowercaseString];
        if ([s isEqualToString:@"fast"]) { *outVal = 0; return YES; }
        if ([s isEqualToString:@"precise"]) { *outVal = 1; return YES; }
        *outErr = [NSString stringWithFormat:@"invalid compile_options.mathFloatingPointFunctions: %@", obj];
        return NO;
    }
    *outErr = @"'compile_options.mathFloatingPointFunctions' must be an integer (0/1) or string (fast/precise)";
    return NO;
}

static BOOL parse_optimization_level_value(id obj, NSInteger *outVal, NSString **outErr) {
    NSUInteger num = 0;
    if (parse_json_uint(obj, &num, YES)) {
        if (num <= 1) {
            *outVal = (NSInteger)num;
            return YES;
        }
        *outErr = [NSString stringWithFormat:@"invalid compile_options.optimizationLevel: %lu", (unsigned long)num];
        return NO;
    }
    if ([obj isKindOfClass:[NSString class]]) {
        NSString *s = [[(NSString *)obj stringByTrimmingCharactersInSet:
                        [NSCharacterSet whitespaceAndNewlineCharacterSet]] lowercaseString];
        if ([s isEqualToString:@"default"]) { *outVal = 0; return YES; }
        if ([s isEqualToString:@"size"]) { *outVal = 1; return YES; }
        *outErr = [NSString stringWithFormat:@"invalid compile_options.optimizationLevel: %@", obj];
        return NO;
    }
    *outErr = @"'compile_options.optimizationLevel' must be an integer (0/1) or string (default/size)";
    return NO;
}

static BOOL build_compile_options(id optObj, MTLCompileOptions *__strong *outOpts, NSString **outErr) {
    MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
    if (!optObj || [optObj isKindOfClass:[NSNull class]]) {
        *outOpts = opts;
        return YES;
    }
    if (![optObj isKindOfClass:[NSDictionary class]]) {
        *outErr = @"'compile_options' must be a JSON object";
        return NO;
    }
    NSDictionary *optDict = (NSDictionary *)optObj;
    // Benign interpose.m metadata keys (libraryType, enableLogging, maxTotalThreadsPerThreadgroup,
    // allowReferencingUndefinedSymbols, libraries, error) are intentionally accepted without error.

    BOOL hasFm = NO, fmVal = NO;
    id fmSnake = optDict[@"fast_math"];
    id fmCamel = optDict[@"fastMathEnabled"];
    if (fmSnake && ![fmSnake isKindOfClass:[NSNull class]]) {
        if (!is_json_bool(fmSnake)) { *outErr = @"'compile_options.fast_math' must be a boolean"; return NO; }
        hasFm = YES;
        fmVal = [(NSNumber *)fmSnake boolValue];
    }
    if (fmCamel && ![fmCamel isKindOfClass:[NSNull class]]) {
        if (!is_json_bool(fmCamel)) { *outErr = @"'compile_options.fastMathEnabled' must be a boolean"; return NO; }
        BOOL cv = [(NSNumber *)fmCamel boolValue];
        if (hasFm && cv != fmVal) { *outErr = @"conflicting compile_options.fast_math and fastMathEnabled"; return NO; }
        hasFm = YES;
        fmVal = cv;
    }

    BOOL hasMathMode = NO;
    NSInteger mathModeVal = 0;
    id mmCamel = optDict[@"mathMode"];
    id mmSnake = optDict[@"math_mode"];
    if (mmCamel && ![mmCamel isKindOfClass:[NSNull class]]) {
        if (!parse_math_mode_value(mmCamel, &mathModeVal, outErr)) return NO;
        hasMathMode = YES;
    }
    if (mmSnake && ![mmSnake isKindOfClass:[NSNull class]]) {
        NSInteger sv = 0;
        if (!parse_math_mode_value(mmSnake, &sv, outErr)) return NO;
        if (hasMathMode && sv != mathModeVal) {
            *outErr = @"conflicting compile_options.mathMode and math_mode";
            return NO;
        }
        hasMathMode = YES;
        mathModeVal = sv;
    }
    if (hasFm && hasMathMode) {
        if ((mathModeVal == 0 && fmVal) || (mathModeVal == 2 && !fmVal)) {
            *outErr = @"conflicting compile_options.fast_math and mathMode";
            return NO;
        }
    }

    id mathFastObj = optDict[@"mathFast"];
    id mathSafeObj = optDict[@"mathSafe"];
    BOOL mathFastSet = NO, mathSafeSet = NO;
    if (mathFastObj && ![mathFastObj isKindOfClass:[NSNull class]]) {
        if (!is_json_bool(mathFastObj)) { *outErr = @"'compile_options.mathFast' must be a boolean"; return NO; }
        mathFastSet = [(NSNumber *)mathFastObj boolValue];
    }
    if (mathSafeObj && ![mathSafeObj isKindOfClass:[NSNull class]]) {
        if (!is_json_bool(mathSafeObj)) { *outErr = @"'compile_options.mathSafe' must be a boolean"; return NO; }
        mathSafeSet = [(NSNumber *)mathSafeObj boolValue];
    }
    if (mathFastSet && mathSafeSet) {
        *outErr = @"conflicting compile_options.mathFast and mathSafe";
        return NO;
    }
    if (!hasMathMode && !hasFm) {
        if (mathFastSet) { hasFm = YES; fmVal = YES; }
        else if (mathSafeSet) { hasFm = YES; fmVal = NO; }
    } else if (hasMathMode) {
        if ((mathFastSet && mathModeVal == 0) || (mathSafeSet && mathModeVal == 2)) {
            *outErr = @"conflicting compile_options.mathMode and mathFast/mathSafe";
            return NO;
        }
    } else if (hasFm) {
        if ((mathFastSet && !fmVal) || (mathSafeSet && fmVal)) {
            *outErr = @"conflicting compile_options.fast_math and mathFast/mathSafe";
            return NO;
        }
    }

    BOOL hasFpFuncs = NO;
    NSInteger fpFuncsVal = 0;
    id fpCamel = optDict[@"mathFloatingPointFunctions"];
    id fpSnake = optDict[@"math_floating_point_functions"];
    if (fpCamel && ![fpCamel isKindOfClass:[NSNull class]]) {
        if (!parse_math_fp_funcs_value(fpCamel, &fpFuncsVal, outErr)) return NO;
        hasFpFuncs = YES;
    }
    if (fpSnake && ![fpSnake isKindOfClass:[NSNull class]]) {
        NSInteger sv = 0;
        if (!parse_math_fp_funcs_value(fpSnake, &sv, outErr)) return NO;
        if (hasFpFuncs && sv != fpFuncsVal) {
            *outErr = @"conflicting compile_options.mathFloatingPointFunctions and math_floating_point_functions";
            return NO;
        }
        hasFpFuncs = YES;
        fpFuncsVal = sv;
    }

    if (hasMathMode || hasFm) {
        if (@available(macOS 15.0, *)) {
            if (hasMathMode) {
                opts.mathMode = (mathModeVal == 2) ? MTLMathModeFast
                              : (mathModeVal == 1) ? MTLMathModeRelaxed
                                                   : MTLMathModeSafe;
            } else {
                opts.mathMode = fmVal ? MTLMathModeFast : MTLMathModeSafe;
            }
            if (!hasFpFuncs && hasFm) {
                opts.mathFloatingPointFunctions = fmVal ? MTLMathFloatingPointFunctionsFast
                                                        : MTLMathFloatingPointFunctionsPrecise;
            }
        } else {
            BOOL legacyFm = hasMathMode ? (mathModeVal != 0) : fmVal;
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
            opts.fastMathEnabled = legacyFm;
#pragma clang diagnostic pop
        }
    }
    if (hasFpFuncs) {
        if (@available(macOS 15.0, *)) {
            opts.mathFloatingPointFunctions = (fpFuncsVal == 0) ? MTLMathFloatingPointFunctionsFast
                                                                : MTLMathFloatingPointFunctionsPrecise;
        }
    }

    BOOL hasOptLevel = NO;
    NSInteger optLevelVal = 0;
    id optCamel = optDict[@"optimizationLevel"];
    id optSnake = optDict[@"optimization_level"];
    if (optCamel && ![optCamel isKindOfClass:[NSNull class]]) {
        if (!parse_optimization_level_value(optCamel, &optLevelVal, outErr)) return NO;
        hasOptLevel = YES;
    }
    if (optSnake && ![optSnake isKindOfClass:[NSNull class]]) {
        NSInteger sv = 0;
        if (!parse_optimization_level_value(optSnake, &sv, outErr)) return NO;
        if (hasOptLevel && sv != optLevelVal) {
            *outErr = @"conflicting compile_options.optimizationLevel and optimization_level";
            return NO;
        }
        hasOptLevel = YES;
        optLevelVal = sv;
    }
    if (hasOptLevel) {
        opts.optimizationLevel = (optLevelVal == 1) ? MTLLibraryOptimizationLevelSize
                                                    : MTLLibraryOptimizationLevelDefault;
    }

    BOOL hasPi = NO, piVal = NO;
    id piSnake = optDict[@"preserve_invariance"];
    id piCamel = optDict[@"preserveInvariance"];
    if (piSnake && ![piSnake isKindOfClass:[NSNull class]]) {
        if (!is_json_bool(piSnake)) {
            *outErr = @"'compile_options.preserve_invariance' must be a boolean";
            return NO;
        }
        hasPi = YES;
        piVal = [(NSNumber *)piSnake boolValue];
    }
    if (piCamel && ![piCamel isKindOfClass:[NSNull class]]) {
        if (!is_json_bool(piCamel)) {
            *outErr = @"'compile_options.preserveInvariance' must be a boolean";
            return NO;
        }
        BOOL cv = [(NSNumber *)piCamel boolValue];
        if (hasPi && cv != piVal) {
            *outErr = @"conflicting compile_options.preserve_invariance and preserveInvariance";
            return NO;
        }
        hasPi = YES;
        piVal = cv;
    }
    if (hasPi) {
        opts.preserveInvariance = piVal;
    }

    BOOL hasLv = NO;
    NSUInteger lvVal = 0;
    NSArray<NSString *> *lvKeys = @[ @"language_version", @"languageVersionStr", @"languageVersion" ];
    for (NSString *lk in lvKeys) {
        id lvObj = optDict[lk];
        if (!lvObj || [lvObj isKindOfClass:[NSNull class]]) continue;
        NSUInteger curLv = 0;
        if ([lk isEqualToString:@"languageVersion"] && is_json_number_not_bool(lvObj)) {
            if (!parse_json_uint(lvObj, &curLv, NO)) {
                *outErr = [NSString stringWithFormat:@"invalid numeric compile_options.languageVersion: %@", lvObj];
                return NO;
            }
            NSUInteger maj = curLv >> 16;
            NSUInteger min = curLv & 0xffffU;
            if (maj < 1 || maj > 10 || min > 20) {
                *outErr = [NSString stringWithFormat:@"invalid numeric compile_options.languageVersion: %@", lvObj];
                return NO;
            }
        } else {
            if ([lvObj isKindOfClass:[NSString class]] &&
                [[(NSString *)lvObj stringByTrimmingCharactersInSet:
                  [NSCharacterSet whitespaceAndNewlineCharacterSet]] length] == 0) {
                continue;
            }
            if (!parse_language_version_string(lvObj, lk, &curLv, outErr)) return NO;
        }
        if (hasLv && curLv != lvVal) {
            *outErr = @"conflicting compile_options language version fields";
            return NO;
        }
        hasLv = YES;
        lvVal = curLv;
    }
    if (hasLv) {
        opts.languageVersion = (MTLLanguageVersion)lvVal;
    }
    id pmSnake = optDict[@"preprocessor_macros"];
    id pmCamel = optDict[@"preprocessorMacros"];
    BOOL hasPmSnake = (pmSnake && ![pmSnake isKindOfClass:[NSNull class]]);
    BOOL hasPmCamel = (pmCamel && ![pmCamel isKindOfClass:[NSNull class]]);
    if (hasPmSnake && ![pmSnake isKindOfClass:[NSDictionary class]]) {
        *outErr = @"'compile_options.preprocessor_macros' must be a JSON object";
        return NO;
    }
    if (hasPmCamel && ![pmCamel isKindOfClass:[NSDictionary class]]) {
        *outErr = @"'compile_options.preprocessorMacros' must be a JSON object";
        return NO;
    }
    if (hasPmSnake && hasPmCamel) {
        NSDictionary *d1 = (NSDictionary *)pmSnake;
        NSDictionary *d2 = (NSDictionary *)pmCamel;
        BOOL same = (d1.count == d2.count);
        for (id k in d1) {
            if (!same) break;
            id v1 = d1[k];
            id v2 = d2[k];
            if (!v2 || is_json_bool(v1) != is_json_bool(v2) || ![v1 isEqual:v2]) {
                same = NO;
            }
        }
        if (!same) {
            *outErr = @"conflicting compile_options.preprocessor_macros and preprocessorMacros";
            return NO;
        }
    }
    id pmObj = hasPmSnake ? pmSnake : (hasPmCamel ? pmCamel : nil);
    if (pmObj) {
        NSMutableDictionary<NSString *, NSObject *> *macros = [NSMutableDictionary dictionary];
        for (id rawKey in (NSDictionary *)pmObj) {
            if (![rawKey isKindOfClass:[NSString class]] || [(NSString *)rawKey length] == 0) {
                *outErr = @"compile_options.preprocessor_macros keys must be non-empty strings";
                return NO;
            }
            NSString *k = (NSString *)rawKey;
            const char *ks = k.UTF8String;
            BOOL validKey = (ks != NULL && ((ks[0] >= 'A' && ks[0] <= 'Z') ||
                                            (ks[0] >= 'a' && ks[0] <= 'z') || ks[0] == '_'));
            if (validKey) {
                for (const char *p = ks + 1; *p; p++) {
                    if (!((*p >= 'A' && *p <= 'Z') || (*p >= 'a' && *p <= 'z') ||
                          (*p >= '0' && *p <= '9') || *p == '_')) {
                        validKey = NO;
                        break;
                    }
                }
            }
            if (!validKey || strlen(ks) != [k lengthOfBytesUsingEncoding:NSUTF8StringEncoding]) {
                *outErr = [NSString stringWithFormat:@"invalid compile_options.preprocessor_macros key: %@", k];
                return NO;
            }
            id v = ((NSDictionary *)pmObj)[rawKey];
            if ([v isKindOfClass:[NSString class]]) {
                NSString *vs = (NSString *)v;
                const char *vsUtf8 = vs.UTF8String;
                NSUInteger vsLen = [vs lengthOfBytesUsingEncoding:NSUTF8StringEncoding];
                BOOL hasCtrl = (!vsUtf8 || strlen(vsUtf8) != vsLen);
                if (!hasCtrl) {
                    for (NSUInteger i = 0; i < vsLen; i++) {
                        unsigned char c = (unsigned char)vsUtf8[i];
                        if (c < 0x20 || c == 0x7f) { hasCtrl = YES; break; }
                    }
                }
                if (hasCtrl) {
                    *outErr = [NSString stringWithFormat:@"compile_options.preprocessor_macros[%@] must not contain ASCII control characters", k];
                    return NO;
                }
                macros[k] = vs;
            } else if (is_json_bool(v)) {
                macros[k] = [(NSNumber *)v boolValue] ? @(1) : @(0);
            } else if (is_json_number_not_bool(v)) {
                macros[k] = (NSNumber *)v;
            } else {
                *outErr = [NSString stringWithFormat:@"compile_options.preprocessor_macros[%@] must be a string, number, or boolean", k];
                return NO;
            }
        }
        opts.preprocessorMacros = macros;
    }
    *outOpts = opts;
    return YES;
}

static id<MTLLibrary> load_library_from_spec(id<MTLDevice> device, NSDictionary *spec, NSString **outErr) {
    id libObj = spec[@"metallib"];
    if ([libObj isKindOfClass:[NSString class]] && [(NSString *)libObj length] > 0) {
        NSURL *url = [NSURL fileURLWithPath:(NSString *)libObj];
        if (!url) { *outErr = @"invalid metallib path"; return nil; }
        NSError *err = nil;
        id<MTLLibrary> lib = [device newLibraryWithURL:url error:&err];
        if (!lib) *outErr = err ? err.localizedDescription : @"failed to load metallib";
        return lib;
    }
    id srcObj = spec[@"source"];
    if ([srcObj isKindOfClass:[NSString class]] && [(NSString *)srcObj length] > 0) {
        MTLCompileOptions *opts = nil;
        if (!build_compile_options(spec[@"compile_options"], &opts, outErr)) return nil;
        NSError *err = nil;
        id<MTLLibrary> lib = [device newLibraryWithSource:(NSString *)srcObj options:opts error:&err];
        if (!lib) *outErr = err ? err.localizedDescription : @"failed to compile MSL source";
        return lib;
    }
    *outErr = @"spec must contain non-empty 'metallib' or 'source'";
    return nil;
}

typedef struct { const char *name; MTLDataType dt; size_t size; } FCTypeInfo;
static const FCTypeInfo kFCTypes[] = {
    { "float", MTLDataTypeFloat, 4 },   { "float2", MTLDataTypeFloat2, 8 },   { "float3", MTLDataTypeFloat3, 16 },   { "float4", MTLDataTypeFloat4, 16 },
    { "half", MTLDataTypeHalf, 2 },     { "half2", MTLDataTypeHalf2, 4 },     { "half3", MTLDataTypeHalf3, 8 },      { "half4", MTLDataTypeHalf4, 8 },
    { "int", MTLDataTypeInt, 4 },       { "int2", MTLDataTypeInt2, 8 },       { "int3", MTLDataTypeInt3, 16 },       { "int4", MTLDataTypeInt4, 16 },
    { "uint", MTLDataTypeUInt, 4 },     { "uint2", MTLDataTypeUInt2, 8 },     { "uint3", MTLDataTypeUInt3, 16 },     { "uint4", MTLDataTypeUInt4, 16 },
    { "short", MTLDataTypeShort, 2 },   { "short2", MTLDataTypeShort2, 4 },   { "short3", MTLDataTypeShort3, 8 },    { "short4", MTLDataTypeShort4, 8 },
    { "ushort", MTLDataTypeUShort, 2 }, { "ushort2", MTLDataTypeUShort2, 4 }, { "ushort3", MTLDataTypeUShort3, 8 },  { "ushort4", MTLDataTypeUShort4, 8 },
    { "char", MTLDataTypeChar, 1 },     { "char2", MTLDataTypeChar2, 2 },     { "char3", MTLDataTypeChar3, 4 },      { "char4", MTLDataTypeChar4, 4 },
    { "uchar", MTLDataTypeUChar, 1 },   { "uchar2", MTLDataTypeUChar2, 2 },   { "uchar3", MTLDataTypeUChar3, 4 },    { "uchar4", MTLDataTypeUChar4, 4 },
    { "bool", MTLDataTypeBool, 1 },     { "bool2", MTLDataTypeBool2, 2 },     { "bool3", MTLDataTypeBool3, 4 },      { "bool4", MTLDataTypeBool4, 4 },
    { "long", MTLDataTypeLong, 8 },     { "long2", MTLDataTypeLong2, 16 },    { "long3", MTLDataTypeLong3, 32 },     { "long4", MTLDataTypeLong4, 32 },
    { "ulong", MTLDataTypeULong, 8 },   { "ulong2", MTLDataTypeULong2, 16 },  { "ulong3", MTLDataTypeULong3, 32 },   { "ulong4", MTLDataTypeULong4, 32 },
    { "bfloat", (MTLDataType)121, 2 },  { "bfloat2", (MTLDataType)122, 4 },   { "bfloat3", (MTLDataType)123, 8 },    { "bfloat4", (MTLDataType)124, 8 },
};

static const FCTypeInfo *lookup_fc_type(NSString *name) {
    const char *u = name.UTF8String;
    if (!u) return NULL;
    for (size_t i = 0; i < sizeof(kFCTypes) / sizeof(kFCTypes[0]); i++) {
        if (strcmp(kFCTypes[i].name, u) == 0) return &kFCTypes[i];
    }
    return NULL;
}

static BOOL parse_exact_signed(id valObj, long long minV, long long maxV, long long *outVal) {
    if (!is_json_number_not_bool(valObj)) return NO;
    NSNumber *num = (NSNumber *)valObj;
    const char *ct = num.objCType;
    if (!ct || !ct[0]) return NO;
    switch (ct[0]) {
        case 'c': case 's': case 'i': case 'l': case 'q': {
            long long v = [num longLongValue];
            if (v < minV || v > maxV) return NO;
            *outVal = v;
            return YES;
        }
        case 'C': case 'S': case 'I': case 'L': case 'Q': {
            unsigned long long uv = [num unsignedLongLongValue];
            if (maxV < 0 || uv > (unsigned long long)maxV) return NO;
            *outVal = (long long)uv;
            return YES;
        }
        case 'f': case 'd': {
            double d = [num doubleValue];
            if (!isfinite(d) || floor(d) != d || d <= -9007199254740992.0 || d >= 9007199254740992.0) return NO;
            long long v = (long long)d;
            if (v < minV || v > maxV) return NO;
            *outVal = v;
            return YES;
        }
        default:
            return NO;
    }
}

static BOOL parse_exact_unsigned(id valObj, unsigned long long maxV, unsigned long long *outVal) {
    if (!is_json_number_not_bool(valObj)) return NO;
    NSNumber *num = (NSNumber *)valObj;
    const char *ct = num.objCType;
    if (!ct || !ct[0]) return NO;
    switch (ct[0]) {
        case 'c': case 's': case 'i': case 'l': case 'q': {
            long long v = [num longLongValue];
            if (v < 0 || (unsigned long long)v > maxV) return NO;
            *outVal = (unsigned long long)v;
            return YES;
        }
        case 'C': case 'S': case 'I': case 'L': case 'Q': {
            unsigned long long uv = [num unsignedLongLongValue];
            if (uv > maxV) return NO;
            *outVal = uv;
            return YES;
        }
        case 'f': case 'd': {
            double d = [num doubleValue];
            if (!isfinite(d) || floor(d) != d || d < 0.0 || d >= 9007199254740992.0) return NO;
            unsigned long long uv = (unsigned long long)d;
            if (uv > maxV) return NO;
            *outVal = uv;
            return YES;
        }
        default:
            return NO;
    }
}

static BOOL parse_special_float(id valObj, float *outVal) {
    if (is_json_number_not_bool(valObj)) {
        *outVal = [(NSNumber *)valObj floatValue];
        return YES;
    }
    if ([valObj isKindOfClass:[NSString class]]) {
        NSString *s = [[(NSString *)valObj stringByTrimmingCharactersInSet:
                        [NSCharacterSet whitespaceAndNewlineCharacterSet]] lowercaseString];
        if ([s isEqualToString:@"nan"] || [s isEqualToString:@"+nan"]) { *outVal = NAN; return YES; }
        if ([s isEqualToString:@"-nan"]) { *outVal = -NAN; return YES; }
        if ([s isEqualToString:@"inf"] || [s isEqualToString:@"+inf"] ||
            [s isEqualToString:@"infinity"] || [s isEqualToString:@"+infinity"]) { *outVal = INFINITY; return YES; }
        if ([s isEqualToString:@"-inf"] || [s isEqualToString:@"-infinity"]) { *outVal = -INFINITY; return YES; }
    }
    return NO;
}

static uint16_t float_to_bfloat16(float f) {
    uint32_t u = 0;
    memcpy(&u, &f, sizeof(u));
    if (isnan(f)) return (uint16_t)((u >> 16) | 0x0040U);
    uint32_t rounding = 0x7FFFU + ((u >> 16) & 1U);
    return (uint16_t)((u + rounding) >> 16);
}

static id<MTLFunction> make_function_from_spec(id<MTLLibrary> library, NSString *fnName,
                                               id fcObj, NSString **outErr) {
    if (fcObj && ![fcObj isKindOfClass:[NSNull class]] && ![fcObj isKindOfClass:[NSDictionary class]]) {
        *outErr = @"function_constants must be a JSON object";
        return nil;
    }
    MTLFunctionConstantValues *fcv = [[MTLFunctionConstantValues alloc] init];
    if ([fcObj isKindOfClass:[NSDictionary class]]) {
        NSDictionary *fcDict = (NSDictionary *)fcObj;
        for (id rawKey in fcDict) {
            if (![rawKey isKindOfClass:[NSString class]]) {
                *outErr = @"function_constants key must be a string index";
                return nil;
            }
            NSString *keyStr = (NSString *)rawKey;
            unsigned long long idx = 0;
            if (!parse_strict_u64_key(keyStr, &idx) || idx > kMaxMetalFunctionConstantIndex) {
                *outErr = [NSString stringWithFormat:@"invalid function_constants index: %@", keyStr];
                return nil;
            }
            id valObj = fcDict[keyStr];
            if (![valObj isKindOfClass:[NSDictionary class]]) {
                *outErr = [NSString stringWithFormat:@"function_constants[%@] must be an object", keyStr];
                return nil;
            }
            NSDictionary *entry = (NSDictionary *)valObj;
            if (![entry[@"type"] isKindOfClass:[NSString class]]) {
                *outErr = [NSString stringWithFormat:@"function_constants[%@] requires string 'type'", keyStr];
                return nil;
            }
            NSString *t = (NSString *)entry[@"type"];
            id rawObj = entry[@"raw"];
            if (rawObj && ![rawObj isKindOfClass:[NSNull class]]) {
                const FCTypeInfo *ti = lookup_fc_type(t);
                if (!ti) {
                    *outErr = [NSString stringWithFormat:@"unsupported function constant type for raw value: %@", t];
                    return nil;
                }
                if (![rawObj isKindOfClass:[NSString class]] || [(NSString *)rawObj length] == 0) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@].raw must be a non-empty base64 string", keyStr];
                    return nil;
                }
                NSData *rawData = decode_base64_strict((NSString *)rawObj);
                if (!rawData || rawData.length != ti->size) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@].raw invalid base64 or wrong byte length for %@ (expected %zu)",
                               keyStr, t, ti->size];
                    return nil;
                }
                [fcv setConstantValue:rawData.bytes type:ti->dt atIndex:(NSUInteger)idx];
                continue;
            }
            id vObj = entry[@"value"];
            if (!vObj || [vObj isKindOfClass:[NSNull class]]) {
                *outErr = [NSString stringWithFormat:@"function_constants[%@] requires 'value' or 'raw'", keyStr];
                return nil;
            }
            long long sv = 0;
            unsigned long long uv = 0;
            float fv = 0.0f;
            if ([t isEqualToString:@"bool"]) {
                if (!is_json_bool(vObj)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] bool value must be a JSON boolean", keyStr];
                    return nil;
                }
                bool v = [(NSNumber *)vObj boolValue] ? true : false;
                [fcv setConstantValue:&v type:MTLDataTypeBool atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"char"]) {
                if (!parse_exact_signed(vObj, INT8_MIN, INT8_MAX, &sv)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for char", keyStr];
                    return nil;
                }
                int8_t v = (int8_t)sv;
                [fcv setConstantValue:&v type:MTLDataTypeChar atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"uchar"]) {
                if (!parse_exact_unsigned(vObj, UINT8_MAX, &uv)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for uchar", keyStr];
                    return nil;
                }
                uint8_t v = (uint8_t)uv;
                [fcv setConstantValue:&v type:MTLDataTypeUChar atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"short"]) {
                if (!parse_exact_signed(vObj, INT16_MIN, INT16_MAX, &sv)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for short", keyStr];
                    return nil;
                }
                int16_t v = (int16_t)sv;
                [fcv setConstantValue:&v type:MTLDataTypeShort atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"ushort"]) {
                if (!parse_exact_unsigned(vObj, UINT16_MAX, &uv)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for ushort", keyStr];
                    return nil;
                }
                uint16_t v = (uint16_t)uv;
                [fcv setConstantValue:&v type:MTLDataTypeUShort atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"int"]) {
                if (!parse_exact_signed(vObj, INT32_MIN, INT32_MAX, &sv)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for int", keyStr];
                    return nil;
                }
                int32_t v = (int32_t)sv;
                [fcv setConstantValue:&v type:MTLDataTypeInt atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"uint"]) {
                if (!parse_exact_unsigned(vObj, UINT32_MAX, &uv)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for uint", keyStr];
                    return nil;
                }
                uint32_t v = (uint32_t)uv;
                [fcv setConstantValue:&v type:MTLDataTypeUInt atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"long"]) {
                if (!parse_exact_signed(vObj, INT64_MIN, INT64_MAX, &sv)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for long", keyStr];
                    return nil;
                }
                int64_t v = (int64_t)sv;
                [fcv setConstantValue:&v type:MTLDataTypeLong atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"ulong"]) {
                if (!parse_exact_unsigned(vObj, UINT64_MAX, &uv)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for ulong", keyStr];
                    return nil;
                }
                uint64_t v = (uint64_t)uv;
                [fcv setConstantValue:&v type:MTLDataTypeULong atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"float"]) {
                if (!parse_special_float(vObj, &fv)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] invalid float value", keyStr];
                    return nil;
                }
                [fcv setConstantValue:&fv type:MTLDataTypeFloat atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"half"]) {
                if (!parse_special_float(vObj, &fv)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] invalid half value", keyStr];
                    return nil;
                }
                __fp16 hv = (__fp16)fv;
                [fcv setConstantValue:&hv type:MTLDataTypeHalf atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"bfloat"]) {
                if (!parse_special_float(vObj, &fv)) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] invalid bfloat value", keyStr];
                    return nil;
                }
                uint16_t bv = float_to_bfloat16(fv);
                [fcv setConstantValue:&bv type:(MTLDataType)121 atIndex:(NSUInteger)idx];
            } else {
                *outErr = [NSString stringWithFormat:@"unsupported function constant type: %@", t];
                return nil;
            }
        }
    }
    NSError *err = nil;
    id<MTLFunction> fn = [library newFunctionWithName:fnName constantValues:fcv error:&err];
    if (!fn) {
        *outErr = err ? err.localizedDescription
                      : [NSString stringWithFormat:@"kernel '%@' not found in library", fnName];
    }
    return fn;
}

static BOOL build_compute_pipeline(id<MTLDevice> device, id<MTLLibrary> library, NSString *fnName,
                                   id fcObj, MTLSize grid, MTLSize tg,
                                   id<MTLComputePipelineState> __strong *outPso,
                                   id<MTLCommandQueue> __strong *outQueue,
                                   NSString **outErr) {
    id<MTLFunction> fn = make_function_from_spec(library, fnName, fcObj, outErr);
    if (!fn) return NO;
    if (fn.functionType != MTLFunctionTypeKernel) {
        *outErr = [NSString stringWithFormat:@"function '%@' is not a compute kernel", fnName];
        return NO;
    }
    NSError *err = nil;
    id<MTLComputePipelineState> pso = [device newComputePipelineStateWithFunction:fn error:&err];
    if (!pso) {
        *outErr = err ? err.localizedDescription : @"failed to build compute pipeline";
        return NO;
    }
    if (!validate_dispatch_geometry(device, pso, grid, tg, outErr)) return NO;
    id<MTLCommandQueue> queue = [device newCommandQueue];
    if (!queue) { *outErr = @"failed to create command queue"; return NO; }
    *outPso = pso;
    *outQueue = queue;
    return YES;
}

static NSData *read_regular_file_bounded(NSString *path, uint64_t maxBytes, NSString **errOut) {
    const char *fsRep = path.fileSystemRepresentation;
    if (!fsRep || !*fsRep) {
        if (errOut) *errOut = [NSString stringWithFormat:@"invalid file path: %@", path];
        return nil;
    }
    int fd = -1;
    @try {
        do { fd = open(fsRep, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK); } while (fd < 0 && errno == EINTR);
        if (fd < 0) {
            if (errOut) *errOut = [NSString stringWithFormat:@"failed to open %@: %s", path, strerror(errno)];
            return nil;
        }
        struct stat st;
        if (fstat(fd, &st) != 0) {
            if (errOut) *errOut = [NSString stringWithFormat:@"fstat failed for %@: %s", path, strerror(errno)];
            return nil;
        }
        if (!S_ISREG(st.st_mode)) {
            if (errOut) *errOut = [NSString stringWithFormat:@"not a regular file: %@", path];
            return nil;
        }
        int fl = fcntl(fd, F_GETFL);
        if (fl < 0 || fcntl(fd, F_SETFL, fl & ~O_NONBLOCK) < 0) {
            if (errOut) *errOut = [NSString stringWithFormat:@"fcntl failed for %@: %s", path, strerror(errno)];
            return nil;
        }
        if (st.st_size < 0 || (uint64_t)st.st_size > maxBytes) {
            if (errOut) *errOut = [NSString stringWithFormat:@"file %@ size (%lld) exceeds limit (%llu)",
                                   path, (long long)st.st_size, (unsigned long long)maxBytes];
            return nil;
        }
        static const uint64_t kMaxInitialReadCap = 16ULL * 1024ULL * 1024ULL;
        uint64_t cap = (uint64_t)st.st_size;
        if (cap > kMaxInitialReadCap) cap = kMaxInitialReadCap;
        NSMutableData *out = [NSMutableData dataWithCapacity:(NSUInteger)cap];
        if (!out) {
            if (errOut) *errOut = [NSString stringWithFormat:@"out of memory allocating buffer for %@", path];
            return nil;
        }
        uint8_t buf[65536];
        uint64_t total = 0;
        for (;;) {
            ssize_t n = read(fd, buf, sizeof(buf));
            if (n < 0) {
                if (errno == EINTR) continue;
                if (errOut) *errOut = [NSString stringWithFormat:@"read failed for %@: %s", path, strerror(errno)];
                return nil;
            }
            if (n == 0) break;
            if ((uint64_t)n > maxBytes - total) {
                if (errOut) *errOut = [NSString stringWithFormat:@"file %@ grew beyond limit (%llu)",
                                       path, (unsigned long long)maxBytes];
                return nil;
            }
            [out appendBytes:buf length:(NSUInteger)n];
            total += (uint64_t)n;
        }
        return out;
    } @finally {
        if (fd >= 0) close(fd);
    }
}

static BOOL parse_bound_buffers(id<MTLDevice> device, id bufsObj, NSUInteger defaultLen,
                                NSUInteger minTail,
                                NSMutableArray<NSDictionary *> *outBuffers, NSString **outErr) {
    if (!bufsObj || [bufsObj isKindOfClass:[NSNull class]]) return YES;
    if (![bufsObj isKindOfClass:[NSArray class]]) {
        *outErr = @"'buffers' must be a JSON array";
        return NO;
    }
    BOOL seen[kMaxMetalComputeBuffers] = { NO };
    NSArray *bufArr = (NSArray *)bufsObj;
    for (NSUInteger i = 0; i < bufArr.count; i++) {
        id item = bufArr[i];
        if (![item isKindOfClass:[NSDictionary class]]) {
            *outErr = @"buffer entry must be a JSON object";
            return NO;
        }
        NSDictionary *bd = (NSDictionary *)item;
        NSUInteger idx = 0, offset = 0, reqLen = 0;
        if (!parse_json_uint(bd[@"index"], &idx, YES) || idx >= kMaxMetalComputeBuffers) {
            *outErr = [NSString stringWithFormat:@"buffer entry requires integer 'index' in 0..%lu",
                       (unsigned long)(kMaxMetalComputeBuffers - 1)];
            return NO;
        }
        if (seen[idx]) {
            *outErr = [NSString stringWithFormat:@"duplicate buffer index %lu", (unsigned long)idx];
            return NO;
        }
        seen[idx] = YES;
        id offObj = bd[@"offset"];
        if (offObj && ![offObj isKindOfClass:[NSNull class]] && !parse_json_uint(offObj, &offset, YES)) {
            *outErr = [NSString stringWithFormat:@"invalid 'offset' in buffer %lu", (unsigned long)idx];
            return NO;
        }
        id lenObj = bd[@"length"];
        if (lenObj && ![lenObj isKindOfClass:[NSNull class]] && !parse_json_uint(lenObj, &reqLen, YES)) {
            *outErr = [NSString stringWithFormat:@"invalid 'length' in buffer %lu", (unsigned long)idx];
            return NO;
        }
        NSUInteger reqAllocLen = 0;
        id allocLenObj = bd[@"alloc_length"];
        if (allocLenObj && ![allocLenObj isKindOfClass:[NSNull class]] && !parse_json_uint(allocLenObj, &reqAllocLen, YES)) {
            *outErr = [NSString stringWithFormat:@"invalid 'alloc_length' in buffer %lu", (unsigned long)idx];
            return NO;
        }

        NSData *initData = nil;
        if ([bd[@"file"] isKindOfClass:[NSString class]] && [(NSString *)bd[@"file"] length] > 0) {
            NSString *fileStr = (NSString *)bd[@"file"];
            initData = read_regular_file_bounded(fileStr, (uint64_t)device.maxBufferLength, outErr);
            if (!initData) return NO;
        } else if ([bd[@"data_b64"] isKindOfClass:[NSString class]] && [(NSString *)bd[@"data_b64"] length] > 0) {
            initData = decode_base64_strict((NSString *)bd[@"data_b64"]);
            if (!initData) {
                *outErr = [NSString stringWithFormat:@"invalid base64 in buffer %lu", (unsigned long)idx];
                return NO;
            }
        }

        NSData *beforeData = nil;
        if ([bd[@"before_file"] isKindOfClass:[NSString class]] && [(NSString *)bd[@"before_file"] length] > 0) {
            NSString *bFileStr = (NSString *)bd[@"before_file"];
            beforeData = read_regular_file_bounded(bFileStr, (uint64_t)device.maxBufferLength, outErr);
            if (!beforeData) return NO;
        } else if ([bd[@"before_b64"] isKindOfClass:[NSString class]] && [(NSString *)bd[@"before_b64"] length] > 0) {
            beforeData = decode_base64_strict((NSString *)bd[@"before_b64"]);
            if (!beforeData) {
                *outErr = [NSString stringWithFormat:@"invalid before_b64 in buffer %lu", (unsigned long)idx];
                return NO;
            }
        }

        NSUInteger outLen = (reqLen > 0) ? reqLen : (initData ? initData.length : defaultLen);
        NSUInteger needLen = 0;
        if (__builtin_add_overflow(offset, outLen, &needLen)) {
            *outErr = [NSString stringWithFormat:@"buffer %lu offset + length overflows", (unsigned long)idx];
            return NO;
        }
        if (initData) {
            NSUInteger initEnd = 0;
            if (__builtin_add_overflow(offset, initData.length, &initEnd)) {
                *outErr = [NSString stringWithFormat:@"buffer %lu offset + init data length overflows", (unsigned long)idx];
                return NO;
            }
            if (initEnd > needLen) needLen = initEnd;
        }
        if (reqAllocLen > needLen) needLen = reqAllocLen;
        NSUInteger allocLen = (needLen == 0) ? minTail : needLen;
        if (allocLen <= offset && __builtin_add_overflow(offset, minTail, &allocLen)) {
            *outErr = [NSString stringWithFormat:@"buffer %lu offset overflows", (unsigned long)idx];
            return NO;
        }
        if (allocLen > device.maxBufferLength) {
            *outErr = [NSString stringWithFormat:@"buffer %lu size (%lu) exceeds device maxBufferLength (%lu)",
                       (unsigned long)idx, (unsigned long)allocLen, (unsigned long)device.maxBufferLength];
            return NO;
        }
        id<MTLBuffer> buf = [device newBufferWithLength:allocLen options:MTLResourceStorageModeShared];
        if (!buf) {
            *outErr = [NSString stringWithFormat:@"failed to allocate buffer %lu (%lu bytes)",
                       (unsigned long)idx, (unsigned long)allocLen];
            return NO;
        }
        if (allocLen > 0 && !buf.contents) {
            *outErr = [NSString stringWithFormat:@"buffer %lu contents is NULL", (unsigned long)idx];
            return NO;
        }
        if (allocLen > 0) {
            memset(buf.contents, 0, allocLen);
            if (beforeData && beforeData.length > 0 && offset > 0) {
                NSUInteger nBefore = beforeData.length < offset ? beforeData.length : offset;
                memcpy((uint8_t *)buf.contents, beforeData.bytes, nBefore);
            }
            if (initData && initData.length > 0) {
                memcpy((uint8_t *)buf.contents + offset, initData.bytes, initData.length);
            }
        }
        NSString *dumpPath = [bd[@"dump_path"] isKindOfClass:[NSString class]] ? (NSString *)bd[@"dump_path"] : @"";
        NSMutableDictionary *rec = [@{
            @"index": @(idx),
            @"offset": @(offset),
            @"out_len": @(outLen),
            @"alloc_len": @(allocLen),
            @"buffer": buf,
            @"dump_path": dumpPath,
        } mutableCopy];
        [outBuffers addObject:rec];
    }
    return YES;
}

static BOOL parse_bound_bytes(id bytesObj, NSMutableArray<NSDictionary *> *outBytes, NSString **outErr) {
    if (!bytesObj || [bytesObj isKindOfClass:[NSNull class]]) return YES;
    if (![bytesObj isKindOfClass:[NSArray class]]) {
        *outErr = @"'bytes_args' must be a JSON array";
        return NO;
    }
    BOOL seen[kMaxMetalComputeBuffers] = { NO };
    for (id item in (NSArray *)bytesObj) {
        if (![item isKindOfClass:[NSDictionary class]]) {
            *outErr = @"bytes_args entry must be a JSON object";
            return NO;
        }
        NSDictionary *bd = (NSDictionary *)item;
        NSUInteger idx = 0;
        if (!parse_json_uint(bd[@"index"], &idx, YES) || idx >= kMaxMetalComputeBuffers) {
            *outErr = [NSString stringWithFormat:@"bytes_args entry requires integer 'index' in 0..%lu",
                       (unsigned long)(kMaxMetalComputeBuffers - 1)];
            return NO;
        }
        if (seen[idx]) {
            *outErr = [NSString stringWithFormat:@"duplicate bytes_args index %lu", (unsigned long)idx];
            return NO;
        }
        seen[idx] = YES;
        if (![bd[@"data_b64"] isKindOfClass:[NSString class]]) {
            *outErr = @"bytes_args entry requires string 'data_b64'";
            return NO;
        }
        NSData *data = decode_base64_strict((NSString *)bd[@"data_b64"]);
        if (!data) {
            *outErr = [NSString stringWithFormat:@"invalid base64 in bytes_args %lu", (unsigned long)idx];
            return NO;
        }
        if (data.length > kMaxMetalSetBytesLength) {
            *outErr = [NSString stringWithFormat:@"bytes_args %lu length (%lu) exceeds Metal %lu-byte setBytes limit",
                       (unsigned long)idx, (unsigned long)data.length, (unsigned long)kMaxMetalSetBytesLength];
            return NO;
        }
        [outBytes addObject:[@{ @"index": @(idx), @"data": data } mutableCopy]];
    }
    return YES;
}

static BOOL apply_pointer_fixups(id fixupsObj, NSArray<NSDictionary *> *boundBuffers,
                                 NSMutableArray<NSMutableDictionary *> *boundBytes, NSString **outErr) {
    if (!fixupsObj || [fixupsObj isKindOfClass:[NSNull class]]) return YES;
    if (![fixupsObj isKindOfClass:[NSArray class]]) {
        *outErr = @"'pointer_fixups' must be a JSON array";
        return NO;
    }
    for (id item in (NSArray *)fixupsObj) {
        if (![item isKindOfClass:[NSDictionary class]]) {
            *outErr = @"pointer_fixups entry must be a JSON object";
            return NO;
        }
        NSDictionary *fd = (NSDictionary *)item;
        id hkObj = fd[@"holder_kind"];
        NSString *holderKind = @"buffer";
        if (hkObj && ![hkObj isKindOfClass:[NSNull class]]) {
            if (![hkObj isKindOfClass:[NSString class]]) {
                *outErr = @"pointer_fixups 'holder_kind' must be a string";
                return NO;
            }
            holderKind = (NSString *)hkObj;
        }
        NSUInteger idx = 0, off = 0, targetIdx = 0, targetOff = 0;
        if (!parse_json_uint(fd[@"index"], &idx, YES) ||
            !parse_json_uint(fd[@"offset"], &off, YES) ||
            !parse_json_uint(fd[@"target_index"], &targetIdx, YES) ||
            !parse_json_uint(fd[@"target_offset"], &targetOff, YES)) {
            *outErr = @"pointer_fixups entry requires integer index, offset, target_index, target_offset";
            return NO;
        }
        id<MTLBuffer> targetBuf = nil;
        for (NSDictionary *be in boundBuffers) {
            if ([be[@"index"] unsignedIntegerValue] == targetIdx) { targetBuf = be[@"buffer"]; break; }
        }
        if (!targetBuf || targetOff > targetBuf.length) {
            *outErr = [NSString stringWithFormat:@"pointer_fixups target buffer %lu offset %lu out of range",
                       (unsigned long)targetIdx, (unsigned long)targetOff];
            return NO;
        }
        uint64_t addr = (uint64_t)targetBuf.gpuAddress + (uint64_t)targetOff;
        if ([holderKind isEqualToString:@"bytes"]) {
            BOOL found = NO;
            for (NSMutableDictionary *by in boundBytes) {
                if ([by[@"index"] unsignedIntegerValue] == idx) {
                    NSData *orig = by[@"data"];
                    if (off > orig.length || 8 > orig.length - off) {
                        *outErr = [NSString stringWithFormat:@"pointer_fixups bytes_args %lu offset %lu out of range",
                                   (unsigned long)idx, (unsigned long)off];
                        return NO;
                    }
                    NSMutableData *mut = [orig mutableCopy];
                    memcpy((uint8_t *)mut.mutableBytes + off, &addr, sizeof(addr));
                    by[@"data"] = mut;
                    found = YES;
                    break;
                }
            }
            if (!found) {
                *outErr = [NSString stringWithFormat:@"pointer_fixups bytes_args %lu not bound", (unsigned long)idx];
                return NO;
            }
        } else if ([holderKind isEqualToString:@"buffer"]) {
            BOOL found = NO;
            for (NSDictionary *be in boundBuffers) {
                if ([be[@"index"] unsignedIntegerValue] == idx) {
                    id<MTLBuffer> hbuf = be[@"buffer"];
                    NSUInteger boff = [be[@"offset"] unsignedIntegerValue];
                    NSUInteger writeOff = 0;
                    if (__builtin_add_overflow(boff, off, &writeOff) ||
                        writeOff > hbuf.length || 8 > hbuf.length - writeOff) {
                        *outErr = [NSString stringWithFormat:@"pointer_fixups buffer %lu offset %lu out of range",
                                   (unsigned long)idx, (unsigned long)off];
                        return NO;
                    }
                    if (!hbuf.contents) {
                        *outErr = [NSString stringWithFormat:@"pointer_fixups buffer %lu contents is NULL",
                                   (unsigned long)idx];
                        return NO;
                    }
                    memcpy((uint8_t *)hbuf.contents + writeOff, &addr, sizeof(addr));
                    found = YES;
                    break;
                }
            }
            if (!found) {
                *outErr = [NSString stringWithFormat:@"pointer_fixups buffer %lu not bound", (unsigned long)idx];
                return NO;
            }
        } else {
            *outErr = [NSString stringWithFormat:@"invalid pointer_fixups holder_kind '%@'", holderKind];
            return NO;
        }
    }
    return YES;
}

static BOOL parse_threadgroup_memory(id<MTLDevice> device, id<MTLComputePipelineState> pso,
                                     id tgMemObj, NSMutableArray<NSDictionary *> *outList, NSString **outErr) {
    if (!tgMemObj || [tgMemObj isKindOfClass:[NSNull class]]) return YES;
    if (![tgMemObj isKindOfClass:[NSDictionary class]]) {
        *outErr = @"'threadgroup_memory' must be a JSON object";
        return NO;
    }
    NSDictionary *tgDict = (NSDictionary *)tgMemObj;
    NSUInteger totalTgMem = pso.staticThreadgroupMemoryLength;
    for (id rawKey in tgDict) {
        if (![rawKey isKindOfClass:[NSString class]]) {
            *outErr = @"threadgroup_memory entries must map string index to integer bytes";
            return NO;
        }
        NSString *k = (NSString *)rawKey;
        unsigned long long idx = 0;
        if (!parse_strict_u64_key(k, &idx) || idx >= (unsigned long long)kMaxMetalComputeBuffers) {
            *outErr = [NSString stringWithFormat:@"invalid threadgroup_memory index: %@", k];
            return NO;
        }
        NSUInteger bytesLen = 0;
        if (!parse_json_uint(tgDict[rawKey], &bytesLen, YES)) {
            *outErr = [NSString stringWithFormat:@"invalid threadgroup_memory length for index %@", k];
            return NO;
        }
        if ((bytesLen % 16) != 0) {
            *outErr = [NSString stringWithFormat:@"threadgroup_memory[%@] length (%lu) must be a multiple of 16 bytes",
                       k, (unsigned long)bytesLen];
            return NO;
        }
        if (bytesLen > device.maxThreadgroupMemoryLength ||
            __builtin_add_overflow(totalTgMem, bytesLen, &totalTgMem) ||
            totalTgMem > device.maxThreadgroupMemoryLength) {
            *outErr = [NSString stringWithFormat:@"threadgroup_memory total exceeds device maxThreadgroupMemoryLength (%lu)",
                       (unsigned long)device.maxThreadgroupMemoryLength];
            return NO;
        }
        [outList addObject:@{ @"index": @((NSUInteger)idx), @"length": @(bytesLen) }];
    }
    return YES;
}

static BOOL encode_compute_dispatch(id<MTLCommandBuffer> cmdBuf, id<MTLComputePipelineState> pso,
                                    NSArray<NSDictionary *> *boundBuffers,
                                    NSArray<NSDictionary *> *boundBytes,
                                    NSArray<NSDictionary *> *tgMemList,
                                    NSString *dispatchKind, MTLSize grid, MTLSize tg,
                                    id<MTLComputeCommandEncoder> __strong *activeEncOut,
                                    BOOL *encEndedOut) {
    id<MTLComputeCommandEncoder> enc = [cmdBuf computeCommandEncoder];
    if (!cmdBuf || !enc) return NO;
    *activeEncOut = enc;
    *encEndedOut = NO;
    [enc setComputePipelineState:pso];
    for (NSDictionary *be in boundBuffers) {
        [enc setBuffer:be[@"buffer"] offset:[be[@"offset"] unsignedIntegerValue]
               atIndex:[be[@"index"] unsignedIntegerValue]];
    }
    for (NSDictionary *by in boundBytes) {
        NSData *data = by[@"data"];
        if (data.length > 0) {
            [enc setBytes:data.bytes length:data.length atIndex:[by[@"index"] unsignedIntegerValue]];
        }
    }
    for (NSDictionary *tm in tgMemList) {
        [enc setThreadgroupMemoryLength:[tm[@"length"] unsignedIntegerValue]
                                atIndex:[tm[@"index"] unsignedIntegerValue]];
    }
    if ([dispatchKind isEqualToString:@"threadgroups"]) {
        [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
    } else {
        [enc dispatchThreads:grid threadsPerThreadgroup:tg];
    }
    [enc endEncoding];
    *encEndedOut = YES;
    *activeEncOut = nil;
    return YES;
}

static NSString *utf8_or_latin1(NSData *data) {
    if (!data || data.length == 0) return @"";
    NSString *s = [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding];
    if (!s) s = [[NSString alloc] initWithData:data encoding:NSISOLatin1StringEncoding];
    return s ?: @"";
}

static int reexec_with_shader_validation(const char *argv0, NSData *specData) {
    NSString *exePathStr = canonicalize_abs_path(current_executable_path(), YES);
    if (!exePathStr && argv0 && *argv0) {
        char resolved[PATH_MAX];
        if (realpath(argv0, resolved) != NULL) {
            exePathStr = [[NSFileManager defaultManager]
                stringWithFileSystemRepresentation:resolved length:strlen(resolved)];
        }
    }
    const char *exeUtf8 = exePathStr.fileSystemRepresentation;
    if (!exeUtf8 || exeUtf8[0] != '/') {
        return emit_replay_error(@"", @"", @"",
                                 @"failed to locate airlean-metal-host executable for shader validation re-exec", nil, 1);
    }

    NSString *tmpTmpl = [NSTemporaryDirectory() stringByAppendingPathComponent:@"airlean-replay-spec.XXXXXX"];
    char *tmpSpecPath = tmpTmpl.fileSystemRepresentation ? strdup(tmpTmpl.fileSystemRepresentation) : NULL;
    if (!tmpSpecPath) {
        return emit_replay_error(@"", @"", @"", @"out of memory creating temporary replay spec path", nil, 1);
    }
    int specFd = mkostemp(tmpSpecPath, O_CLOEXEC);
    if (specFd < 0) {
        int saved = errno;
        free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"",
                                 [NSString stringWithFormat:@"mkostemp failed for replay spec: %s", strerror(saved)], nil, 1);
    }
    BOOL specWriteOk = (fchmod(specFd, 0600) == 0);
    const uint8_t *sp = (const uint8_t *)specData.bytes;
    NSUInteger srem = specData.length;
    while (specWriteOk && srem > 0) {
        ssize_t nw = write(specFd, sp, srem);
        if (nw < 0) {
            if (errno == EINTR) continue;
            specWriteOk = NO;
            break;
        }
        sp += (NSUInteger)nw;
        srem -= (NSUInteger)nw;
    }
    if (close(specFd) != 0) specWriteOk = NO;
    if (!specWriteOk) {
        unlink(tmpSpecPath);
        free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"", @"failed to write validated replay spec temp file", nil, 1);
    }

    int outPipe[2] = { -1, -1 }, errPipe[2] = { -1, -1 };
    if (pipe(outPipe) != 0) {
        int savedErr = errno;
        unlink(tmpSpecPath); free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"", [NSString stringWithFormat:@"pipe(stdout) failed: %s", strerror(savedErr)], nil, 1);
    }
    if (pipe(errPipe) != 0) {
        int savedErr = errno;
        close(outPipe[0]); close(outPipe[1]);
        unlink(tmpSpecPath); free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"", [NSString stringWithFormat:@"pipe(stderr) failed: %s", strerror(savedErr)], nil, 1);
    }

    NSString *reexecPrefix = [NSString stringWithFormat:@"%s=", kShaderValReexecEnv];
    NSMutableArray<NSString *> *envList = [NSMutableArray array];
    char **env = *_NSGetEnviron();
    if (env) {
        for (char **ep = env; *ep; ep++) {
            NSString *entry = [NSString stringWithUTF8String:*ep];
            if (!entry ||
                [entry hasPrefix:@"MTL_SHADER_VALIDATION="] ||
                [entry hasPrefix:@"MTL_DEBUG_LAYER="] ||
                [entry hasPrefix:@"MTL_DEBUG_LAYER_ERROR_MODE="] ||
                [entry hasPrefix:@"MTL_SHADER_VALIDATION_REPORT_TO_STDERR="] ||
                [entry hasPrefix:reexecPrefix]) continue;
            [envList addObject:entry];
        }
    }
    [envList addObjectsFromArray:@[
        @"MTL_SHADER_VALIDATION=1",
        @"MTL_DEBUG_LAYER=1",
        @"MTL_DEBUG_LAYER_ERROR_MODE=nslog",
        @"MTL_SHADER_VALIDATION_REPORT_TO_STDERR=1",
        [NSString stringWithFormat:@"%s=1", kShaderValReexecEnv],
    ]];

    const char *rawArgv[3] = { exeUtf8, "--replay", tmpSpecPath };
    char **spawnArgv = dup_argv(3, rawArgv);
    char **spawnEnvp = dup_nsstrings(envList);
    if (!spawnArgv || !spawnEnvp) {
        free_cstr_array(spawnArgv); free_cstr_array(spawnEnvp);
        close(outPipe[0]); close(outPipe[1]); close(errPipe[0]); close(errPipe[1]);
        unlink(tmpSpecPath); free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"", @"out of memory preparing shader validation re-exec", nil, 1);
    }

    posix_spawn_file_actions_t actions;
    int faRc = posix_spawn_file_actions_init(&actions);
    if (faRc != 0) {
        free_cstr_array(spawnArgv); free_cstr_array(spawnEnvp);
        close(outPipe[0]); close(outPipe[1]); close(errPipe[0]); close(errPipe[1]);
        unlink(tmpSpecPath); free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"",
                                 [NSString stringWithFormat:@"posix_spawn_file_actions_init failed: %s", strerror(faRc)], nil, 1);
    }
    if (outPipe[1] != STDOUT_FILENO) faRc = posix_spawn_file_actions_adddup2(&actions, outPipe[1], STDOUT_FILENO);
    if (faRc == 0 && errPipe[1] != STDERR_FILENO) faRc = posix_spawn_file_actions_adddup2(&actions, errPipe[1], STDERR_FILENO);
    int closeFds[4] = { outPipe[0], outPipe[1], errPipe[0], errPipe[1] };
    for (int i = 0; faRc == 0 && i < 4; i++) {
        if (closeFds[i] != STDOUT_FILENO && closeFds[i] != STDERR_FILENO) {
            faRc = posix_spawn_file_actions_addclose(&actions, closeFds[i]);
        }
    }
    if (faRc != 0) {
        posix_spawn_file_actions_destroy(&actions);
        free_cstr_array(spawnArgv); free_cstr_array(spawnEnvp);
        close(outPipe[0]); close(outPipe[1]); close(errPipe[0]); close(errPipe[1]);
        unlink(tmpSpecPath); free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"",
                                 [NSString stringWithFormat:@"posix_spawn_file_actions setup failed: %s", strerror(faRc)], nil, 1);
    }

    posix_spawnattr_t attr;
    int attrRc = posix_spawnattr_init(&attr);
    if (attrRc != 0) {
        posix_spawn_file_actions_destroy(&actions);
        free_cstr_array(spawnArgv); free_cstr_array(spawnEnvp);
        close(outPipe[0]); close(outPipe[1]); close(errPipe[0]); close(errPipe[1]);
        unlink(tmpSpecPath); free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"",
                                 [NSString stringWithFormat:@"posix_spawnattr_init failed: %s", strerror(attrRc)], nil, 1);
    }
    attrRc = posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETPGROUP);
    if (attrRc == 0) attrRc = posix_spawnattr_setpgroup(&attr, 0);
    if (attrRc != 0) {
        posix_spawnattr_destroy(&attr);
        posix_spawn_file_actions_destroy(&actions);
        free_cstr_array(spawnArgv); free_cstr_array(spawnEnvp);
        close(outPipe[0]); close(outPipe[1]); close(errPipe[0]); close(errPipe[1]);
        unlink(tmpSpecPath); free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"",
                                 [NSString stringWithFormat:@"posix_spawnattr setup failed: %s", strerror(attrRc)], nil, 1);
    }

    pid_t pid = 0;
    int rc = posix_spawn(&pid, spawnArgv[0], &actions, &attr, spawnArgv, spawnEnvp);
    posix_spawnattr_destroy(&attr);
    posix_spawn_file_actions_destroy(&actions);
    free_cstr_array(spawnArgv);
    free_cstr_array(spawnEnvp);
    close(outPipe[1]);
    close(errPipe[1]);
    if (rc != 0) {
        close(outPipe[0]); close(errPipe[0]);
        unlink(tmpSpecPath); free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"",
                                 [NSString stringWithFormat:@"posix_spawn failed for shader validation: %s", strerror(rc)], nil, 1);
    }

    double timeoutSec = kDefaultReplayTimeoutSec;
    const char *timeoutEnv = getenv("AIRLEAN_REPLAY_TIMEOUT_SEC");
    if (timeoutEnv && *timeoutEnv) {
        double parsed = 0.0;
        if (parse_pos_double_arg(timeoutEnv, &parsed, 3600.0)) timeoutSec = parsed;
    }
    uint64_t deadline = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) + (uint64_t)(timeoutSec * 1e9);

    NSMutableData *outData = [NSMutableData data];
    NSMutableData *errData = [NSMutableData data];
    BOOL outTruncated = NO;
    BOOL errTruncated = NO;
    BOOL timedOut = NO;
    BOOL pollFailed = NO;
    int pollErrno = 0;
    struct pollfd fds[2] = { { outPipe[0], POLLIN, 0 }, { errPipe[0], POLLIN, 0 } };
    int openCount = 2;
    char buf[4096];
    while (openCount > 0 && !outTruncated && !errTruncated) {
        uint64_t now = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW);
        if (now >= deadline) {
            timedOut = YES;
            break;
        }
        uint64_t remNs = deadline - now;
        int waitMs = (remNs / 1000000ULL > (uint64_t)INT_MAX) ? INT_MAX : (int)(remNs / 1000000ULL);
        if (waitMs < 1) waitMs = 1;
        int pr = poll(fds, 2, waitMs);
        if (pr < 0) {
            if (errno == EINTR) continue;
            pollFailed = YES;
            pollErrno = errno;
            break;
        }
        if (pr == 0) {
            timedOut = YES;
            break;
        }
        for (int i = 0; i < 2; i++) {
            if (fds[i].fd < 0) continue;
            if (fds[i].revents & POLLNVAL) {
                fds[i].fd = -1;
                openCount--;
                continue;
            }
            if (!(fds[i].revents & (POLLIN | POLLHUP | POLLERR))) continue;
            ssize_t n = read(fds[i].fd, buf, sizeof(buf));
            if (n > 0) {
                NSMutableData *dest = (i == 0) ? outData : errData;
                if (dest.length < kMaxReexecOutputBytes) {
                    NSUInteger avail = kMaxReexecOutputBytes - dest.length;
                    NSUInteger toAppend = ((NSUInteger)n < avail) ? (NSUInteger)n : avail;
                    [dest appendBytes:buf length:toAppend];
                    if (toAppend < (NSUInteger)n) {
                        if (i == 0) outTruncated = YES;
                        else errTruncated = YES;
                        break;
                    }
                } else {
                    if (i == 0) outTruncated = YES;
                    else errTruncated = YES;
                    break;
                }
            } else if (n == 0 || (n < 0 && errno != EINTR)) {
                close(fds[i].fd);
                fds[i].fd = -1;
                openCount--;
            }
        }
    }
    if (fds[0].fd >= 0) close(fds[0].fd);
    if (fds[1].fd >= 0) close(fds[1].fd);

    int status = 0;
    pid_t w = -1;
    if (timedOut) {
        terminate_pg_and_wait(pid, &status);
        unlink(tmpSpecPath); free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"",
                                 [NSString stringWithFormat:@"shader validation worker timed out after %.0fs", timeoutSec],
                                 utf8_or_latin1(errData), 1);
    }
    if (pollFailed) {
        terminate_pg_and_wait(pid, &status);
        unlink(tmpSpecPath); free(tmpSpecPath);
        return emit_replay_error(@"", @"", @"",
                                 [NSString stringWithFormat:@"poll failed waiting for shader validation worker: %s",
                                  strerror(pollErrno)],
                                 utf8_or_latin1(errData), 1);
    }
    if (outTruncated || errTruncated) {
        terminate_pg_and_wait(pid, &status);
    } else {
        uint64_t now = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW);
        double remSec = (now >= deadline) ? 0.0 : ((double)(deadline - now) / 1e9);
        if (remSec <= 0.0) {
            timedOut = YES;
            terminate_pg_and_wait(pid, &status);
        } else {
            w = waitpid_with_timeout(pid, remSec, &status, &timedOut);
        }
        if (timedOut) {
            unlink(tmpSpecPath); free(tmpSpecPath);
            return emit_replay_error(@"", @"", @"",
                                     [NSString stringWithFormat:@"shader validation worker timed out after %.0fs", timeoutSec],
                                     utf8_or_latin1(errData), 1);
        }
    }
    unlink(tmpSpecPath);
    free(tmpSpecPath);

    NSString *errStr = utf8_or_latin1(errData);
    if (outTruncated) {
        return emit_replay_error(@"", @"", @"",
                                 @"shader validation worker stdout exceeded 16 MiB limit", errStr, 1);
    }
    if (errTruncated) {
        print_json(@{
            @"ok": @NO,
            @"device": @"",
            @"gpu_family": @"",
            @"kernel": @"",
            @"status": @"error",
            @"error": @"shader validation worker stderr exceeded 16 MiB limit",
            @"shader_validation_stderr": errStr,
            @"stderr_truncated": @YES,
            @"elapsed_ns": @(0),
            @"max_total_threads_per_threadgroup": @(0),
            @"thread_execution_width": @(0),
            @"outputs": @[],
        });
        return 1;
    }
    id parsed = (outData.length > 0) ? [NSJSONSerialization JSONObjectWithData:outData options:0 error:nil] : nil;
    if ([parsed isKindOfClass:[NSDictionary class]]) {
        NSMutableDictionary *merged = [(NSDictionary *)parsed mutableCopy];
        NSString *existing = [merged[@"shader_validation_stderr"] isKindOfClass:[NSString class]]
            ? (NSString *)merged[@"shader_validation_stderr"] : @"";
        if (existing.length > 0 && errStr.length > 0) {
            merged[@"shader_validation_stderr"] = [NSString stringWithFormat:@"%@\n%@", existing, errStr];
        } else {
            merged[@"shader_validation_stderr"] = (errStr.length > 0) ? errStr : existing;
        }
        print_json(merged);
        return [merged[@"ok"] boolValue] ? 0 : 1;
    }

    NSString *failMsg = @"shader validation worker produced no JSON output";
    if (w >= 0 && WIFSIGNALED(status)) {
        failMsg = [NSString stringWithFormat:@"shader validation worker terminated by signal %d", WTERMSIG(status)];
    } else if (w >= 0 && WIFEXITED(status)) {
        failMsg = [NSString stringWithFormat:@"shader validation worker exited with code %d", WEXITSTATUS(status)];
    }
    return emit_replay_error(@"", @"", @"", failMsg, errStr, 1);
}

static int cmd_replay(const char *argv0, const char *specPath) {
    NSDictionary *spec = nil;
    NSData *specData = nil;
    NSString *specErr = nil;
    int specCode = 1;
    if (!load_json_spec_file(specPath, @"--replay", @"replay", &spec, &specData, &specErr, &specCode)) {
        return emit_replay_error(@"", @"", @"", specErr, nil, specCode);
    }

    id svObj = spec[@"shader_validation"];
    if (svObj && ![svObj isKindOfClass:[NSNull class]]) {
        if (!is_json_bool(svObj)) {
            return emit_replay_error(@"", @"", @"", @"'shader_validation' must be a boolean", nil, 1);
        }
        if ([(NSNumber *)svObj boolValue]) {
            const char *reexecEnv = getenv(kShaderValReexecEnv);
            if (!reexecEnv || strcmp(reexecEnv, "1") != 0) {
                return reexec_with_shader_validation(argv0, specData);
            }
        }
    }

    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    if (!device) return emit_replay_error(@"", @"", @"", @"no default MTLDevice available", nil, 1);
    NSString *devName = device.name ?: @"Unknown";
    NSString *gpuFamily = detect_apple_gpu_family(device);

    id kernelObj = spec[@"kernel"];
    if (![kernelObj isKindOfClass:[NSString class]] || [(NSString *)kernelObj length] == 0) {
        return emit_replay_error(devName, gpuFamily, @"", @"replay spec requires non-empty string 'kernel'", nil, 1);
    }
    NSString *fnName = (NSString *)kernelObj;

    NSString *dispatchKind = nil, *dkErr = nil;
    if (!parse_dispatch_kind(spec[@"dispatch_kind"], @"threads", &dispatchKind, &dkErr)) {
        return emit_replay_error(devName, gpuFamily, fnName, dkErr, nil, 1);
    }

    MTLSize grid, tg;
    if (!parse_json_size3(spec[@"grid"], &grid, MTLSizeMake(1, 1, 1))) {
        return emit_replay_error(devName, gpuFamily, fnName, @"invalid 'grid' (expected array of 1..3 positive integers)", nil, 1);
    }
    if (!parse_json_size3(spec[@"threadgroup"], &tg, MTLSizeMake(1, 1, 1))) {
        return emit_replay_error(devName, gpuFamily, fnName, @"invalid 'threadgroup' (expected array of 1..3 positive integers)", nil, 1);
    }

    NSUInteger repeats = 1;
    id repObj = spec[@"repeats"];
    if (repObj && ![repObj isKindOfClass:[NSNull class]] &&
        (!parse_json_uint(repObj, &repeats, NO) || repeats > kMaxReplayRepeats)) {
        return emit_replay_error(devName, gpuFamily, fnName,
                                 [NSString stringWithFormat:@"'repeats' must be an integer in 1..%lu",
                                  (unsigned long)kMaxReplayRepeats], nil, 1);
    }

    id<MTLComputeCommandEncoder> activeEnc = nil;
    BOOL encEnded = YES;
    @try {
        NSString *err = nil;
        id<MTLLibrary> library = load_library_from_spec(device, spec, &err);
        if (!library) return emit_replay_error(devName, gpuFamily, fnName, err, nil, 1);

        id<MTLComputePipelineState> pso = nil;
        id<MTLCommandQueue> queue = nil;
        if (!build_compute_pipeline(device, library, fnName, spec[@"function_constants"], grid, tg, &pso, &queue, &err)) {
            return emit_replay_error(devName, gpuFamily, fnName, err, nil, 1);
        }

        NSMutableArray<NSDictionary *> *boundBuffers = [NSMutableArray array];
        if (!parse_bound_buffers(device, spec[@"buffers"], 0, 1, boundBuffers, &err)) {
            return emit_replay_error(devName, gpuFamily, fnName, err, nil, 1);
        }
        NSMutableArray<NSMutableDictionary *> *boundBytes = [NSMutableArray array];
        if (!parse_bound_bytes(spec[@"bytes_args"], (NSMutableArray<NSDictionary *> *)boundBytes, &err)) {
            return emit_replay_error(devName, gpuFamily, fnName, err, nil, 1);
        }
        if (!apply_pointer_fixups(spec[@"pointer_fixups"], boundBuffers, boundBytes, &err)) {
            return emit_replay_error(devName, gpuFamily, fnName, err, nil, 1);
        }
        NSMutableArray<NSDictionary *> *tgMemList = [NSMutableArray array];
        if (!parse_threadgroup_memory(device, pso, spec[@"threadgroup_memory"], tgMemList, &err)) {
            return emit_replay_error(devName, gpuFamily, fnName, err, nil, 1);
        }

        uint64_t t0 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
        BOOL completed = YES;
        NSString *runErrMsg = @"";
        for (NSUInteger r = 0; r < repeats; r++) {
            id<MTLCommandBuffer> cmdBuf = [queue commandBuffer];
            if (!encode_compute_dispatch(cmdBuf, pso, boundBuffers, boundBytes, tgMemList,
                                         dispatchKind, grid, tg, &activeEnc, &encEnded)) {
                completed = NO;
                runErrMsg = @"failed to create command buffer or compute encoder";
                break;
            }
            [cmdBuf commit];
            [cmdBuf waitUntilCompleted];
            if (cmdBuf.status != MTLCommandBufferStatusCompleted) {
                completed = NO;
                runErrMsg = cmdBuf.error ? cmdBuf.error.localizedDescription : @"GPU command buffer failed";
                break;
            }
        }
        uint64_t t1 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
        uint64_t elapsedNs = (t1 >= t0) ? (t1 - t0) : 0;

        NSMutableArray<NSDictionary *> *outputs = [NSMutableArray arrayWithCapacity:boundBuffers.count];
        for (NSDictionary *be in boundBuffers) {
            id<MTLBuffer> buf = be[@"buffer"];
            NSUInteger idx = [be[@"index"] unsignedIntegerValue];
            NSUInteger offset = [be[@"offset"] unsignedIntegerValue];
            NSUInteger outLen = [be[@"out_len"] unsignedIntegerValue];
            NSString *dumpPath = be[@"dump_path"];
            if (offset > buf.length || outLen > buf.length - offset) {
                return emit_replay_error(devName, gpuFamily, fnName,
                                         [NSString stringWithFormat:@"buffer %lu readback range exceeds allocated length", (unsigned long)idx], nil, 1);
            }
            if (outLen > 0 && !buf.contents) {
                return emit_replay_error(devName, gpuFamily, fnName,
                                         [NSString stringWithFormat:@"buffer %lu contents is NULL", (unsigned long)idx], nil, 1);
            }
            const uint8_t *basePtr = (outLen > 0) ? ((const uint8_t *)buf.contents + offset) : (const uint8_t *)"";
            NSString *digest = sha256_hex(basePtr, (size_t)outLen);
            if (dumpPath.length > 0) {
                NSString *dumpErr = nil;
                if (!ensure_parent_dir(dumpPath, &dumpErr)) {
                    completed = NO;
                    runErrMsg = dumpErr ?: @"failed to create output dump_path directory";
                } else if (!write_file_atomic_private(dumpPath, basePtr, outLen, &dumpErr)) {
                    completed = NO;
                    runErrMsg = dumpErr ?: @"failed to write output dump_path";
                }
            }
            [outputs addObject:@{
                @"index": @(idx),
                @"length": @(outLen),
                @"sha256": digest,
                @"dump_path": dumpPath ?: @"",
            }];
        }

        print_json(@{
            @"ok": @(completed),
            @"device": devName,
            @"gpu_family": gpuFamily,
            @"kernel": fnName,
            @"status": completed ? @"completed" : @"error",
            @"error": runErrMsg ?: @"",
            @"shader_validation_stderr": @"",
            @"elapsed_ns": @(elapsedNs),
            @"max_total_threads_per_threadgroup": @(pso.maxTotalThreadsPerThreadgroup),
            @"thread_execution_width": @(pso.threadExecutionWidth),
            @"outputs": outputs,
        });
        return completed ? 0 : 1;
    } @catch (NSException *ex) {
        safe_end_encoding(activeEnc, encEnded);
        return emit_replay_error(devName, gpuFamily, fnName, format_exception(ex), nil, 1);
    }
}

static void print_usage(void) {
    fprintf(stderr,
            "usage:\n"
            "  airlean-metal-host --info\n"
            "  airlean-metal-host --run <file.metallib> --kernel <name> --grid <N|WxHxD> --tg <T|TxTyTz>"
            " [--buffers <K>] [--buf-bytes <B>]\n"
            "  airlean-metal-host --record <out-dir> [--dylib <path>] [--quiet] [--no-snapshot] [--timeout <sec>] -- <cmd> [args...]\n"
            "  airlean-metal-host --replay <spec.json>\n");
}

int main(int argc, const char *argv[]) {
    @autoreleasepool {
        @try {
            if (argc < 2) { print_usage(); return 2; }
            if (strcmp(argv[1], "--info") == 0) {
                if (argc != 2) { print_usage(); return 2; }
                return cmd_info();
            }
            if (strcmp(argv[1], "--replay") == 0) {
                if (argc != 3) { print_usage(); return 2; }
                return cmd_replay(argv[0], argv[2]);
            }
            if (strcmp(argv[1], "--help") == 0 || strcmp(argv[1], "-h") == 0) {
                print_usage();
                return 0;
            }

            BOOL isRecord = NO;
            for (int i = 1; i < argc; i++) {
                if (strcmp(argv[i], "--") == 0) break;
                if (strcmp(argv[i], "--record") == 0) { isRecord = YES; break; }
                if (strcmp(argv[i], "--run") == 0 || strcmp(argv[i], "--replay") == 0 ||
                    strcmp(argv[i], "--kernel") == 0 || strcmp(argv[i], "--grid") == 0 ||
                    strcmp(argv[i], "--tg") == 0 || strcmp(argv[i], "--out") == 0 ||
                    strcmp(argv[i], "--dylib") == 0 || strcmp(argv[i], "--timeout") == 0 ||
                    strcmp(argv[i], "--buffers") == 0 || strcmp(argv[i], "--buf-bytes") == 0) {
                    i++;
                    continue;
                }
            }
            if (isRecord) {
                const char *outDir = NULL, *dylibPath = NULL;
                BOOL quiet = NO, noSnapshot = NO;
                double timeoutSec = 0.0;
                int sepIdx = -1;
                for (int i = 1; i < argc; i++) {
                    if (strcmp(argv[i], "--") == 0) { sepIdx = i; break; }
                    if (strcmp(argv[i], "--record") == 0) {
                        if (i + 1 >= argc || strcmp(argv[i + 1], "--") == 0) {
                            return emit_error(@"--record requires a value (<out-dir>)", 2);
                        }
                        outDir = argv[++i];
                    } else if (strcmp(argv[i], "--dylib") == 0) {
                        if (i + 1 >= argc || strcmp(argv[i + 1], "--") == 0) {
                            return emit_error(@"--dylib requires a value (<path>)", 2);
                        }
                        dylibPath = argv[++i];
                    } else if (strcmp(argv[i], "--quiet") == 0 || strcmp(argv[i], "-q") == 0) {
                        quiet = YES;
                    } else if (strcmp(argv[i], "--no-snapshot") == 0) {
                        noSnapshot = YES;
                    } else if (strcmp(argv[i], "--timeout") == 0) {
                        if (i + 1 >= argc || strcmp(argv[i + 1], "--") == 0) {
                            return emit_error(@"--timeout requires a value (<sec>)", 2);
                        }
                        if (!parse_pos_double_arg(argv[++i], &timeoutSec, kMaxTimeoutSec)) {
                            return emit_error(@"invalid --timeout value (expected positive number of seconds)", 2);
                        }
                    } else {
                        NSString *argStr = [NSString stringWithUTF8String:argv[i]] ?: @"<non-utf8>";
                        return emit_error([NSString stringWithFormat:@"invalid --record argument: %@", argStr], 2);
                    }
                }
                if (!outDir || !*outDir || sepIdx < 0 || sepIdx + 1 >= argc) {
                    return emit_error(@"--record requires <out-dir> and -- <cmd> [args...]", 2);
                }
                return cmd_record(outDir, dylibPath, quiet, noSnapshot, timeoutSec, argc - (sepIdx + 1), &argv[sepIdx + 1]);
            }

            const char *libPath = NULL, *kernelName = NULL, *gridStr = NULL, *tgStr = NULL;
            NSUInteger numBuffers = 4, bufBytes = 4096;
            for (int i = 1; i < argc; i++) {
                if (strcmp(argv[i], "--run") == 0 && i + 1 < argc) {
                    libPath = argv[++i];
                } else if (strcmp(argv[i], "--kernel") == 0 && i + 1 < argc) {
                    kernelName = argv[++i];
                } else if (strcmp(argv[i], "--grid") == 0 && i + 1 < argc) {
                    gridStr = argv[++i];
                } else if (strcmp(argv[i], "--tg") == 0 && i + 1 < argc) {
                    tgStr = argv[++i];
                } else if (strcmp(argv[i], "--buffers") == 0 && i + 1 < argc) {
                    if (!parse_uint_arg(argv[++i], &numBuffers, YES)) {
                        return emit_error(@"invalid --buffers count (expected non-negative integer)", 2);
                    }
                    if (numBuffers > kMaxMetalComputeBuffers) {
                        return emit_error([NSString stringWithFormat:@"--buffers must be <= %lu",
                                           (unsigned long)kMaxMetalComputeBuffers], 2);
                    }
                } else if (strcmp(argv[i], "--buf-bytes") == 0 && i + 1 < argc) {
                    if (!parse_uint_arg(argv[++i], &bufBytes, NO)) {
                        return emit_error(@"invalid --buf-bytes size (expected positive integer)", 2);
                    }
                } else {
                    print_usage();
                    return 2;
                }
            }
            if (!libPath || !kernelName || !gridStr || !tgStr) { print_usage(); return 2; }
            MTLSize grid, tg;
            if (!parse_size3(gridStr, &grid) || !parse_size3(tgStr, &tg)) {
                return emit_error(@"invalid --grid or --tg dimensions (expected positive N or WxHxD)", 2);
            }
            return cmd_run(libPath, kernelName, grid, tg, numBuffers, bufBytes);
        } @catch (NSException *ex) {
            return emit_error(format_exception(ex), 1);
        }
    }
}
