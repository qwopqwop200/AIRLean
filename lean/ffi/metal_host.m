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
#include <dispatch/dispatch.h>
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
static const NSUInteger kServeLibCacheCap = 64;
static const NSUInteger kServePsoCacheCap = 128;
static const NSUInteger kMaxRenderTargetDim = 2048;
static const NSUInteger kMaxTextureDim = 4096;
static const NSUInteger kMaxTextureDepth = 256;
static const double kDefaultReplayTimeoutSec = 60.0;
static const double kMaxTimeoutSec = 86400.0;
static const char *const kShaderValReexecEnv = "AIRLEAN_HOST_SHADER_VAL_REEXEC";

static volatile sig_atomic_t g_serve_stop = 0;

static void handle_serve_stop_signal(int sig) {
    (void)sig;
    g_serve_stop = 1;
}

@interface AirleanLRUCache : NSObject
- (instancetype)initWithCapacity:(NSUInteger)cap;
- (id)objectForKey:(NSString *)key;
- (void)setObject:(id)obj forKey:(NSString *)key;
@end

@implementation AirleanLRUCache {
    NSUInteger _cap;
    NSMutableDictionary<NSString *, id> *_map;
    NSMutableArray<NSString *> *_order;
}

- (instancetype)initWithCapacity:(NSUInteger)cap {
    self = [super init];
    if (self) {
        _cap = (cap > 0) ? cap : 1;
        _map = [NSMutableDictionary dictionaryWithCapacity:_cap];
        _order = [NSMutableArray arrayWithCapacity:_cap];
    }
    return self;
}

- (id)objectForKey:(NSString *)key {
    if (!key) return nil;
    id val = _map[key];
    if (val) {
        [_order removeObject:key];
        [_order addObject:key];
    }
    return val;
}

- (void)setObject:(id)obj forKey:(NSString *)key {
    if (!obj || !key) return;
    if (_map[key]) {
        [_order removeObject:key];
    } else if (_order.count >= _cap) {
        NSString *evict = _order[0];
        [_order removeObjectAtIndex:0];
        [_map removeObjectForKey:evict];
    }
    _map[key] = obj;
    [_order addObject:key];
}

@end

static void print_json_to(FILE *fp, NSDictionary *dict) {
    NSError *err = nil;
    NSData *data = [NSJSONSerialization dataWithJSONObject:dict options:NSJSONWritingSortedKeys error:&err];
    if (!data || err) {
        fputs("{\"ok\":false,\"error\":\"json serialization failed\"}\n", fp);
        fflush(fp);
        return;
    }
    fwrite(data.bytes, 1, data.length, fp);
    fputc('\n', fp);
    fflush(fp);
}

static void print_json(NSDictionary *dict) {
    print_json_to(stdout, dict);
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

static void safe_end_render_encoding(id<MTLRenderCommandEncoder> enc, BOOL ended) {
    if (enc && !ended) {
        @try { [enc endEncoding]; } @catch (NSException *innerEx) { (void)innerEx; }
    }
}

static NSDictionary *make_replay_response(BOOL ok, NSString *deviceName, NSString *gpuFamily,
                                          NSString *kernelName, NSString *status,
                                          NSString *errMsg, NSString *svStderr,
                                          uint64_t elapsedNs, NSUInteger maxTpt, NSUInteger tew,
                                          NSArray *outputs, NSArray *repeatOutputs) {
    NSMutableDictionary *d = [@{
        @"ok": @(ok),
        @"device": deviceName ?: @"",
        @"gpu_family": gpuFamily ?: @"",
        @"kernel": kernelName ?: @"",
        @"status": status ?: (ok ? @"completed" : @"error"),
        @"error": errMsg ?: @"",
        @"shader_validation_stderr": svStderr ?: @"",
        @"elapsed_ns": @(elapsedNs),
        @"max_total_threads_per_threadgroup": @(maxTpt),
        @"thread_execution_width": @(tew),
        @"outputs": outputs ?: @[],
    } mutableCopy];
    if (repeatOutputs) d[@"repeat_outputs"] = repeatOutputs;
    return d;
}

static NSString *hex_encode_bytes(const void *bytes, size_t len) {
    if (!bytes || len == 0) return @"";
    char *hex = (char *)malloc(len * 2 + 1);
    if (!hex) return @"";
    static const char digits[] = "0123456789abcdef";
    const uint8_t *p = (const uint8_t *)bytes;
    for (size_t i = 0; i < len; i++) {
        hex[i * 2] = digits[(p[i] >> 4) & 0xFU];
        hex[i * 2 + 1] = digits[p[i] & 0xFU];
    }
    hex[len * 2] = '\0';
    NSString *s = [[NSString alloc] initWithBytesNoCopy:hex length:len * 2
                                               encoding:NSUTF8StringEncoding freeWhenDone:YES];
    if (!s) { free(hex); return @""; }
    return s;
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

static void terminate_pg_and_wait_grace(pid_t pid, int *status, uint64_t graceNs) {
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
    uint64_t graceEnd = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) + graceNs;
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

static void terminate_pg_and_wait(pid_t pid, int *status) {
    terminate_pg_and_wait_grace(pid, status, 2000000000ULL);
}

static pid_t waitpid_with_timeout_grace(pid_t pid, double timeoutSec, uint64_t termGraceNs,
                                        int *status, BOOL *outTimedOut) {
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
            terminate_pg_and_wait_grace(pid, status, termGraceNs);
            return pid;
        }
        (void)poll(NULL, 0, 20);
    }
}

static pid_t waitpid_with_timeout(pid_t pid, double timeoutSec, int *status, BOOL *outTimedOut) {
    return waitpid_with_timeout_grace(pid, timeoutSec, 2000000000ULL, status, outTimedOut);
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
            *outErr = @"invalid 'dispatch_kind' (expected 'threads', 'threadgroups', or 'render')";
            return NO;
        }
        if ([(NSString *)dkObj length] > 0) dk = (NSString *)dkObj;
    }
    if (![dk isEqualToString:@"threads"] &&
        ![dk isEqualToString:@"threadgroups"] &&
        ![dk isEqualToString:@"render"]) {
        *outErr = [NSString stringWithFormat:@"invalid dispatch_kind '%@' (expected 'threads', 'threadgroups', or 'render')", dk];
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

static NSString *canonical_number_tag(NSNumber *num) {
    const char *ct = num.objCType;
    if (!ct || !ct[0]) return [NSString stringWithFormat:@"n:%@", [num stringValue]];
    switch (ct[0]) {
        case 'c': case 's': case 'i': case 'l': case 'q':
            return [NSString stringWithFormat:@"n:i:%lld", [num longLongValue]];
        case 'C': case 'S': case 'I': case 'L': case 'Q':
            return [NSString stringWithFormat:@"n:u:%llu", [num unsignedLongLongValue]];
        case 'f': case 'd': {
            double d = [num doubleValue];
            uint64_t bits = 0;
            memcpy(&bits, &d, sizeof(bits));
            return [NSString stringWithFormat:@"n:f:%016llx", (unsigned long long)bits];
        }
        default:
            return [NSString stringWithFormat:@"n:%@", [num stringValue]];
    }
}

static BOOL build_compile_options_keyed(id optObj, MTLCompileOptions *__strong *outOpts,
                                        NSString *__strong *outCanonicalKey, NSString **outErr) {
    MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
    if (!optObj || [optObj isKindOfClass:[NSNull class]]) {
        *outOpts = opts;
        if (outCanonicalKey) *outCanonicalKey = @"default";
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
    NSMutableDictionary<NSString *, NSString *> *macroKeyTags = [NSMutableDictionary dictionary];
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
                macroKeyTags[k] = [NSString stringWithFormat:@"s:%lu:%@", (unsigned long)vsLen, vs];
            } else if (is_json_bool(v)) {
                BOOL bv = [(NSNumber *)v boolValue];
                macros[k] = bv ? @(1) : @(0);
                macroKeyTags[k] = bv ? @"b:1" : @"b:0";
            } else if (is_json_number_not_bool(v)) {
                macros[k] = (NSNumber *)v;
                macroKeyTags[k] = canonical_number_tag((NSNumber *)v);
            } else {
                *outErr = [NSString stringWithFormat:@"compile_options.preprocessor_macros[%@] must be a string, number, or boolean", k];
                return NO;
            }
        }
        opts.preprocessorMacros = macros;
    }
    if (outCanonicalKey) {
        NSMutableString *ck = [NSMutableString stringWithFormat:
            @"fm:%d:%d|mm:%d:%ld|fp:%d:%ld|opt:%d:%ld|pi:%d:%d|lv:%d:%lu|pm:",
            hasFm ? 1 : 0, fmVal ? 1 : 0,
            hasMathMode ? 1 : 0, (long)mathModeVal,
            hasFpFuncs ? 1 : 0, (long)fpFuncsVal,
            hasOptLevel ? 1 : 0, (long)optLevelVal,
            hasPi ? 1 : 0, piVal ? 1 : 0,
            hasLv ? 1 : 0, (unsigned long)lvVal];
        NSArray<NSString *> *sortedKeys = [[macroKeyTags allKeys] sortedArrayUsingSelector:@selector(compare:)];
        for (NSString *mk in sortedKeys) {
            NSString *tag = macroKeyTags[mk];
            [ck appendFormat:@"%lu:%@=%lu:%@;",
             (unsigned long)mk.length, mk, (unsigned long)tag.length, tag];
        }
        *outCanonicalKey = ck;
    }
    *outOpts = opts;
    return YES;
}

static id<MTLLibrary> load_library_from_spec_cached(id<MTLDevice> device, AirleanLRUCache *libCache,
                                                    NSDictionary *spec, NSString *__strong *outLibKey,
                                                    NSString **outErr) {
    id libObj = spec[@"metallib"];
    if (!([libObj isKindOfClass:[NSString class]] && [(NSString *)libObj length] > 0)) {
        libObj = spec[@"library_path"];
    }
    if ([libObj isKindOfClass:[NSString class]] && [(NSString *)libObj length] > 0) {
        NSString *rawPath = (NSString *)libObj;
        NSString *realPath = canonicalize_abs_path(rawPath, YES);
        NSString *libKey = nil;
        if (realPath && realPath.fileSystemRepresentation) {
            struct stat st;
            if (stat(realPath.fileSystemRepresentation, &st) == 0 && S_ISREG(st.st_mode)) {
                libKey = [NSString stringWithFormat:@"metallib:%lu:%@|dev:%llu|ino:%llu|sz:%lld|mt:%lld.%09ld",
                          (unsigned long)realPath.length, realPath,
                          (unsigned long long)st.st_dev,
                          (unsigned long long)st.st_ino,
                          (long long)st.st_size,
                          (long long)st.st_mtimespec.tv_sec,
                          (long)st.st_mtimespec.tv_nsec];
                if (libCache) {
                    id<MTLLibrary> cached = [libCache objectForKey:libKey];
                    if (cached) {
                        if (outLibKey) *outLibKey = libKey;
                        return cached;
                    }
                }
            }
        }
        NSURL *url = [NSURL fileURLWithPath:realPath ?: rawPath];
        if (!url) { *outErr = @"invalid metallib path"; return nil; }
        NSError *err = nil;
        id<MTLLibrary> lib = [device newLibraryWithURL:url error:&err];
        if (!lib) {
            *outErr = err ? err.localizedDescription : @"failed to load metallib";
            return nil;
        }
        if (libCache && libKey) [libCache setObject:lib forKey:libKey];
        if (outLibKey) *outLibKey = libKey;
        return lib;
    }
    id srcObj = spec[@"source"];
    if ([srcObj isKindOfClass:[NSString class]] && [(NSString *)srcObj length] > 0) {
        NSString *srcStr = (NSString *)srcObj;
        MTLCompileOptions *opts = nil;
        NSString *optsKey = nil;
        if (!build_compile_options_keyed(spec[@"compile_options"], &opts, &optsKey, outErr)) return nil;
        const char *srcUtf8 = srcStr.UTF8String;
        NSUInteger srcLen = [srcStr lengthOfBytesUsingEncoding:NSUTF8StringEncoding];
        NSString *srcHash = srcUtf8 ? sha256_hex(srcUtf8, (size_t)srcLen) : @"";
        NSString *libKey = [NSString stringWithFormat:@"source:%@|opts:%@", srcHash, optsKey ?: @"default"];
        if (libCache) {
            id<MTLLibrary> cached = [libCache objectForKey:libKey];
            if (cached) {
                if (outLibKey) *outLibKey = libKey;
                return cached;
            }
        }
        NSError *err = nil;
        id<MTLLibrary> lib = [device newLibraryWithSource:srcStr options:opts error:&err];
        if (!lib) {
            *outErr = err ? err.localizedDescription : @"failed to compile MSL source";
            return nil;
        }
        if (libCache) [libCache setObject:lib forKey:libKey];
        if (outLibKey) *outLibKey = libKey;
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

static BOOL parse_function_constants(id fcObj, MTLFunctionConstantValues *__strong *outFcv,
                                     NSString *__strong *outCanonicalKey, NSString **outErr) {
    if (fcObj && ![fcObj isKindOfClass:[NSNull class]] && ![fcObj isKindOfClass:[NSDictionary class]]) {
        *outErr = @"function_constants must be a JSON object";
        return NO;
    }
    MTLFunctionConstantValues *fcv = [[MTLFunctionConstantValues alloc] init];
    NSMutableArray<NSDictionary *> *parsed = [NSMutableArray array];
    if ([fcObj isKindOfClass:[NSDictionary class]]) {
        NSDictionary *fcDict = (NSDictionary *)fcObj;
        for (id rawKey in fcDict) {
            if (![rawKey isKindOfClass:[NSString class]]) {
                *outErr = @"function_constants key must be a string index";
                return NO;
            }
            NSString *keyStr = (NSString *)rawKey;
            unsigned long long idx = 0;
            if (!parse_strict_u64_key(keyStr, &idx) || idx > kMaxMetalFunctionConstantIndex) {
                *outErr = [NSString stringWithFormat:@"invalid function_constants index: %@", keyStr];
                return NO;
            }
            id valObj = fcDict[keyStr];
            if (![valObj isKindOfClass:[NSDictionary class]]) {
                *outErr = [NSString stringWithFormat:@"function_constants[%@] must be an object", keyStr];
                return NO;
            }
            NSDictionary *entry = (NSDictionary *)valObj;
            if (![entry[@"type"] isKindOfClass:[NSString class]]) {
                *outErr = [NSString stringWithFormat:@"function_constants[%@] requires string 'type'", keyStr];
                return NO;
            }
            NSString *t = (NSString *)entry[@"type"];
            MTLDataType dt = MTLDataTypeNone;
            NSData *rawBytes = nil;

            id rawObj = entry[@"raw"];
            if (rawObj && ![rawObj isKindOfClass:[NSNull class]]) {
                const FCTypeInfo *ti = lookup_fc_type(t);
                if (!ti) {
                    *outErr = [NSString stringWithFormat:@"unsupported function constant type for raw value: %@", t];
                    return NO;
                }
                if (![rawObj isKindOfClass:[NSString class]] || [(NSString *)rawObj length] == 0) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@].raw must be a non-empty base64 string", keyStr];
                    return NO;
                }
                NSData *rawData = decode_base64_strict((NSString *)rawObj);
                if (!rawData || rawData.length != ti->size) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@].raw invalid base64 or wrong byte length for %@ (expected %zu)",
                               keyStr, t, ti->size];
                    return NO;
                }
                dt = ti->dt;
                rawBytes = rawData;
            } else {
                id vObj = entry[@"value"];
                if (!vObj || [vObj isKindOfClass:[NSNull class]]) {
                    *outErr = [NSString stringWithFormat:@"function_constants[%@] requires 'value' or 'raw'", keyStr];
                    return NO;
                }
                long long sv = 0;
                unsigned long long uv = 0;
                float fv = 0.0f;
                if ([t isEqualToString:@"bool"]) {
                    if (!is_json_bool(vObj)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] bool value must be a JSON boolean", keyStr];
                        return NO;
                    }
                    bool v = [(NSNumber *)vObj boolValue] ? true : false;
                    dt = MTLDataTypeBool;
                    rawBytes = [NSData dataWithBytes:&v length:sizeof(v)];
                } else if ([t isEqualToString:@"char"]) {
                    if (!parse_exact_signed(vObj, INT8_MIN, INT8_MAX, &sv)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for char", keyStr];
                        return NO;
                    }
                    int8_t v = (int8_t)sv;
                    dt = MTLDataTypeChar;
                    rawBytes = [NSData dataWithBytes:&v length:sizeof(v)];
                } else if ([t isEqualToString:@"uchar"]) {
                    if (!parse_exact_unsigned(vObj, UINT8_MAX, &uv)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for uchar", keyStr];
                        return NO;
                    }
                    uint8_t v = (uint8_t)uv;
                    dt = MTLDataTypeUChar;
                    rawBytes = [NSData dataWithBytes:&v length:sizeof(v)];
                } else if ([t isEqualToString:@"short"]) {
                    if (!parse_exact_signed(vObj, INT16_MIN, INT16_MAX, &sv)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for short", keyStr];
                        return NO;
                    }
                    int16_t v = (int16_t)sv;
                    dt = MTLDataTypeShort;
                    rawBytes = [NSData dataWithBytes:&v length:sizeof(v)];
                } else if ([t isEqualToString:@"ushort"]) {
                    if (!parse_exact_unsigned(vObj, UINT16_MAX, &uv)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for ushort", keyStr];
                        return NO;
                    }
                    uint16_t v = (uint16_t)uv;
                    dt = MTLDataTypeUShort;
                    rawBytes = [NSData dataWithBytes:&v length:sizeof(v)];
                } else if ([t isEqualToString:@"int"]) {
                    if (!parse_exact_signed(vObj, INT32_MIN, INT32_MAX, &sv)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for int", keyStr];
                        return NO;
                    }
                    int32_t v = (int32_t)sv;
                    dt = MTLDataTypeInt;
                    rawBytes = [NSData dataWithBytes:&v length:sizeof(v)];
                } else if ([t isEqualToString:@"uint"]) {
                    if (!parse_exact_unsigned(vObj, UINT32_MAX, &uv)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for uint", keyStr];
                        return NO;
                    }
                    uint32_t v = (uint32_t)uv;
                    dt = MTLDataTypeUInt;
                    rawBytes = [NSData dataWithBytes:&v length:sizeof(v)];
                } else if ([t isEqualToString:@"long"]) {
                    if (!parse_exact_signed(vObj, INT64_MIN, INT64_MAX, &sv)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for long", keyStr];
                        return NO;
                    }
                    int64_t v = (int64_t)sv;
                    dt = MTLDataTypeLong;
                    rawBytes = [NSData dataWithBytes:&v length:sizeof(v)];
                } else if ([t isEqualToString:@"ulong"]) {
                    if (!parse_exact_unsigned(vObj, UINT64_MAX, &uv)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] value out of range or invalid for ulong", keyStr];
                        return NO;
                    }
                    uint64_t v = (uint64_t)uv;
                    dt = MTLDataTypeULong;
                    rawBytes = [NSData dataWithBytes:&v length:sizeof(v)];
                } else if ([t isEqualToString:@"float"]) {
                    if (!parse_special_float(vObj, &fv)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] invalid float value", keyStr];
                        return NO;
                    }
                    dt = MTLDataTypeFloat;
                    rawBytes = [NSData dataWithBytes:&fv length:sizeof(fv)];
                } else if ([t isEqualToString:@"half"]) {
                    if (!parse_special_float(vObj, &fv)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] invalid half value", keyStr];
                        return NO;
                    }
                    __fp16 hv = (__fp16)fv;
                    dt = MTLDataTypeHalf;
                    rawBytes = [NSData dataWithBytes:&hv length:sizeof(hv)];
                } else if ([t isEqualToString:@"bfloat"]) {
                    if (!parse_special_float(vObj, &fv)) {
                        *outErr = [NSString stringWithFormat:@"function_constants[%@] invalid bfloat value", keyStr];
                        return NO;
                    }
                    uint16_t bv = float_to_bfloat16(fv);
                    dt = (MTLDataType)121;
                    rawBytes = [NSData dataWithBytes:&bv length:sizeof(bv)];
                } else {
                    *outErr = [NSString stringWithFormat:@"unsupported function constant type: %@", t];
                    return NO;
                }
            }
            [parsed addObject:@{
                @"index": @(idx),
                @"dt": @((NSUInteger)dt),
                @"bytes": rawBytes,
            }];
        }
    }
    [parsed sortUsingComparator:^NSComparisonResult(NSDictionary *a, NSDictionary *b) {
        unsigned long long ia = [a[@"index"] unsignedLongLongValue];
        unsigned long long ib = [b[@"index"] unsignedLongLongValue];
        if (ia < ib) return NSOrderedAscending;
        if (ia > ib) return NSOrderedDescending;
        return NSOrderedSame;
    }];
    NSMutableString *fcKey = [NSMutableString string];
    for (NSDictionary *rec in parsed) {
        unsigned long long idx = [rec[@"index"] unsignedLongLongValue];
        MTLDataType dt = (MTLDataType)[rec[@"dt"] unsignedIntegerValue];
        NSData *rawBytes = rec[@"bytes"];
        [fcv setConstantValue:rawBytes.bytes type:dt atIndex:(NSUInteger)idx];
        [fcKey appendFormat:@"%llu:%lu:%lu:%@;",
         idx, (unsigned long)dt, (unsigned long)rawBytes.length,
         hex_encode_bytes(rawBytes.bytes, rawBytes.length)];
    }
    *outFcv = fcv;
    if (outCanonicalKey) *outCanonicalKey = fcKey;
    return YES;
}

static id<MTLFunction> make_function_with_fcv(id<MTLLibrary> library, NSString *fnName,
                                              MTLFunctionConstantValues *fcv, NSString **outErr) {
    NSError *err = nil;
    id<MTLFunction> fn = [library newFunctionWithName:fnName constantValues:fcv error:&err];
    if (!fn) {
        *outErr = err ? err.localizedDescription
                      : [NSString stringWithFormat:@"kernel '%@' not found in library", fnName];
    }
    return fn;
}

static BOOL build_compute_pipeline_cached(id<MTLDevice> device, AirleanLRUCache *libCache,
                                          AirleanLRUCache *psoCache, NSDictionary *spec,
                                          NSString *fnName, MTLSize grid, MTLSize tg,
                                          id<MTLComputePipelineState> __strong *outPso,
                                          NSString **outErr) {
    NSString *libKey = nil;
    id<MTLLibrary> library = load_library_from_spec_cached(device, libCache, spec, &libKey, outErr);
    if (!library) return NO;

    MTLFunctionConstantValues *fcv = nil;
    NSString *fcKey = nil;
    if (!parse_function_constants(spec[@"function_constants"], &fcv, &fcKey, outErr)) return NO;

    NSString *psoKey = nil;
    if (psoCache && libKey) {
        psoKey = [NSString stringWithFormat:@"%lu:%@|%lu:%@|%@",
                  (unsigned long)libKey.length, libKey,
                  (unsigned long)fnName.length, fnName,
                  fcKey ?: @""];
        id<MTLComputePipelineState> cachedPso = [psoCache objectForKey:psoKey];
        if (cachedPso) {
            if (!validate_dispatch_geometry(device, cachedPso, grid, tg, outErr)) return NO;
            *outPso = cachedPso;
            return YES;
        }
    }

    id<MTLFunction> fn = make_function_with_fcv(library, fnName, fcv, outErr);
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
    if (psoCache && psoKey) [psoCache setObject:pso forKey:psoKey];
    if (!validate_dispatch_geometry(device, pso, grid, tg, outErr)) return NO;
    *outPso = pso;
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

static BOOL pread_regular_file_slice(NSString *path, uint64_t fileOffset, uint64_t sliceLen,
                                     uint8_t *dst, NSUInteger copyLen, NSString **errOut) {
    const char *fsRep = path.fileSystemRepresentation;
    if (!fsRep || !*fsRep) {
        if (errOut) *errOut = [NSString stringWithFormat:@"invalid blob path: %@", path];
        return NO;
    }
    if (fileOffset > (uint64_t)INT64_MAX) {
        if (errOut) *errOut = [NSString stringWithFormat:@"blob offset (%llu) exceeds off_t range for %@",
                               (unsigned long long)fileOffset, path];
        return NO;
    }
    uint64_t sliceEnd = 0;
    if (__builtin_add_overflow(fileOffset, sliceLen, &sliceEnd) || sliceEnd > (uint64_t)INT64_MAX) {
        if (errOut) *errOut = [NSString stringWithFormat:@"blob offset (%llu) + length (%llu) overflows for %@",
                               (unsigned long long)fileOffset, (unsigned long long)sliceLen, path];
        return NO;
    }
    if ((uint64_t)copyLen > sliceLen) {
        if (errOut) *errOut = [NSString stringWithFormat:@"blob copy length (%lu) exceeds slice length (%llu) for %@",
                               (unsigned long)copyLen, (unsigned long long)sliceLen, path];
        return NO;
    }
    int fd = -1;
    @try {
        do { fd = open(fsRep, O_RDONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK); } while (fd < 0 && errno == EINTR);
        if (fd < 0) {
            if (errOut) *errOut = [NSString stringWithFormat:@"failed to open blob %@: %s", path, strerror(errno)];
            return NO;
        }
        struct stat st;
        if (fstat(fd, &st) != 0) {
            if (errOut) *errOut = [NSString stringWithFormat:@"fstat failed for blob %@: %s", path, strerror(errno)];
            return NO;
        }
        if (!S_ISREG(st.st_mode)) {
            if (errOut) *errOut = [NSString stringWithFormat:@"blob path is not a regular file: %@", path];
            return NO;
        }
        int fl = fcntl(fd, F_GETFL);
        if (fl < 0 || fcntl(fd, F_SETFL, fl & ~O_NONBLOCK) < 0) {
            if (errOut) *errOut = [NSString stringWithFormat:@"fcntl failed for blob %@: %s", path, strerror(errno)];
            return NO;
        }
        if (st.st_size < 0 || sliceEnd > (uint64_t)st.st_size) {
            if (errOut) *errOut = [NSString stringWithFormat:@"blob range [%llu, %llu) exceeds file size (%lld) for %@",
                                   (unsigned long long)fileOffset, (unsigned long long)sliceEnd,
                                   (long long)st.st_size, path];
            return NO;
        }
        NSUInteger done = 0;
        while (done < copyLen) {
            size_t rem = (size_t)(copyLen - done);
            if (rem > (size_t)0x40000000U) rem = (size_t)0x40000000U;
            ssize_t n = pread(fd, dst + done, rem, (off_t)(fileOffset + (uint64_t)done));
            if (n < 0) {
                if (errno == EINTR) continue;
                if (errOut) *errOut = [NSString stringWithFormat:@"pread failed for blob %@ at offset %llu: %s",
                                       path, (unsigned long long)(fileOffset + (uint64_t)done), strerror(errno)];
                return NO;
            }
            if (n == 0) {
                if (errOut) *errOut = [NSString stringWithFormat:@"unexpected short read (EOF) from blob %@ at offset %llu (%lu/%lu bytes)",
                                       path, (unsigned long long)(fileOffset + (uint64_t)done),
                                       (unsigned long)done, (unsigned long)copyLen];
                return NO;
            }
            done += (NSUInteger)n;
        }
        return YES;
    } @finally {
        if (fd >= 0) close(fd);
    }
}

static BOOL allocate_buffer_from_dict(id<MTLDevice> device, NSDictionary *bd, NSString *label,
                                      NSUInteger defaultLen, NSUInteger minTail,
                                      BOOL respectExplicitZeroLen,
                                      id<MTLBuffer> __strong *outBuf, NSUInteger *outOffset,
                                      NSUInteger *outLenOut, NSUInteger *outAllocLen,
                                      NSString *__strong *outDumpPath, NSString **outErr) {
    NSUInteger offset = 0, reqLen = 0, reqAllocLen = 0;
    id offObj = bd[@"offset"];
    if (offObj && ![offObj isKindOfClass:[NSNull class]] && !parse_json_uint(offObj, &offset, YES)) {
        *outErr = [NSString stringWithFormat:@"invalid 'offset' in %@", label];
        return NO;
    }
    BOOL hasReqLen = NO;
    id lenObj = bd[@"length"];
    if (lenObj && ![lenObj isKindOfClass:[NSNull class]]) {
        if (!parse_json_uint(lenObj, &reqLen, YES)) {
            *outErr = [NSString stringWithFormat:@"invalid 'length' in %@", label];
            return NO;
        }
        hasReqLen = YES;
    }
    id allocLenObj = bd[@"alloc_length"];
    if (allocLenObj && ![allocLenObj isKindOfClass:[NSNull class]] && !parse_json_uint(allocLenObj, &reqAllocLen, YES)) {
        *outErr = [NSString stringWithFormat:@"invalid 'alloc_length' in %@", label];
        return NO;
    }

    BOOL hasBlob = NO;
    NSString *blobPath = nil;
    NSUInteger blobOff = 0, blobLen = 0;
    id blobPathObj = bd[@"blob_path"];
    if (blobPathObj && ![blobPathObj isKindOfClass:[NSNull class]]) {
        if (![blobPathObj isKindOfClass:[NSString class]]) {
            *outErr = [NSString stringWithFormat:@"invalid 'blob_path' in %@", label];
            return NO;
        }
        if ([(NSString *)blobPathObj length] > 0) {
            blobPath = (NSString *)blobPathObj;
            id boObj = bd[@"blob_offset"];
            if (boObj && ![boObj isKindOfClass:[NSNull class]] && !parse_json_uint(boObj, &blobOff, YES)) {
                *outErr = [NSString stringWithFormat:@"invalid 'blob_offset' in %@", label];
                return NO;
            }
            if (!parse_json_uint(bd[@"blob_length"], &blobLen, YES)) {
                *outErr = [NSString stringWithFormat:@"%@ with 'blob_path' requires non-negative integer 'blob_length'", label];
                return NO;
            }
            if (blobLen > device.maxBufferLength) {
                *outErr = [NSString stringWithFormat:@"%@ blob_length (%lu) exceeds device maxBufferLength (%lu)",
                           label, (unsigned long)blobLen, (unsigned long)device.maxBufferLength];
                return NO;
            }
            hasBlob = YES;
        }
    }

    NSData *initData = nil;
    if (!hasBlob) {
        if ([bd[@"file"] isKindOfClass:[NSString class]] && [(NSString *)bd[@"file"] length] > 0) {
            NSString *fileStr = (NSString *)bd[@"file"];
            initData = read_regular_file_bounded(fileStr, (uint64_t)device.maxBufferLength, outErr);
            if (!initData) return NO;
        } else if ([bd[@"data_b64"] isKindOfClass:[NSString class]] && [(NSString *)bd[@"data_b64"] length] > 0) {
            initData = decode_base64_strict((NSString *)bd[@"data_b64"]);
            if (!initData) {
                *outErr = [NSString stringWithFormat:@"invalid base64 in %@", label];
                return NO;
            }
        }
    }

    BOOL hasBeforeBlob = NO;
    NSString *beforeBlobPath = nil;
    NSUInteger beforeBlobOff = 0, beforeBlobLen = 0;
    id beforeBlobPathObj = bd[@"before_blob_path"];
    if (beforeBlobPathObj && ![beforeBlobPathObj isKindOfClass:[NSNull class]]) {
        if (![beforeBlobPathObj isKindOfClass:[NSString class]]) {
            *outErr = [NSString stringWithFormat:@"invalid 'before_blob_path' in %@", label];
            return NO;
        }
        if ([(NSString *)beforeBlobPathObj length] > 0) {
            beforeBlobPath = (NSString *)beforeBlobPathObj;
            id bboObj = bd[@"before_blob_offset"];
            if (bboObj && ![bboObj isKindOfClass:[NSNull class]] && !parse_json_uint(bboObj, &beforeBlobOff, YES)) {
                *outErr = [NSString stringWithFormat:@"invalid 'before_blob_offset' in %@", label];
                return NO;
            }
            if (!parse_json_uint(bd[@"before_blob_length"], &beforeBlobLen, YES)) {
                *outErr = [NSString stringWithFormat:@"%@ with 'before_blob_path' requires non-negative integer 'before_blob_length'", label];
                return NO;
            }
            if (beforeBlobLen > device.maxBufferLength) {
                *outErr = [NSString stringWithFormat:@"%@ before_blob_length (%lu) exceeds device maxBufferLength (%lu)",
                           label, (unsigned long)beforeBlobLen, (unsigned long)device.maxBufferLength];
                return NO;
            }
            hasBeforeBlob = YES;
        }
    }

    NSData *beforeData = nil;
    if (!hasBeforeBlob) {
        if ([bd[@"before_file"] isKindOfClass:[NSString class]] && [(NSString *)bd[@"before_file"] length] > 0) {
            NSString *bFileStr = (NSString *)bd[@"before_file"];
            beforeData = read_regular_file_bounded(bFileStr, (uint64_t)device.maxBufferLength, outErr);
            if (!beforeData) return NO;
        } else if ([bd[@"before_b64"] isKindOfClass:[NSString class]] && [(NSString *)bd[@"before_b64"] length] > 0) {
            beforeData = decode_base64_strict((NSString *)bd[@"before_b64"]);
            if (!beforeData) {
                *outErr = [NSString stringWithFormat:@"invalid before_b64 in %@", label];
                return NO;
            }
        }
    }

    BOOL explicitZero = respectExplicitZeroLen && hasReqLen && reqLen == 0;
    if (explicitZero) {
        hasBlob = NO;
        blobLen = 0;
        initData = nil;
    }
    NSUInteger initLen = hasBlob ? blobLen : (initData ? initData.length : 0);
    BOOL hasInit = hasBlob || (initData != nil);
    NSUInteger outLen = explicitZero ? 0 : ((reqLen > 0) ? reqLen : (hasInit ? initLen : defaultLen));
    NSUInteger needLen = 0;
    if (__builtin_add_overflow(offset, outLen, &needLen)) {
        *outErr = [NSString stringWithFormat:@"%@ offset + length overflows", label];
        return NO;
    }
    if (hasInit) {
        NSUInteger initEnd = 0;
        if (__builtin_add_overflow(offset, initLen, &initEnd)) {
            *outErr = [NSString stringWithFormat:@"%@ offset + init data length overflows", label];
            return NO;
        }
        if (initEnd > needLen) needLen = initEnd;
    }
    if (reqAllocLen > needLen) needLen = reqAllocLen;
    NSUInteger allocLen = (needLen == 0) ? minTail : needLen;
    if (allocLen <= offset && __builtin_add_overflow(offset, minTail, &allocLen)) {
        *outErr = [NSString stringWithFormat:@"%@ offset overflows", label];
        return NO;
    }
    if (allocLen > device.maxBufferLength) {
        *outErr = [NSString stringWithFormat:@"%@ size (%lu) exceeds device maxBufferLength (%lu)",
                   label, (unsigned long)allocLen, (unsigned long)device.maxBufferLength];
        return NO;
    }
    id<MTLBuffer> buf = [device newBufferWithLength:allocLen options:MTLResourceStorageModeShared];
    if (!buf) {
        *outErr = [NSString stringWithFormat:@"failed to allocate %@ (%lu bytes)",
                   label, (unsigned long)allocLen];
        return NO;
    }
    if (allocLen > 0 && !buf.contents) {
        *outErr = [NSString stringWithFormat:@"%@ contents is NULL", label];
        return NO;
    }
    if (allocLen > 0) {
        uint8_t *dst = (uint8_t *)buf.contents;
        NSUInteger nBefore = 0;
        if (hasBeforeBlob) {
            nBefore = (offset > 0) ? (beforeBlobLen < offset ? beforeBlobLen : offset) : 0;
            if (!pread_regular_file_slice(beforeBlobPath, (uint64_t)beforeBlobOff, (uint64_t)beforeBlobLen,
                                          dst, nBefore, outErr)) {
                return NO;
            }
        } else if (beforeData && beforeData.length > 0 && offset > 0) {
            nBefore = beforeData.length < offset ? beforeData.length : offset;
            memcpy(dst, beforeData.bytes, nBefore);
        }
        if (offset > nBefore) {
            memset(dst + nBefore, 0, offset - nBefore);
        }
        if (hasBlob) {
            if (!pread_regular_file_slice(blobPath, (uint64_t)blobOff, (uint64_t)blobLen,
                                          dst + offset, blobLen, outErr)) {
                return NO;
            }
        } else if (initData && initData.length > 0) {
            memcpy(dst + offset, initData.bytes, initData.length);
        }
        NSUInteger tailOff = offset + initLen;
        if (allocLen > tailOff) {
            memset(dst + tailOff, 0, allocLen - tailOff);
        }
    } else {
        if (hasBeforeBlob && !pread_regular_file_slice(beforeBlobPath, (uint64_t)beforeBlobOff,
                                                       (uint64_t)beforeBlobLen, NULL, 0, outErr)) {
            return NO;
        }
        if (hasBlob && !pread_regular_file_slice(blobPath, (uint64_t)blobOff,
                                                 (uint64_t)blobLen, NULL, 0, outErr)) {
            return NO;
        }
    }
    *outBuf = buf;
    if (outOffset) *outOffset = offset;
    if (outLenOut) *outLenOut = outLen;
    if (outAllocLen) *outAllocLen = allocLen;
    if (outDumpPath) {
        *outDumpPath = [bd[@"dump_path"] isKindOfClass:[NSString class]] ? (NSString *)bd[@"dump_path"] : @"";
    }
    return YES;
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
        NSUInteger idx = 0;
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
        id<MTLBuffer> buf = nil;
        NSUInteger offset = 0, outLen = 0, allocLen = 0;
        NSString *dumpPath = @"";
        NSString *label = [NSString stringWithFormat:@"buffer %lu", (unsigned long)idx];
        if (!allocate_buffer_from_dict(device, bd, label, defaultLen, minTail, NO,
                                       &buf, &offset, &outLen, &allocLen, &dumpPath, outErr)) {
            return NO;
        }
        NSMutableDictionary *rec = [@{
            @"index": @(idx),
            @"offset": @(offset),
            @"out_len": @(outLen),
            @"alloc_len": @(allocLen),
            @"buffer": buf,
            @"dump_path": dumpPath ?: @"",
        } mutableCopy];
        [outBuffers addObject:rec];
    }
    return YES;
}

static const MTLResourceUsage kAirleanResourceUsageSample = (MTLResourceUsage)(1UL << 2);
static const MTLPixelFormat kAirleanPixelFormatDepth24Stencil8 = (MTLPixelFormat)255;
static const MTLPixelFormat kAirleanPixelFormatX24Stencil8 = (MTLPixelFormat)262;

static BOOL parse_resource_usage_value(id obj, MTLResourceUsage *outUsage, NSString **outErr) {
    if (!obj || [obj isKindOfClass:[NSNull class]]) {
        *outUsage = MTLResourceUsageRead | MTLResourceUsageWrite;
        return YES;
    }
    NSUInteger num = 0;
    if (parse_json_uint(obj, &num, YES)) {
        MTLResourceUsage u = (MTLResourceUsage)(num & (MTLResourceUsageRead | MTLResourceUsageWrite | kAirleanResourceUsageSample));
        *outUsage = (u == 0) ? (MTLResourceUsageRead | MTLResourceUsageWrite) : u;
        return YES;
    }
    if ([obj isKindOfClass:[NSString class]]) {
        NSString *s = [[(NSString *)obj stringByTrimmingCharactersInSet:
                        [NSCharacterSet whitespaceAndNewlineCharacterSet]] lowercaseString];
        if ([s isEqualToString:@"read"] || [s isEqualToString:@"r"]) { *outUsage = MTLResourceUsageRead; return YES; }
        if ([s isEqualToString:@"write"] || [s isEqualToString:@"w"]) { *outUsage = MTLResourceUsageWrite; return YES; }
        if ([s isEqualToString:@"read_write"] || [s isEqualToString:@"rw"] || [s isEqualToString:@"readwrite"]) {
            *outUsage = MTLResourceUsageRead | MTLResourceUsageWrite; return YES;
        }
        if ([s isEqualToString:@"sample"]) { *outUsage = MTLResourceUsageRead | kAirleanResourceUsageSample; return YES; }
        *outErr = [NSString stringWithFormat:@"invalid resource usage '%@'", obj];
        return NO;
    }
    *outErr = @"resource 'usage' must be an integer bitmask or string";
    return NO;
}

static BOOL parse_bound_resources(id<MTLDevice> device, id resObj,
                                  NSMutableArray<NSDictionary *> *outResources, NSString **outErr) {
    if (!resObj || [resObj isKindOfClass:[NSNull class]]) return YES;
    if (![resObj isKindOfClass:[NSArray class]]) {
        *outErr = @"'resources' must be a JSON array";
        return NO;
    }
    NSMutableSet<NSNumber *> *seenIds = [NSMutableSet set];
    for (id item in (NSArray *)resObj) {
        if (![item isKindOfClass:[NSDictionary class]]) {
            *outErr = @"resources entry must be a JSON object";
            return NO;
        }
        NSDictionary *rd = (NSDictionary *)item;
        NSUInteger rid = 0;
        id idObj = rd[@"id"];
        if (!idObj || [idObj isKindOfClass:[NSNull class]]) idObj = rd[@"index"];
        if (!parse_json_uint(idObj, &rid, YES)) {
            *outErr = @"resources entry requires integer 'id'";
            return NO;
        }
        if ([seenIds containsObject:@(rid)]) {
            *outErr = [NSString stringWithFormat:@"duplicate resource id %lu", (unsigned long)rid];
            return NO;
        }
        [seenIds addObject:@(rid)];
        MTLResourceUsage usage = MTLResourceUsageRead | MTLResourceUsageWrite;
        if (!parse_resource_usage_value(rd[@"usage"], &usage, outErr)) return NO;

        id<MTLBuffer> buf = nil;
        NSUInteger offset = 0, outLen = 0, allocLen = 0;
        NSString *dumpPath = @"";
        NSString *label = [NSString stringWithFormat:@"resource %lu", (unsigned long)rid];
        if (!allocate_buffer_from_dict(device, rd, label, 0, 1, NO,
                                       &buf, &offset, &outLen, &allocLen, &dumpPath, outErr)) {
            return NO;
        }
        [outResources addObject:[@{
            @"id": @(rid),
            @"offset": @(offset),
            @"out_len": @(outLen),
            @"alloc_len": @(allocLen),
            @"usage": @((NSUInteger)usage),
            @"buffer": buf,
            @"dump_path": dumpPath ?: @"",
        } mutableCopy]];
    }
    return YES;
}

static BOOL parse_pixel_format_value(id obj, MTLPixelFormat defaultFmt, MTLPixelFormat *outFmt) {
    if (!obj || [obj isKindOfClass:[NSNull class]]) {
        *outFmt = defaultFmt;
        return YES;
    }
    NSUInteger num = 0;
    if (parse_json_uint(obj, &num, YES)) {
        *outFmt = (MTLPixelFormat)num;
        return YES;
    }
    if ([obj isKindOfClass:[NSString class]]) {
        NSString *s = [[(NSString *)obj stringByTrimmingCharactersInSet:
                        [NSCharacterSet whitespaceAndNewlineCharacterSet]] lowercaseString];
        if ([s isEqualToString:@"bgra8unorm"]) { *outFmt = MTLPixelFormatBGRA8Unorm; return YES; }
        if ([s isEqualToString:@"bgra8unorm_srgb"]) { *outFmt = MTLPixelFormatBGRA8Unorm_sRGB; return YES; }
        if ([s isEqualToString:@"rgba8unorm"]) { *outFmt = MTLPixelFormatRGBA8Unorm; return YES; }
        if ([s isEqualToString:@"rgba8unorm_srgb"]) { *outFmt = MTLPixelFormatRGBA8Unorm_sRGB; return YES; }
        if ([s isEqualToString:@"rgba16float"]) { *outFmt = MTLPixelFormatRGBA16Float; return YES; }
        if ([s isEqualToString:@"rgba32float"]) { *outFmt = MTLPixelFormatRGBA32Float; return YES; }
        if ([s isEqualToString:@"rgba32uint"]) { *outFmt = MTLPixelFormatRGBA32Uint; return YES; }
        if ([s isEqualToString:@"r8unorm"]) { *outFmt = MTLPixelFormatR8Unorm; return YES; }
        if ([s isEqualToString:@"r16float"]) { *outFmt = MTLPixelFormatR16Float; return YES; }
        if ([s isEqualToString:@"r32float"]) { *outFmt = MTLPixelFormatR32Float; return YES; }
        if ([s isEqualToString:@"r32uint"]) { *outFmt = MTLPixelFormatR32Uint; return YES; }
        if ([s isEqualToString:@"r32sint"]) { *outFmt = MTLPixelFormatR32Sint; return YES; }
        if ([s isEqualToString:@"rg32float"]) { *outFmt = MTLPixelFormatRG32Float; return YES; }
        if ([s isEqualToString:@"depth16unorm"]) { *outFmt = MTLPixelFormatDepth16Unorm; return YES; }
        if ([s isEqualToString:@"depth32float"]) { *outFmt = MTLPixelFormatDepth32Float; return YES; }
        if ([s isEqualToString:@"stencil8"]) { *outFmt = MTLPixelFormatStencil8; return YES; }
        if ([s isEqualToString:@"depth24unorm_stencil8"]) { *outFmt = kAirleanPixelFormatDepth24Stencil8; return YES; }
        if ([s isEqualToString:@"depth32float_stencil8"]) { *outFmt = MTLPixelFormatDepth32Float_Stencil8; return YES; }
        return NO;
    }
    return NO;
}

static BOOL is_depth_or_stencil_format(MTLPixelFormat fmt) {
    return fmt == MTLPixelFormatDepth16Unorm ||
           fmt == MTLPixelFormatDepth32Float ||
           fmt == MTLPixelFormatStencil8 ||
           fmt == kAirleanPixelFormatDepth24Stencil8 ||
           fmt == MTLPixelFormatDepth32Float_Stencil8 ||
           fmt == MTLPixelFormatX32_Stencil8 ||
           fmt == kAirleanPixelFormatX24Stencil8;
}

static NSUInteger pixel_format_bytes_per_pixel(MTLPixelFormat fmt) {
    switch (fmt) {
        case MTLPixelFormatA8Unorm:
        case MTLPixelFormatR8Unorm:
        case MTLPixelFormatR8Snorm:
        case MTLPixelFormatR8Uint:
        case MTLPixelFormatR8Sint:
        case MTLPixelFormatStencil8:
            return 1;
        case MTLPixelFormatR16Unorm:
        case MTLPixelFormatR16Snorm:
        case MTLPixelFormatR16Uint:
        case MTLPixelFormatR16Sint:
        case MTLPixelFormatR16Float:
        case MTLPixelFormatRG8Unorm:
        case MTLPixelFormatRG8Snorm:
        case MTLPixelFormatRG8Uint:
        case MTLPixelFormatRG8Sint:
        case MTLPixelFormatDepth16Unorm:
            return 2;
        case MTLPixelFormatR32Uint:
        case MTLPixelFormatR32Sint:
        case MTLPixelFormatR32Float:
        case MTLPixelFormatRG16Unorm:
        case MTLPixelFormatRG16Snorm:
        case MTLPixelFormatRG16Uint:
        case MTLPixelFormatRG16Sint:
        case MTLPixelFormatRG16Float:
        case MTLPixelFormatRGBA8Unorm:
        case MTLPixelFormatRGBA8Unorm_sRGB:
        case MTLPixelFormatRGBA8Snorm:
        case MTLPixelFormatRGBA8Uint:
        case MTLPixelFormatRGBA8Sint:
        case MTLPixelFormatBGRA8Unorm:
        case MTLPixelFormatBGRA8Unorm_sRGB:
        case MTLPixelFormatRGB10A2Unorm:
        case MTLPixelFormatRGB10A2Uint:
        case MTLPixelFormatRG11B10Float:
        case MTLPixelFormatRGB9E5Float:
        case MTLPixelFormatDepth32Float:
        case kAirleanPixelFormatDepth24Stencil8:
            return 4;
        case MTLPixelFormatRG32Uint:
        case MTLPixelFormatRG32Sint:
        case MTLPixelFormatRG32Float:
        case MTLPixelFormatRGBA16Unorm:
        case MTLPixelFormatRGBA16Snorm:
        case MTLPixelFormatRGBA16Uint:
        case MTLPixelFormatRGBA16Sint:
        case MTLPixelFormatRGBA16Float:
        case MTLPixelFormatDepth32Float_Stencil8:
            return 8;
        case MTLPixelFormatRGBA32Uint:
        case MTLPixelFormatRGBA32Sint:
        case MTLPixelFormatRGBA32Float:
            return 16;
        default:
            return 0;
    }
}

static BOOL parse_texture_type_value(id obj, MTLTextureType *outType) {
    if (!obj || [obj isKindOfClass:[NSNull class]]) {
        *outType = MTLTextureType2D;
        return YES;
    }
    NSUInteger num = 0;
    if (parse_json_uint(obj, &num, YES) && num <= (NSUInteger)MTLTextureTypeTextureBuffer) {
        *outType = (MTLTextureType)num;
        return YES;
    }
    if ([obj isKindOfClass:[NSString class]]) {
        NSString *s = [[(NSString *)obj stringByTrimmingCharactersInSet:
                        [NSCharacterSet whitespaceAndNewlineCharacterSet]] lowercaseString];
        if ([s isEqualToString:@"1d"]) { *outType = MTLTextureType1D; return YES; }
        if ([s isEqualToString:@"1d_array"]) { *outType = MTLTextureType1DArray; return YES; }
        if ([s isEqualToString:@"2d"]) { *outType = MTLTextureType2D; return YES; }
        if ([s isEqualToString:@"2d_array"]) { *outType = MTLTextureType2DArray; return YES; }
        if ([s isEqualToString:@"cube"]) { *outType = MTLTextureTypeCube; return YES; }
        if ([s isEqualToString:@"cube_array"]) { *outType = MTLTextureTypeCubeArray; return YES; }
        if ([s isEqualToString:@"3d"]) { *outType = MTLTextureType3D; return YES; }
        if ([s isEqualToString:@"texture_buffer"] || [s isEqualToString:@"buffer"]) {
            *outType = MTLTextureTypeTextureBuffer; return YES;
        }
        return NO;
    }
    return NO;
}

static BOOL parse_bound_textures(id<MTLDevice> device, id texObj,
                                 NSArray<NSDictionary *> *boundBuffers,
                                 NSArray<NSDictionary *> *boundResources,
                                 NSMutableArray<NSDictionary *> *outTextures,
                                 NSString **outErr) {
    if (!texObj || [texObj isKindOfClass:[NSNull class]]) return YES;
    if (![texObj isKindOfClass:[NSArray class]]) {
        *outErr = @"'textures' must be a JSON array";
        return NO;
    }
    NSMutableSet<NSNumber *> *seenIds = [NSMutableSet set];
    for (id item in (NSArray *)texObj) {
        if (![item isKindOfClass:[NSDictionary class]]) {
            *outErr = @"textures entry must be a JSON object";
            return NO;
        }
        NSDictionary *td = (NSDictionary *)item;
        NSUInteger tid = 0;
        BOOL hasExplicitBindIndex = NO;
        NSUInteger bindIndex = 0;
        if (td[@"index"] && ![td[@"index"] isKindOfClass:[NSNull class]]) {
            if (!parse_json_uint(td[@"index"], &bindIndex, YES) || bindIndex >= kMaxMetalComputeBuffers) {
                *outErr = @"textures entry 'index' must be in 0..30";
                return NO;
            }
            hasExplicitBindIndex = YES;
        }
        id idObj = td[@"id"];
        if (idObj && ![idObj isKindOfClass:[NSNull class]]) {
            if (!parse_json_uint(idObj, &tid, YES)) {
                *outErr = @"textures entry 'id' must be a non-negative integer";
                return NO;
            }
        } else if (hasExplicitBindIndex) {
            tid = bindIndex;
        } else {
            *outErr = @"textures entry requires integer 'id' or 'index'";
            return NO;
        }
        if ([seenIds containsObject:@(tid)]) {
            *outErr = [NSString stringWithFormat:@"duplicate texture id %lu", (unsigned long)tid];
            return NO;
        }
        [seenIds addObject:@(tid)];

        MTLTextureType ttype = MTLTextureType2D;
        id typeObj = td[@"type"] ?: td[@"texture_type"];
        if (!parse_texture_type_value(typeObj, &ttype)) {
            *outErr = [NSString stringWithFormat:@"invalid texture type in texture %lu", (unsigned long)tid];
            return NO;
        }
        MTLPixelFormat pfmt = MTLPixelFormatRGBA8Unorm;
        if (!parse_pixel_format_value(td[@"pixel_format"], MTLPixelFormatRGBA8Unorm, &pfmt) ||
            pfmt == MTLPixelFormatInvalid) {
            *outErr = [NSString stringWithFormat:@"invalid pixel_format in texture %lu", (unsigned long)tid];
            return NO;
        }
        NSUInteger w = 16, h = (ttype == MTLTextureType1D || ttype == MTLTextureType1DArray || ttype == MTLTextureTypeTextureBuffer) ? 1 : 16, d = 1;
        NSUInteger mips = 1, arrLen = 1;
        if (td[@"width"] && ![td[@"width"] isKindOfClass:[NSNull class]]) {
            if (!parse_json_uint(td[@"width"], &w, NO)) { *outErr = @"invalid texture width"; return NO; }
        }
        if (td[@"height"] && ![td[@"height"] isKindOfClass:[NSNull class]]) {
            if (!parse_json_uint(td[@"height"], &h, NO)) { *outErr = @"invalid texture height"; return NO; }
        }
        if (td[@"depth"] && ![td[@"depth"] isKindOfClass:[NSNull class]]) {
            if (!parse_json_uint(td[@"depth"], &d, NO)) { *outErr = @"invalid texture depth"; return NO; }
        }
        if (td[@"mipmap_levels"] && ![td[@"mipmap_levels"] isKindOfClass:[NSNull class]]) {
            if (!parse_json_uint(td[@"mipmap_levels"], &mips, NO)) { *outErr = @"invalid texture mipmap_levels"; return NO; }
        }
        if (td[@"array_length"] && ![td[@"array_length"] isKindOfClass:[NSNull class]]) {
            if (!parse_json_uint(td[@"array_length"], &arrLen, NO)) { *outErr = @"invalid texture array_length"; return NO; }
        }
        if (w > kMaxTextureDim) w = kMaxTextureDim;
        if (h > kMaxTextureDim) h = kMaxTextureDim;
        if (d > kMaxTextureDepth) d = kMaxTextureDepth;
        if (ttype == MTLTextureType1D || ttype == MTLTextureType1DArray || ttype == MTLTextureTypeTextureBuffer) {
            h = 1; d = 1;
        } else if (ttype == MTLTextureTypeCube || ttype == MTLTextureTypeCubeArray) {
            if (h != w) h = w;
            d = 1;
        } else if (ttype != MTLTextureType3D) {
            d = 1;
        }
        if (ttype != MTLTextureType1DArray && ttype != MTLTextureType2DArray && ttype != MTLTextureTypeCubeArray) {
            arrLen = 1;
        } else if (arrLen > 64) {
            arrLen = 64;
        }
        NSUInteger maxDim = (w > h) ? w : h;
        if (d > maxDim) maxDim = d;
        NSUInteger maxMips = 1;
        while ((maxDim >> maxMips) > 0) maxMips++;
        if (mips > maxMips) mips = maxMips;
        if (ttype == MTLTextureTypeTextureBuffer) mips = 1;

        MTLTextureDescriptor *desc = [[MTLTextureDescriptor alloc] init];
        desc.textureType = ttype;
        desc.pixelFormat = pfmt;
        desc.width = w;
        desc.height = h;
        desc.depth = d;
        desc.mipmapLevelCount = mips;
        desc.arrayLength = arrLen;
        desc.storageMode = is_depth_or_stencil_format(pfmt) ? MTLStorageModePrivate : MTLStorageModeShared;

        NSUInteger rawTexUsage = 0;
        if (td[@"usage"] && ![td[@"usage"] isKindOfClass:[NSNull class]] && parse_json_uint(td[@"usage"], &rawTexUsage, YES) && rawTexUsage > 0) {
            desc.usage = (MTLTextureUsage)rawTexUsage;
        } else {
            desc.usage = is_depth_or_stencil_format(pfmt)
                ? MTLTextureUsageShaderRead
                : (MTLTextureUsageShaderRead | MTLTextureUsageShaderWrite);
        }

        MTLResourceUsage resUsage = MTLResourceUsageRead | kAirleanResourceUsageSample;
        if (td[@"resource_usage"] && ![td[@"resource_usage"] isKindOfClass:[NSNull class]]) {
            if (!parse_resource_usage_value(td[@"resource_usage"], &resUsage, outErr)) return NO;
        }

        id<MTLTexture> tex = nil;
        BOOL isBufferBacked = NO;
        id backingIdObj = td[@"buffer_id"] ?: td[@"buffer_index"];
        if (backingIdObj && ![backingIdObj isKindOfClass:[NSNull class]]) {
            NSString *bufKind = nil;
            id bkObj = td[@"buffer_kind"];
            if (bkObj && ![bkObj isKindOfClass:[NSNull class]]) {
                if (![bkObj isKindOfClass:[NSString class]]) {
                    *outErr = [NSString stringWithFormat:@"texture %lu 'buffer_kind' must be a string", (unsigned long)tid];
                    return NO;
                }
                bufKind = (NSString *)bkObj;
                if (![bufKind isEqualToString:@"buffer"] && ![bufKind isEqualToString:@"resource"]) {
                    *outErr = [NSString stringWithFormat:@"texture %lu invalid 'buffer_kind' '%@'", (unsigned long)tid, bufKind];
                    return NO;
                }
            }
            NSUInteger bid = 0;
            if (parse_json_uint(backingIdObj, &bid, YES)) {
                id<MTLBuffer> backingBuf = nil;
                if ([bufKind isEqualToString:@"buffer"]) {
                    for (NSDictionary *be in boundBuffers) {
                        if ([be[@"index"] unsignedIntegerValue] == bid) { backingBuf = be[@"buffer"]; break; }
                    }
                } else if ([bufKind isEqualToString:@"resource"]) {
                    for (NSDictionary *re in boundResources) {
                        if ([re[@"id"] unsignedIntegerValue] == bid) { backingBuf = re[@"buffer"]; break; }
                    }
                } else {
                    for (NSDictionary *re in boundResources) {
                        if ([re[@"id"] unsignedIntegerValue] == bid) { backingBuf = re[@"buffer"]; break; }
                    }
                    if (!backingBuf) {
                        for (NSDictionary *be in boundBuffers) {
                            if ([be[@"index"] unsignedIntegerValue] == bid) { backingBuf = be[@"buffer"]; break; }
                        }
                    }
                }
                NSUInteger bpp = pixel_format_bytes_per_pixel(pfmt);
                if (backingBuf && bpp > 0 && desc.storageMode == MTLStorageModeShared &&
                    (ttype == MTLTextureType2D || ttype == MTLTextureTypeTextureBuffer) && mips == 1) {
                    NSUInteger align = [device minimumLinearTextureAlignmentForPixelFormat:pfmt];
                    if (align == 0) align = 16;
                    NSUInteger rawBpr = w * bpp;
                    NSUInteger bpr = ((rawBpr + align - 1) / align) * align;
                    NSUInteger need = bpr * h;
                    if (need <= backingBuf.length) {
                        @try {
                            tex = [backingBuf newTextureWithDescriptor:desc offset:0 bytesPerRow:bpr];
                        } @catch (NSException *ex) {
                            (void)ex;
                            tex = nil;
                        }
                        if (tex) isBufferBacked = YES;
                    }
                }
            }
        }
        if (!tex) {
            @try {
                tex = [device newTextureWithDescriptor:desc];
            } @catch (NSException *ex) {
                (void)ex;
                tex = nil;
            }
            if (!tex && (desc.usage & MTLTextureUsageShaderWrite)) {
                desc.usage = MTLTextureUsageShaderRead;
                @try {
                    tex = [device newTextureWithDescriptor:desc];
                } @catch (NSException *ex) {
                    (void)ex;
                    tex = nil;
                }
            }
        }
        if (!tex) {
            *outErr = [NSString stringWithFormat:@"failed to allocate texture %lu (format=%lu, %lux%lu)",
                       (unsigned long)tid, (unsigned long)pfmt, (unsigned long)w, (unsigned long)h];
            return NO;
        }

        // Optional initial pixel data upload for 1D/2D shared textures.
        NSData *texData = nil;
        if ([td[@"file"] isKindOfClass:[NSString class]] && [(NSString *)td[@"file"] length] > 0) {
            texData = read_regular_file_bounded((NSString *)td[@"file"], (uint64_t)device.maxBufferLength, outErr);
            if (!texData) return NO;
        } else if ([td[@"data_b64"] isKindOfClass:[NSString class]] && [(NSString *)td[@"data_b64"] length] > 0) {
            texData = decode_base64_strict((NSString *)td[@"data_b64"]);
            if (!texData) {
                *outErr = [NSString stringWithFormat:@"invalid base64 in texture %lu", (unsigned long)tid];
                return NO;
            }
        }
        NSData *uploadedInitData = nil;
        NSUInteger uploadedInitBpr = 0;
        if (texData && texData.length > 0 && desc.storageMode == MTLStorageModeShared &&
            (ttype == MTLTextureType2D || ttype == MTLTextureType1D)) {
            NSUInteger bpp = pixel_format_bytes_per_pixel(pfmt);
            NSUInteger bpr = 0, totalBytes = 0;
            if (bpp > 0 && !__builtin_mul_overflow(w, bpp, &bpr) &&
                !__builtin_mul_overflow(bpr, h, &totalBytes) &&
                texData.length >= totalBytes) {
                MTLRegion region = (ttype == MTLTextureType1D) ? MTLRegionMake1D(0, w) : MTLRegionMake2D(0, 0, w, h);
                NSUInteger rowStride = (ttype == MTLTextureType1D ? 0 : bpr);
                [tex replaceRegion:region mipmapLevel:0 withBytes:texData.bytes bytesPerRow:rowStride];
                uploadedInitData = texData;
                uploadedInitBpr = rowStride;
            }
        }

        NSMutableDictionary *trec = [@{
            @"id": @(tid),
            @"texture": tex,
            @"resource_usage": @((NSUInteger)resUsage),
            @"has_bind_index": @(hasExplicitBindIndex),
            @"bind_index": @(bindIndex),
            @"is_buffer_backed": @(isBufferBacked),
        } mutableCopy];
        if (uploadedInitData) {
            trec[@"init_data"] = uploadedInitData;
            trec[@"init_bpr"] = @(uploadedInitBpr);
        }
        [outTextures addObject:trec];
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

static BOOL write_u64_to_holder(NSString *label, NSString *holderKind, NSUInteger idx, NSUInteger off,
                                uint64_t val,
                                NSArray<NSDictionary *> *boundBuffers,
                                NSMutableArray<NSMutableDictionary *> *boundBytes,
                                NSArray<NSDictionary *> *boundResources,
                                NSString **outErr) {
    if ([holderKind isEqualToString:@"bytes"]) {
        for (NSMutableDictionary *by in boundBytes) {
            if ([by[@"index"] unsignedIntegerValue] == idx) {
                NSData *orig = by[@"data"];
                if (off > orig.length || 8 > orig.length - off) {
                    *outErr = [NSString stringWithFormat:@"%@ bytes_args %lu offset %lu out of range",
                               label, (unsigned long)idx, (unsigned long)off];
                    return NO;
                }
                NSMutableData *mut = [orig mutableCopy];
                memcpy((uint8_t *)mut.mutableBytes + off, &val, sizeof(val));
                by[@"data"] = mut;
                return YES;
            }
        }
        *outErr = [NSString stringWithFormat:@"%@ bytes_args %lu not bound", label, (unsigned long)idx];
        return NO;
    } else if ([holderKind isEqualToString:@"buffer"]) {
        for (NSDictionary *be in boundBuffers) {
            if ([be[@"index"] unsignedIntegerValue] == idx) {
                id<MTLBuffer> hbuf = be[@"buffer"];
                NSUInteger boff = [be[@"offset"] unsignedIntegerValue];
                NSUInteger writeOff = 0;
                if (__builtin_add_overflow(boff, off, &writeOff) ||
                    writeOff > hbuf.length || 8 > hbuf.length - writeOff) {
                    *outErr = [NSString stringWithFormat:@"%@ buffer %lu offset %lu out of range",
                               label, (unsigned long)idx, (unsigned long)off];
                    return NO;
                }
                if (!hbuf.contents) {
                    *outErr = [NSString stringWithFormat:@"%@ buffer %lu contents is NULL",
                               label, (unsigned long)idx];
                    return NO;
                }
                memcpy((uint8_t *)hbuf.contents + writeOff, &val, sizeof(val));
                return YES;
            }
        }
        *outErr = [NSString stringWithFormat:@"%@ buffer %lu not bound", label, (unsigned long)idx];
        return NO;
    } else if ([holderKind isEqualToString:@"resource"]) {
        for (NSDictionary *re in boundResources) {
            if ([re[@"id"] unsignedIntegerValue] == idx) {
                id<MTLBuffer> hbuf = re[@"buffer"];
                NSUInteger boff = [re[@"offset"] unsignedIntegerValue];
                NSUInteger writeOff = 0;
                if (__builtin_add_overflow(boff, off, &writeOff) ||
                    writeOff > hbuf.length || 8 > hbuf.length - writeOff) {
                    *outErr = [NSString stringWithFormat:@"%@ resource %lu offset %lu out of range",
                               label, (unsigned long)idx, (unsigned long)off];
                    return NO;
                }
                if (!hbuf.contents) {
                    *outErr = [NSString stringWithFormat:@"%@ resource %lu contents is NULL",
                               label, (unsigned long)idx];
                    return NO;
                }
                memcpy((uint8_t *)hbuf.contents + writeOff, &val, sizeof(val));
                return YES;
            }
        }
        *outErr = [NSString stringWithFormat:@"%@ resource %lu not found", label, (unsigned long)idx];
        return NO;
    }
    *outErr = [NSString stringWithFormat:@"invalid %@ holder_kind '%@'", label, holderKind];
    return NO;
}

static BOOL apply_pointer_fixups(id fixupsObj, NSArray<NSDictionary *> *boundBuffers,
                                 NSMutableArray<NSMutableDictionary *> *boundBytes,
                                 NSArray<NSDictionary *> *boundResources, NSString **outErr) {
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
        id idxObj = ([holderKind isEqualToString:@"resource"] && fd[@"id"] && ![fd[@"id"] isKindOfClass:[NSNull class]])
            ? fd[@"id"] : fd[@"index"];
        NSUInteger idx = 0, off = 0, targetKey = 0, targetOff = 0;
        if (!parse_json_uint(idxObj, &idx, YES) || !parse_json_uint(fd[@"offset"], &off, YES)) {
            *outErr = @"pointer_fixups entry requires integer index/id and offset";
            return NO;
        }
        BOOL hasTargetId = (fd[@"target_id"] && ![fd[@"target_id"] isKindOfClass:[NSNull class]]);
        BOOL hasTargetIdx = (fd[@"target_index"] && ![fd[@"target_index"] isKindOfClass:[NSNull class]]);
        if (hasTargetId) {
            if (!parse_json_uint(fd[@"target_id"], &targetKey, YES)) {
                *outErr = @"pointer_fixups 'target_id' must be a non-negative integer";
                return NO;
            }
        } else if (hasTargetIdx) {
            if (!parse_json_uint(fd[@"target_index"], &targetKey, YES)) {
                *outErr = @"pointer_fixups 'target_index' must be a non-negative integer";
                return NO;
            }
        } else {
            *outErr = @"pointer_fixups entry requires integer 'target_index' or 'target_id'";
            return NO;
        }
        if (fd[@"target_offset"] && ![fd[@"target_offset"] isKindOfClass:[NSNull class]]) {
            if (!parse_json_uint(fd[@"target_offset"], &targetOff, YES)) {
                *outErr = @"pointer_fixups 'target_offset' must be a non-negative integer";
                return NO;
            }
        }
        NSString *targetKind = nil;
        if (fd[@"target_kind"] && ![fd[@"target_kind"] isKindOfClass:[NSNull class]]) {
            if (![fd[@"target_kind"] isKindOfClass:[NSString class]]) {
                *outErr = @"pointer_fixups 'target_kind' must be a string";
                return NO;
            }
            targetKind = (NSString *)fd[@"target_kind"];
        }

        id<MTLBuffer> targetBuf = nil;
        if ([targetKind isEqualToString:@"resource"]) {
            for (NSDictionary *re in boundResources) {
                if ([re[@"id"] unsignedIntegerValue] == targetKey) { targetBuf = re[@"buffer"]; break; }
            }
        } else if ([targetKind isEqualToString:@"buffer"]) {
            for (NSDictionary *be in boundBuffers) {
                if ([be[@"index"] unsignedIntegerValue] == targetKey) { targetBuf = be[@"buffer"]; break; }
            }
        } else if (hasTargetId) {
            for (NSDictionary *re in boundResources) {
                if ([re[@"id"] unsignedIntegerValue] == targetKey) { targetBuf = re[@"buffer"]; break; }
            }
            if (!targetBuf) {
                for (NSDictionary *be in boundBuffers) {
                    if ([be[@"index"] unsignedIntegerValue] == targetKey) { targetBuf = be[@"buffer"]; break; }
                }
            }
        } else {
            for (NSDictionary *be in boundBuffers) {
                if ([be[@"index"] unsignedIntegerValue] == targetKey) { targetBuf = be[@"buffer"]; break; }
            }
            if (!targetBuf) {
                for (NSDictionary *re in boundResources) {
                    if ([re[@"id"] unsignedIntegerValue] == targetKey) { targetBuf = re[@"buffer"]; break; }
                }
            }
        }
        if (!targetBuf || targetOff > targetBuf.length) {
            *outErr = [NSString stringWithFormat:@"pointer_fixups target %lu offset %lu out of range",
                       (unsigned long)targetKey, (unsigned long)targetOff];
            return NO;
        }
        uint64_t addr = (uint64_t)targetBuf.gpuAddress + (uint64_t)targetOff;
        if (!write_u64_to_holder(@"pointer_fixups", holderKind, idx, off, addr,
                                 boundBuffers, boundBytes, boundResources, outErr)) {
            return NO;
        }
    }
    return YES;
}

static BOOL apply_texture_fixups(id fixupsObj, NSArray<NSDictionary *> *boundBuffers,
                                 NSMutableArray<NSMutableDictionary *> *boundBytes,
                                 NSArray<NSDictionary *> *boundResources,
                                 NSArray<NSDictionary *> *boundTextures, NSString **outErr) {
    if (!fixupsObj || [fixupsObj isKindOfClass:[NSNull class]]) return YES;
    if (![fixupsObj isKindOfClass:[NSArray class]]) {
        *outErr = @"'texture_fixups' must be a JSON array";
        return NO;
    }
    for (id item in (NSArray *)fixupsObj) {
        if (![item isKindOfClass:[NSDictionary class]]) {
            *outErr = @"texture_fixups entry must be a JSON object";
            return NO;
        }
        NSDictionary *fd = (NSDictionary *)item;
        id hkObj = fd[@"holder_kind"];
        NSString *holderKind = @"buffer";
        if (hkObj && ![hkObj isKindOfClass:[NSNull class]]) {
            if (![hkObj isKindOfClass:[NSString class]]) {
                *outErr = @"texture_fixups 'holder_kind' must be a string";
                return NO;
            }
            holderKind = (NSString *)hkObj;
        }
        id idxObj = ([holderKind isEqualToString:@"resource"] && fd[@"id"] && ![fd[@"id"] isKindOfClass:[NSNull class]])
            ? fd[@"id"] : fd[@"index"];
        id targetObj = fd[@"target_id"];
        if (!targetObj || [targetObj isKindOfClass:[NSNull class]]) targetObj = fd[@"texture_id"];
        if (!targetObj || [targetObj isKindOfClass:[NSNull class]]) targetObj = fd[@"target_index"];
        NSUInteger idx = 0, off = 0, targetId = 0;
        if (!parse_json_uint(idxObj, &idx, YES) ||
            !parse_json_uint(fd[@"offset"], &off, YES) ||
            !parse_json_uint(targetObj, &targetId, YES)) {
            *outErr = @"texture_fixups entry requires integer index/id, offset, and target_id";
            return NO;
        }
        id<MTLTexture> targetTex = nil;
        for (NSDictionary *te in boundTextures) {
            if ([te[@"id"] unsignedIntegerValue] == targetId) { targetTex = te[@"texture"]; break; }
        }
        if (!targetTex) {
            *outErr = [NSString stringWithFormat:@"texture_fixups target texture %lu not found", (unsigned long)targetId];
            return NO;
        }
        uint64_t texImpl = 0;
        if (@available(macOS 13.0, *)) {
            MTLResourceID rid = targetTex.gpuResourceID;
            texImpl = rid._impl;
        } else {
            *outErr = @"texture_fixups requires macOS 13+ MTLTexture.gpuResourceID";
            return NO;
        }
        if (!write_u64_to_holder(@"texture_fixups", holderKind, idx, off, texImpl,
                                 boundBuffers, boundBytes, boundResources, outErr)) {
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
                                    NSArray<NSDictionary *> *boundResources,
                                    NSArray<NSDictionary *> *boundTextures,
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
    for (NSDictionary *re in boundResources) {
        id<MTLBuffer> resBuf = re[@"buffer"];
        MTLResourceUsage usage = (MTLResourceUsage)[re[@"usage"] unsignedIntegerValue];
        [enc useResource:resBuf usage:usage];
    }
    for (NSDictionary *te in boundTextures) {
        id<MTLTexture> tex = te[@"texture"];
        MTLResourceUsage resUsage = (MTLResourceUsage)[te[@"resource_usage"] unsignedIntegerValue];
        if ([te[@"has_bind_index"] boolValue]) {
            [enc setTexture:tex atIndex:[te[@"bind_index"] unsignedIntegerValue]];
        }
        [enc useResource:tex usage:resUsage];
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

static NSArray<NSData *> *snapshot_buffer_entries(NSArray<NSDictionary *> *entries) {
    NSMutableArray<NSData *> *snaps = [NSMutableArray arrayWithCapacity:entries.count];
    for (NSDictionary *be in entries) {
        id<MTLBuffer> buf = be[@"buffer"];
        NSUInteger allocLen = [be[@"alloc_len"] unsignedIntegerValue];
        if (allocLen > 0 && buf.contents) {
            [snaps addObject:[NSData dataWithBytes:buf.contents length:allocLen]];
        } else {
            [snaps addObject:[NSData data]];
        }
    }
    return snaps;
}

static BOOL restore_buffer_entries(NSArray<NSDictionary *> *entries, NSArray<NSData *> *snaps, NSString **outErr) {
    if (entries.count != snaps.count) {
        *outErr = @"internal error: snapshot count mismatch";
        return NO;
    }
    for (NSUInteger i = 0; i < entries.count; i++) {
        id<MTLBuffer> buf = entries[i][@"buffer"];
        NSData *snap = snaps[i];
        NSUInteger allocLen = [entries[i][@"alloc_len"] unsignedIntegerValue];
        if (allocLen > 0) {
            if (!buf.contents || snap.length != allocLen) {
                *outErr = @"internal error: failed to restore buffer snapshot";
                return NO;
            }
            memcpy(buf.contents, snap.bytes, allocLen);
        }
    }
    return YES;
}

static BOOL reset_standalone_textures(NSArray<NSDictionary *> *boundTextures, NSString **outErr) {
    for (NSDictionary *te in boundTextures) {
        if ([te[@"is_buffer_backed"] boolValue]) continue;
        id<MTLTexture> tex = te[@"texture"];
        if (!tex) continue;
        if ((tex.usage & (MTLTextureUsageShaderWrite | MTLTextureUsageRenderTarget)) == 0) continue;

        if (tex.storageMode != MTLStorageModeShared) {
            if (outErr) {
                *outErr = [NSString stringWithFormat:@"cannot reset non-shared writable standalone texture %@ between nondet_repeats",
                           te[@"id"] ?: @"?"];
            }
            return NO;
        }
        NSUInteger bpp = pixel_format_bytes_per_pixel(tex.pixelFormat);
        if (bpp == 0) {
            if (outErr) {
                *outErr = [NSString stringWithFormat:@"cannot reset writable standalone texture %@ with unsupported pixel format %lu between nondet_repeats",
                           te[@"id"] ?: @"?", (unsigned long)tex.pixelFormat];
            }
            return NO;
        }

        MTLTextureType ttype = tex.textureType;
        NSUInteger numSlices = 1;
        BOOL is1DLike = NO;
        BOOL is3D = NO;
        switch (ttype) {
            case MTLTextureType1D:
            case MTLTextureTypeTextureBuffer:
                is1DLike = YES;
                numSlices = 1;
                break;
            case MTLTextureType1DArray:
                is1DLike = YES;
                numSlices = tex.arrayLength;
                break;
            case MTLTextureType2D:
                numSlices = 1;
                break;
            case MTLTextureType2DArray:
                numSlices = tex.arrayLength;
                break;
            case MTLTextureTypeCube:
                numSlices = 6;
                break;
            case MTLTextureTypeCubeArray:
                if (__builtin_mul_overflow(tex.arrayLength, (NSUInteger)6, &numSlices)) {
                    if (outErr) *outErr = @"texture cube array slice count overflow during nondet reset";
                    return NO;
                }
                break;
            case MTLTextureType3D:
                is3D = YES;
                numSlices = 1;
                break;
            default:
                if (outErr) {
                    *outErr = [NSString stringWithFormat:@"cannot reset writable standalone texture %@ of type %lu between nondet_repeats",
                               te[@"id"] ?: @"?", (unsigned long)ttype];
                }
                return NO;
        }

        NSUInteger mip0RowBytes = 0, mip0SliceBytes = 0, mip0VolBytes = 0;
        NSUInteger w0 = tex.width;
        NSUInteger h0 = is1DLike ? 1 : tex.height;
        NSUInteger d0 = is3D ? tex.depth : 1;
        if (__builtin_mul_overflow(w0, bpp, &mip0RowBytes) ||
            __builtin_mul_overflow(mip0RowBytes, h0, &mip0SliceBytes) ||
            __builtin_mul_overflow(mip0SliceBytes, d0, &mip0VolBytes) ||
            mip0VolBytes > (NSUInteger)kMaxSpecFileBytes) {
            if (outErr) *outErr = @"writable standalone texture too large to reset between nondet_repeats";
            return NO;
        }

        if (mip0VolBytes == 0) continue;
        void *zeros = calloc(1, mip0VolBytes);
        if (!zeros) {
            if (outErr) *outErr = @"out of memory resetting writable standalone texture between nondet_repeats";
            return NO;
        }

        NSUInteger mips = tex.mipmapLevelCount;
        for (NSUInteger m = 0; m < mips; m++) {
            NSUInteger mw = tex.width >> m;
            if (mw == 0) mw = 1;
            NSUInteger mh = is1DLike ? 1 : (tex.height >> m);
            if (mh == 0) mh = 1;
            NSUInteger md = is3D ? (tex.depth >> m) : 1;
            if (md == 0) md = 1;

            NSUInteger rowBytes = mw * bpp;
            NSUInteger sliceBytes = rowBytes * mh;
            MTLRegion region = is3D
                ? MTLRegionMake3D(0, 0, 0, mw, mh, md)
                : (is1DLike ? MTLRegionMake1D(0, mw) : MTLRegionMake2D(0, 0, mw, mh));
            NSUInteger bprArg = is1DLike ? 0 : rowBytes;
            NSUInteger bpiArg = is3D ? sliceBytes : 0;

            for (NSUInteger s = 0; s < numSlices; s++) {
                [tex replaceRegion:region
                       mipmapLevel:m
                             slice:s
                         withBytes:zeros
                       bytesPerRow:bprArg
                     bytesPerImage:bpiArg];
            }
        }
        free(zeros);

        NSData *initData = te[@"init_data"];
        if (initData && initData.length > 0) {
            NSUInteger initBpr = [te[@"init_bpr"] unsignedIntegerValue];
            MTLRegion region0 = is1DLike ? MTLRegionMake1D(0, tex.width) : MTLRegionMake2D(0, 0, tex.width, tex.height);
            [tex replaceRegion:region0
                   mipmapLevel:0
                         slice:0
                     withBytes:initData.bytes
                   bytesPerRow:initBpr
                 bytesPerImage:0];
        }
    }
    return YES;
}

static BOOL collect_resource_repeat_outputs(NSArray<NSDictionary *> *boundResources,
                                            NSMutableArray<NSDictionary *> *outCompact,
                                            NSString **fatalErrOut) {
    if (!outCompact || boundResources.count == 0) return YES;
    NSArray<NSDictionary *> *sorted = [boundResources sortedArrayUsingComparator:^NSComparisonResult(NSDictionary *a, NSDictionary *b) {
        NSUInteger ia = [a[@"id"] unsignedIntegerValue];
        NSUInteger ib = [b[@"id"] unsignedIntegerValue];
        if (ia < ib) return NSOrderedAscending;
        if (ia > ib) return NSOrderedDescending;
        return NSOrderedSame;
    }];
    for (NSDictionary *re in sorted) {
        id<MTLBuffer> buf = re[@"buffer"];
        NSUInteger rid = [re[@"id"] unsignedIntegerValue];
        NSUInteger offset = [re[@"offset"] unsignedIntegerValue];
        NSUInteger outLen = [re[@"out_len"] unsignedIntegerValue];
        if (offset > buf.length || outLen > buf.length - offset) {
            *fatalErrOut = [NSString stringWithFormat:@"resource %lu readback range exceeds allocated length", (unsigned long)rid];
            return NO;
        }
        if (outLen > 0 && !buf.contents) {
            *fatalErrOut = [NSString stringWithFormat:@"resource %lu contents is NULL", (unsigned long)rid];
            return NO;
        }
        const uint8_t *basePtr = (outLen > 0) ? ((const uint8_t *)buf.contents + offset) : (const uint8_t *)"";
        NSString *digest = sha256_hex(basePtr, (size_t)outLen);
        if (rid >= NSUIntegerMax - (NSUInteger)kMaxMetalComputeBuffers) {
            *fatalErrOut = [NSString stringWithFormat:@"resource id %lu exceeds synthetic repeat output index range",
                            (unsigned long)rid];
            return NO;
        }
        NSUInteger resIdx = (NSUInteger)kMaxMetalComputeBuffers + rid;
        [outCompact addObject:@{
            @"index": @(resIdx),
            @"resource_id": @(rid),
            @"length": @(outLen),
            @"sha256": digest,
        }];
    }
    return YES;
}

static BOOL collect_buffer_outputs(NSArray<NSDictionary *> *entries, BOOL writeDumps,
                                   NSMutableArray<NSDictionary *> *outFull,
                                   NSMutableArray<NSDictionary *> *outCompact,
                                   BOOL *completedInOut, NSString *__strong *runErrInOut,
                                   NSString **fatalErrOut) {
    for (NSDictionary *be in entries) {
        id<MTLBuffer> buf = be[@"buffer"];
        NSUInteger idx = [be[@"index"] unsignedIntegerValue];
        NSUInteger offset = [be[@"offset"] unsignedIntegerValue];
        NSUInteger outLen = [be[@"out_len"] unsignedIntegerValue];
        NSString *dumpPath = be[@"dump_path"] ?: @"";
        if (offset > buf.length || outLen > buf.length - offset) {
            *fatalErrOut = [NSString stringWithFormat:@"buffer %lu readback range exceeds allocated length", (unsigned long)idx];
            return NO;
        }
        if (outLen > 0 && !buf.contents) {
            *fatalErrOut = [NSString stringWithFormat:@"buffer %lu contents is NULL", (unsigned long)idx];
            return NO;
        }
        const uint8_t *basePtr = (outLen > 0) ? ((const uint8_t *)buf.contents + offset) : (const uint8_t *)"";
        NSString *digest = sha256_hex(basePtr, (size_t)outLen);
        if (writeDumps && dumpPath.length > 0) {
            NSString *dumpErr = nil;
            if (!ensure_parent_dir(dumpPath, &dumpErr)) {
                *completedInOut = NO;
                *runErrInOut = dumpErr ?: @"failed to create output dump_path directory";
            } else if (!write_file_atomic_private(dumpPath, basePtr, outLen, &dumpErr)) {
                *completedInOut = NO;
                *runErrInOut = dumpErr ?: @"failed to write output dump_path";
            }
        }
        if (outFull) {
            [outFull addObject:@{
                @"index": @(idx),
                @"length": @(outLen),
                @"sha256": digest,
                @"dump_path": dumpPath ?: @"",
            }];
        }
        if (outCompact) {
            [outCompact addObject:@{
                @"index": @(idx),
                @"length": @(outLen),
                @"sha256": digest,
            }];
        }
    }
    return YES;
}

static BOOL parse_primitive_type_value(id obj, MTLPrimitiveType *outPrim) {
    if (!obj || [obj isKindOfClass:[NSNull class]]) {
        *outPrim = MTLPrimitiveTypeTriangle;
        return YES;
    }
    NSUInteger num = 0;
    if (parse_json_uint(obj, &num, YES) && num <= (NSUInteger)MTLPrimitiveTypeTriangleStrip) {
        *outPrim = (MTLPrimitiveType)num;
        return YES;
    }
    if ([obj isKindOfClass:[NSString class]]) {
        NSString *s = [[(NSString *)obj stringByTrimmingCharactersInSet:
                        [NSCharacterSet whitespaceAndNewlineCharacterSet]] lowercaseString];
        if ([s isEqualToString:@"point"]) { *outPrim = MTLPrimitiveTypePoint; return YES; }
        if ([s isEqualToString:@"line"]) { *outPrim = MTLPrimitiveTypeLine; return YES; }
        if ([s isEqualToString:@"line_strip"] || [s isEqualToString:@"linestrip"]) { *outPrim = MTLPrimitiveTypeLineStrip; return YES; }
        if ([s isEqualToString:@"triangle"]) { *outPrim = MTLPrimitiveTypeTriangle; return YES; }
        if ([s isEqualToString:@"triangle_strip"] || [s isEqualToString:@"trianglestrip"]) { *outPrim = MTLPrimitiveTypeTriangleStrip; return YES; }
        return NO;
    }
    return NO;
}

static BOOL parse_index_type_value(id obj, MTLIndexType *outType) {
    if (!obj || [obj isKindOfClass:[NSNull class]]) {
        *outType = MTLIndexTypeUInt16;
        return YES;
    }
    NSUInteger num = 0;
    if (parse_json_uint(obj, &num, YES) && num <= (NSUInteger)MTLIndexTypeUInt32) {
        *outType = (MTLIndexType)num;
        return YES;
    }
    if ([obj isKindOfClass:[NSString class]]) {
        NSString *s = [[(NSString *)obj stringByTrimmingCharactersInSet:
                        [NSCharacterSet whitespaceAndNewlineCharacterSet]] lowercaseString];
        if ([s isEqualToString:@"uint16"] || [s isEqualToString:@"u16"] || [s isEqualToString:@"ushort"]) {
            *outType = MTLIndexTypeUInt16; return YES;
        }
        if ([s isEqualToString:@"uint32"] || [s isEqualToString:@"u32"] || [s isEqualToString:@"uint"]) {
            *outType = MTLIndexTypeUInt32; return YES;
        }
        return NO;
    }
    return NO;
}

static id<MTLFunction> load_render_stage_function(id<MTLDevice> device, AirleanLRUCache *libCache,
                                                  NSDictionary *topSpec, id<MTLLibrary> __strong *topLibCache,
                                                  id stageObj, MTLFunctionType expectedType,
                                                  NSString **outErr) {
    if (!stageObj || [stageObj isKindOfClass:[NSNull class]]) return nil;
    NSString *fnName = nil;
    id<MTLLibrary> lib = nil;
    id fcObj = nil;

    if ([stageObj isKindOfClass:[NSString class]]) {
        fnName = (NSString *)stageObj;
        if (fnName.length == 0) return nil;
        if (!*topLibCache) {
            *topLibCache = load_library_from_spec_cached(device, libCache, topSpec, NULL, outErr);
            if (!*topLibCache) return nil;
        }
        lib = *topLibCache;
        fcObj = topSpec[@"function_constants"];
    } else if ([stageObj isKindOfClass:[NSDictionary class]]) {
        NSDictionary *sd = (NSDictionary *)stageObj;
        id nameObj = sd[@"kernel"] ?: sd[@"name"];
        if (![nameObj isKindOfClass:[NSString class]] || [(NSString *)nameObj length] == 0) {
            *outErr = @"render stage function object missing non-empty 'kernel' or 'name'";
            return nil;
        }
        fnName = (NSString *)nameObj;
        BOOL hasOwnLib = ([sd[@"metallib"] isKindOfClass:[NSString class]] && [(NSString *)sd[@"metallib"] length] > 0) ||
                         ([sd[@"library_path"] isKindOfClass:[NSString class]] && [(NSString *)sd[@"library_path"] length] > 0) ||
                         ([sd[@"source"] isKindOfClass:[NSString class]] && [(NSString *)sd[@"source"] length] > 0);
        if (hasOwnLib) {
            lib = load_library_from_spec_cached(device, libCache, sd, NULL, outErr);
            if (!lib) return nil;
        } else {
            if (!*topLibCache) {
                *topLibCache = load_library_from_spec_cached(device, libCache, topSpec, NULL, outErr);
                if (!*topLibCache) return nil;
            }
            lib = *topLibCache;
        }
        fcObj = (sd[@"function_constants"] && ![sd[@"function_constants"] isKindOfClass:[NSNull class]])
            ? sd[@"function_constants"] : topSpec[@"function_constants"];
    } else {
        *outErr = @"render stage function must be a string or object";
        return nil;
    }

    MTLFunctionConstantValues *fcv = nil;
    if (!parse_function_constants(fcObj, &fcv, NULL, outErr)) return nil;
    id<MTLFunction> fn = make_function_with_fcv(lib, fnName, fcv, outErr);
    if (!fn) return nil;
    if (fn.functionType != expectedType) {
        *outErr = [NSString stringWithFormat:@"render function '%@' has unexpected MTLFunctionType (%lu)",
                   fnName, (unsigned long)fn.functionType];
        return nil;
    }
    return fn;
}

static MTLVertexDescriptor *parse_vertex_descriptor(id vdObj, NSString **outErr) {
    if (!vdObj || [vdObj isKindOfClass:[NSNull class]]) return nil;
    if (![vdObj isKindOfClass:[NSDictionary class]]) {
        *outErr = @"vertex_descriptor must be a JSON object";
        return nil;
    }
    NSDictionary *vdDict = (NSDictionary *)vdObj;
    MTLVertexDescriptor *vd = [MTLVertexDescriptor vertexDescriptor];
    BOOL anySet = NO;

    id attrsObj = vdDict[@"attributes"];
    if (attrsObj && ![attrsObj isKindOfClass:[NSNull class]]) {
        if (![attrsObj isKindOfClass:[NSArray class]]) {
            *outErr = @"vertex_descriptor.attributes must be a JSON array";
            return nil;
        }
        for (id item in (NSArray *)attrsObj) {
            if (![item isKindOfClass:[NSDictionary class]]) {
                *outErr = @"vertex_descriptor.attributes entry must be an object";
                return nil;
            }
            NSDictionary *ad = (NSDictionary *)item;
            NSUInteger idx = 0, fmt = 0, off = 0, bufIdx = 0;
            if (!parse_json_uint(ad[@"index"], &idx, YES) || idx >= kMaxMetalComputeBuffers ||
                !parse_json_uint(ad[@"format"], &fmt, NO) ||
                !parse_json_uint(ad[@"offset"], &off, YES) ||
                !parse_json_uint(ad[@"buffer_index"], &bufIdx, YES) || bufIdx >= kMaxMetalComputeBuffers) {
                *outErr = @"invalid vertex_descriptor attribute entry";
                return nil;
            }
            vd.attributes[idx].format = (MTLVertexFormat)fmt;
            vd.attributes[idx].offset = off;
            vd.attributes[idx].bufferIndex = bufIdx;
            anySet = YES;
        }
    }

    id laysObj = vdDict[@"layouts"];
    if (laysObj && ![laysObj isKindOfClass:[NSNull class]]) {
        if (![laysObj isKindOfClass:[NSArray class]]) {
            *outErr = @"vertex_descriptor.layouts must be a JSON array";
            return nil;
        }
        for (id item in (NSArray *)laysObj) {
            if (![item isKindOfClass:[NSDictionary class]]) {
                *outErr = @"vertex_descriptor.layouts entry must be an object";
                return nil;
            }
            NSDictionary *ld = (NSDictionary *)item;
            NSUInteger bufIdx = 0, stride = 0, stepFn = (NSUInteger)MTLVertexStepFunctionPerVertex, stepRate = 1;
            if (!parse_json_uint(ld[@"buffer_index"], &bufIdx, YES) || bufIdx >= kMaxMetalComputeBuffers ||
                !parse_json_uint(ld[@"stride"], &stride, YES)) {
                *outErr = @"invalid vertex_descriptor layout entry";
                return nil;
            }
            if (ld[@"step_function"] && ![ld[@"step_function"] isKindOfClass:[NSNull class]]) {
                if (!parse_json_uint(ld[@"step_function"], &stepFn, YES) ||
                    stepFn > (NSUInteger)MTLVertexStepFunctionPerPatchControlPoint) {
                    *outErr = @"invalid vertex_descriptor layout step_function";
                    return nil;
                }
            }
            if (ld[@"step_rate"] && ![ld[@"step_rate"] isKindOfClass:[NSNull class]]) {
                if (!parse_json_uint(ld[@"step_rate"], &stepRate, YES)) {
                    *outErr = @"invalid vertex_descriptor layout step_rate";
                    return nil;
                }
            }
            vd.layouts[bufIdx].stride = stride;
            vd.layouts[bufIdx].stepFunction = (MTLVertexStepFunction)stepFn;
            vd.layouts[bufIdx].stepRate = (stepFn == (NSUInteger)MTLVertexStepFunctionConstant) ? 0 : (stepRate ?: 1);
            anySet = YES;
        }
    }
    return anySet ? vd : nil;
}

static void commit_and_wait_completed_fence(id<MTLCommandBuffer> cmdBuf) {
    dispatch_semaphore_t compSem = dispatch_semaphore_create(0);
    [cmdBuf addCompletedHandler:^(id<MTLCommandBuffer> _Nonnull cb) {
        (void)cb;
        dispatch_semaphore_signal(compSem);
    }];
    [cmdBuf commit];
    [cmdBuf waitUntilCompleted];
    (void)dispatch_semaphore_wait(compSem, dispatch_time(DISPATCH_TIME_NOW, (int64_t)(2 * NSEC_PER_SEC)));
}

static NSDictionary *execute_render_replay(id<MTLDevice> device, id<MTLCommandQueue> queue,
                                           AirleanLRUCache *libCache, NSDictionary *spec,
                                           NSString *devName, NSString *gpuFamily, NSString *fnName,
                                           NSUInteger repeats, NSUInteger nondetRepeats, BOOL emitRepeatOutputs) {
    id renderObj = spec[@"render"];
    if (![renderObj isKindOfClass:[NSDictionary class]]) {
        return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                    @"render dispatch requires JSON object 'render'", @"", 0, 0, 0, @[], nil);
    }
    NSDictionary *render = (NSDictionary *)renderObj;
    NSString *drawKind = @"primitives";
    if (render[@"draw_kind"] && ![render[@"draw_kind"] isKindOfClass:[NSNull class]]) {
        if (![render[@"draw_kind"] isKindOfClass:[NSString class]]) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                        @"render.draw_kind must be a string", @"", 0, 0, 0, @[], nil);
        }
        if ([(NSString *)render[@"draw_kind"] length] > 0) drawKind = (NSString *)render[@"draw_kind"];
    }

    BOOL isPrimitives = [drawKind isEqualToString:@"primitives"] ||
                        [drawKind isEqualToString:@"draw"] ||
                        [drawKind isEqualToString:@"non_indexed"];
    BOOL isIndexed = [drawKind isEqualToString:@"indexed"];
    BOOL isMeshTG = [drawKind isEqualToString:@"mesh_threadgroups"] || [drawKind isEqualToString:@"mesh"];
    BOOL isMeshThreads = [drawKind isEqualToString:@"mesh_threads"];
    BOOL isMesh = isMeshTG || isMeshThreads;

    if (!isPrimitives && !isIndexed && !isMesh) {
        return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                    [NSString stringWithFormat:@"unsupported render draw_kind '%@'", drawKind],
                                    @"", 0, 0, 0, @[], nil);
    }

    id<MTLRenderCommandEncoder> activeRenc = nil;
    BOOL rencEnded = YES;
    @try {
        id<MTLLibrary> topLib = nil;
        NSString *err = nil;
        id<MTLFunction> vertexFn = nil;
        id<MTLFunction> fragmentFn = nil;
        id<MTLFunction> objectFn = nil;
        id<MTLFunction> meshFn = nil;

        if (isMesh) {
            if (render[@"object_function"] && ![render[@"object_function"] isKindOfClass:[NSNull class]]) {
                if (@available(macOS 13.0, *)) {
                    objectFn = load_render_stage_function(device, libCache, spec, &topLib,
                                                          render[@"object_function"], MTLFunctionTypeObject, &err);
                    if (!objectFn) {
                        return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                                    err ?: @"failed to load object_function", @"", 0, 0, 0, @[], nil);
                    }
                } else {
                    return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                                @"mesh shaders require macOS 13+", @"", 0, 0, 0, @[], nil);
                }
            }
            if (@available(macOS 13.0, *)) {
                id mfObj = render[@"mesh_function"] ?: fnName;
                meshFn = load_render_stage_function(device, libCache, spec, &topLib,
                                                    mfObj, MTLFunctionTypeMesh, &err);
                if (!meshFn) {
                    return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                                err ?: @"failed to load mesh_function", @"", 0, 0, 0, @[], nil);
                }
            } else {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                            @"mesh shaders require macOS 13+", @"", 0, 0, 0, @[], nil);
            }
        } else {
            id vfObj = render[@"vertex_function"] ?: fnName;
            vertexFn = load_render_stage_function(device, libCache, spec, &topLib,
                                                  vfObj, MTLFunctionTypeVertex, &err);
            if (!vertexFn) {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                            err ?: @"failed to load vertex_function", @"", 0, 0, 0, @[], nil);
            }
        }

        if (render[@"fragment_function"] && ![render[@"fragment_function"] isKindOfClass:[NSNull class]]) {
            fragmentFn = load_render_stage_function(device, libCache, spec, &topLib,
                                                    render[@"fragment_function"], MTLFunctionTypeFragment, &err);
            if (!fragmentFn) {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                            err ?: @"failed to load fragment_function", @"", 0, 0, 0, @[], nil);
            }
        }

        NSDictionary *pipeDict = [render[@"pipeline"] isKindOfClass:[NSDictionary class]] ? render[@"pipeline"] : @{};
        NSDictionary *passDict = [render[@"pass"] isKindOfClass:[NSDictionary class]] ? render[@"pass"] : @{};

        NSUInteger width = 64, height = 64;
        if (passDict[@"width"] && ![passDict[@"width"] isKindOfClass:[NSNull class]]) {
            (void)parse_json_uint(passDict[@"width"], &width, NO);
        }
        if (passDict[@"height"] && ![passDict[@"height"] isKindOfClass:[NSNull class]]) {
            (void)parse_json_uint(passDict[@"height"], &height, NO);
        }
        if (width < 1) width = 1;
        if (height < 1) height = 1;
        if (width > kMaxRenderTargetDim) width = kMaxRenderTargetDim;
        if (height > kMaxRenderTargetDim) height = kMaxRenderTargetDim;

        NSUInteger sampleCount = 1;
        if (pipeDict[@"raster_sample_count"] && ![pipeDict[@"raster_sample_count"] isKindOfClass:[NSNull class]]) {
            (void)parse_json_uint(pipeDict[@"raster_sample_count"], &sampleCount, NO);
        }
        if (sampleCount < 1 || ![device supportsTextureSampleCount:sampleCount]) sampleCount = 1;

        BOOL rasterEnabled = YES;
        if (is_json_bool(pipeDict[@"rasterization_enabled"])) {
            rasterEnabled = [(NSNumber *)pipeDict[@"rasterization_enabled"] boolValue];
        }

        MTLPixelFormat colorFmts[8] = { MTLPixelFormatInvalid };
        MTLColorWriteMask colorMasks[8];
        BOOL hasColorMask[8] = { NO };
        BOOL hasAnyColor = NO;
        for (NSUInteger i = 0; i < 8; i++) colorMasks[i] = MTLColorWriteMaskAll;

        id pipeColors = pipeDict[@"color_attachments"];
        if ([pipeColors isKindOfClass:[NSArray class]]) {
            for (id item in (NSArray *)pipeColors) {
                if (![item isKindOfClass:[NSDictionary class]]) continue;
                NSDictionary *ca = (NSDictionary *)item;
                NSUInteger idx = 0;
                if (!parse_json_uint(ca[@"index"], &idx, YES) || idx >= 8) continue;
                MTLPixelFormat fmt = MTLPixelFormatInvalid;
                if (parse_pixel_format_value(ca[@"pixel_format"], MTLPixelFormatInvalid, &fmt) &&
                    fmt != MTLPixelFormatInvalid) {
                    colorFmts[idx] = fmt;
                    hasAnyColor = YES;
                    NSUInteger wm = 0;
                    if (ca[@"write_mask"] && ![ca[@"write_mask"] isKindOfClass:[NSNull class]] &&
                        parse_json_uint(ca[@"write_mask"], &wm, YES)) {
                        colorMasks[idx] = (MTLColorWriteMask)wm;
                        hasColorMask[idx] = YES;
                    }
                }
            }
        }
        id simpleColors = pipeDict[@"color_pixel_formats"];
        if (!hasAnyColor && [simpleColors isKindOfClass:[NSArray class]]) {
            NSArray *arr = (NSArray *)simpleColors;
            for (NSUInteger i = 0; i < arr.count && i < 8; i++) {
                MTLPixelFormat fmt = MTLPixelFormatInvalid;
                if (parse_pixel_format_value(arr[i], MTLPixelFormatInvalid, &fmt) &&
                    fmt != MTLPixelFormatInvalid) {
                    colorFmts[i] = fmt;
                    hasAnyColor = YES;
                }
            }
        }
        id passColors = passDict[@"color_attachments"];
        if (!hasAnyColor && [passColors isKindOfClass:[NSArray class]]) {
            for (id item in (NSArray *)passColors) {
                if (![item isKindOfClass:[NSDictionary class]]) continue;
                NSDictionary *ca = (NSDictionary *)item;
                NSUInteger idx = 0;
                if (!parse_json_uint(ca[@"index"], &idx, YES) || idx >= 8) continue;
                MTLPixelFormat fmt = MTLPixelFormatInvalid;
                if (parse_pixel_format_value(ca[@"pixel_format"], MTLPixelFormatInvalid, &fmt) &&
                    fmt != MTLPixelFormatInvalid) {
                    colorFmts[idx] = fmt;
                    hasAnyColor = YES;
                }
            }
        }

        MTLPixelFormat depthFmt = MTLPixelFormatInvalid;
        MTLPixelFormat stencilFmt = MTLPixelFormatInvalid;
        (void)parse_pixel_format_value(pipeDict[@"depth_attachment_pixel_format"], MTLPixelFormatInvalid, &depthFmt);
        if (depthFmt == MTLPixelFormatInvalid && [passDict[@"depth_attachment"] isKindOfClass:[NSDictionary class]]) {
            (void)parse_pixel_format_value(passDict[@"depth_attachment"][@"pixel_format"], MTLPixelFormatInvalid, &depthFmt);
        }
        (void)parse_pixel_format_value(pipeDict[@"stencil_attachment_pixel_format"], MTLPixelFormatInvalid, &stencilFmt);
        if (stencilFmt == MTLPixelFormatInvalid && [passDict[@"stencil_attachment"] isKindOfClass:[NSDictionary class]]) {
            (void)parse_pixel_format_value(passDict[@"stencil_attachment"][@"pixel_format"], MTLPixelFormatInvalid, &stencilFmt);
        }
        if ((depthFmt == kAirleanPixelFormatDepth24Stencil8 || stencilFmt == kAirleanPixelFormatDepth24Stencil8) &&
            !device.isDepth24Stencil8PixelFormatSupported) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                        @"device does not support Depth24Unorm_Stencil8 pixel format",
                                        @"", 0, 0, 0, @[], nil);
        }

        if (!hasAnyColor && depthFmt == MTLPixelFormatInvalid && stencilFmt == MTLPixelFormatInvalid && rasterEnabled) {
            colorFmts[0] = MTLPixelFormatBGRA8Unorm;
            hasAnyColor = YES;
        }

        // Build offscreen render pass attachments.
        MTLRenderPassDescriptor *passDesc = [MTLRenderPassDescriptor renderPassDescriptor];
        NSMutableArray<id<MTLTexture>> *ownedTargets = [NSMutableArray array];
        for (NSUInteger i = 0; i < 8; i++) {
            if (colorFmts[i] == MTLPixelFormatInvalid) continue;
            MTLTextureDescriptor *td = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:colorFmts[i]
                                                                                          width:width
                                                                                         height:height
                                                                                      mipmapped:NO];
            if (sampleCount > 1) {
                td.textureType = MTLTextureType2DMultisample;
                td.sampleCount = sampleCount;
                td.storageMode = MTLStorageModePrivate;
            } else {
                td.storageMode = MTLStorageModePrivate;
            }
            td.usage = MTLTextureUsageRenderTarget;
            id<MTLTexture> ctex = [device newTextureWithDescriptor:td];
            if (!ctex) {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                            [NSString stringWithFormat:@"failed to allocate color attachment %lu (format=%lu)",
                                             (unsigned long)i, (unsigned long)colorFmts[i]],
                                            @"", 0, 0, 0, @[], nil);
            }
            [ownedTargets addObject:ctex];
            passDesc.colorAttachments[i].texture = ctex;
            passDesc.colorAttachments[i].loadAction = MTLLoadActionClear;
            passDesc.colorAttachments[i].storeAction = MTLStoreActionDontCare;
            passDesc.colorAttachments[i].clearColor = MTLClearColorMake(0.0, 0.0, 0.0, 1.0);
        }

        id<MTLTexture> depthTex = nil;
        if (depthFmt != MTLPixelFormatInvalid) {
            MTLTextureDescriptor *dtd = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:depthFmt
                                                                                           width:width
                                                                                          height:height
                                                                                       mipmapped:NO];
            if (sampleCount > 1) {
                dtd.textureType = MTLTextureType2DMultisample;
                dtd.sampleCount = sampleCount;
            }
            dtd.storageMode = MTLStorageModePrivate;
            dtd.usage = MTLTextureUsageRenderTarget;
            depthTex = [device newTextureWithDescriptor:dtd];
            if (!depthTex) {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                            [NSString stringWithFormat:@"failed to allocate depth attachment (format=%lu)",
                                             (unsigned long)depthFmt],
                                            @"", 0, 0, 0, @[], nil);
            }
            [ownedTargets addObject:depthTex];
            passDesc.depthAttachment.texture = depthTex;
            passDesc.depthAttachment.loadAction = MTLLoadActionClear;
            passDesc.depthAttachment.storeAction = MTLStoreActionDontCare;
            passDesc.depthAttachment.clearDepth = 1.0;
        }
        if (stencilFmt != MTLPixelFormatInvalid) {
            id<MTLTexture> stencilTex = nil;
            if (depthTex && stencilFmt == depthFmt) {
                stencilTex = depthTex;
            } else {
                MTLTextureDescriptor *std = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:stencilFmt
                                                                                               width:width
                                                                                              height:height
                                                                                           mipmapped:NO];
                if (sampleCount > 1) {
                    std.textureType = MTLTextureType2DMultisample;
                    std.sampleCount = sampleCount;
                }
                std.storageMode = MTLStorageModePrivate;
                std.usage = MTLTextureUsageRenderTarget;
                stencilTex = [device newTextureWithDescriptor:std];
                if (!stencilTex) {
                    return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                                [NSString stringWithFormat:@"failed to allocate stencil attachment (format=%lu)",
                                                 (unsigned long)stencilFmt],
                                                @"", 0, 0, 0, @[], nil);
                }
                [ownedTargets addObject:stencilTex];
            }
            passDesc.stencilAttachment.texture = stencilTex;
            passDesc.stencilAttachment.loadAction = MTLLoadActionClear;
            passDesc.stencilAttachment.storeAction = MTLStoreActionDontCare;
            passDesc.stencilAttachment.clearStencil = 0;
        }
        if (!hasAnyColor && depthFmt == MTLPixelFormatInvalid && stencilFmt == MTLPixelFormatInvalid) {
            passDesc.renderTargetWidth = width;
            passDesc.renderTargetHeight = height;
            passDesc.defaultRasterSampleCount = sampleCount;
        }

        // Build render or mesh render pipeline state.
        id<MTLRenderPipelineState> rpso = nil;
        NSError *psoErr = nil;
        if (isMesh) {
            if (@available(macOS 13.0, *)) {
                MTLMeshRenderPipelineDescriptor *mdesc = [[MTLMeshRenderPipelineDescriptor alloc] init];
                mdesc.objectFunction = objectFn;
                mdesc.meshFunction = meshFn;
                mdesc.fragmentFunction = fragmentFn;
                mdesc.rasterizationEnabled = rasterEnabled;
                mdesc.rasterSampleCount = sampleCount;
                for (NSUInteger i = 0; i < 8; i++) {
                    if (colorFmts[i] == MTLPixelFormatInvalid) continue;
                    mdesc.colorAttachments[i].pixelFormat = colorFmts[i];
                    if (hasColorMask[i]) mdesc.colorAttachments[i].writeMask = colorMasks[i];
                }
                if (depthFmt != MTLPixelFormatInvalid) mdesc.depthAttachmentPixelFormat = depthFmt;
                if (stencilFmt != MTLPixelFormatInvalid) mdesc.stencilAttachmentPixelFormat = stencilFmt;
                rpso = [device newRenderPipelineStateWithMeshDescriptor:mdesc
                                                                options:MTLPipelineOptionNone
                                                             reflection:nil
                                                                  error:&psoErr];
            }
        } else {
            MTLRenderPipelineDescriptor *rdesc = [[MTLRenderPipelineDescriptor alloc] init];
            rdesc.vertexFunction = vertexFn;
            rdesc.fragmentFunction = fragmentFn;
            rdesc.rasterizationEnabled = rasterEnabled;
            rdesc.rasterSampleCount = sampleCount;
            id vdObj = render[@"vertex_descriptor"] ?: pipeDict[@"vertex_descriptor"];
            if (vdObj && ![vdObj isKindOfClass:[NSNull class]]) {
                NSString *vdErr = nil;
                MTLVertexDescriptor *vd = parse_vertex_descriptor(vdObj, &vdErr);
                if (vdErr) {
                    return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                                vdErr, @"", 0, 0, 0, @[], nil);
                }
                if (vd) rdesc.vertexDescriptor = vd;
            }
            for (NSUInteger i = 0; i < 8; i++) {
                if (colorFmts[i] == MTLPixelFormatInvalid) continue;
                rdesc.colorAttachments[i].pixelFormat = colorFmts[i];
                if (hasColorMask[i]) rdesc.colorAttachments[i].writeMask = colorMasks[i];
            }
            if (depthFmt != MTLPixelFormatInvalid) rdesc.depthAttachmentPixelFormat = depthFmt;
            if (stencilFmt != MTLPixelFormatInvalid) rdesc.stencilAttachmentPixelFormat = stencilFmt;
            rpso = [device newRenderPipelineStateWithDescriptor:rdesc error:&psoErr];
        }
        if (!rpso) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                        psoErr ? psoErr.localizedDescription : @"failed to build render pipeline state",
                                        @"", 0, 0, 0, @[], nil);
        }

        // Parse stage buffers & bytes.
        NSMutableArray<NSDictionary *> *vBufs = [NSMutableArray array];
        NSMutableArray<NSMutableDictionary *> *vBytes = [NSMutableArray array];
        NSMutableArray<NSDictionary *> *fBufs = [NSMutableArray array];
        NSMutableArray<NSMutableDictionary *> *fBytes = [NSMutableArray array];
        NSMutableArray<NSDictionary *> *oBufs = [NSMutableArray array];
        NSMutableArray<NSMutableDictionary *> *oBytes = [NSMutableArray array];
        NSMutableArray<NSDictionary *> *mBufs = [NSMutableArray array];
        NSMutableArray<NSMutableDictionary *> *mBytes = [NSMutableArray array];

        id vBufSrc = (render[@"vertex_buffers"] && ![render[@"vertex_buffers"] isKindOfClass:[NSNull class]])
            ? render[@"vertex_buffers"] : (!isMesh ? spec[@"buffers"] : nil);
        id vBytSrc = (render[@"vertex_bytes"] && ![render[@"vertex_bytes"] isKindOfClass:[NSNull class]])
            ? render[@"vertex_bytes"] : (!isMesh ? spec[@"bytes_args"] : nil);
        id mBufSrc = (render[@"mesh_buffers"] && ![render[@"mesh_buffers"] isKindOfClass:[NSNull class]])
            ? render[@"mesh_buffers"] : (isMesh ? spec[@"buffers"] : nil);
        id mBytSrc = (render[@"mesh_bytes"] && ![render[@"mesh_bytes"] isKindOfClass:[NSNull class]])
            ? render[@"mesh_bytes"] : (isMesh ? spec[@"bytes_args"] : nil);

        if (!parse_bound_buffers(device, vBufSrc, 0, 1, vBufs, &err) ||
            !parse_bound_bytes(vBytSrc, (NSMutableArray<NSDictionary *> *)vBytes, &err) ||
            !parse_bound_buffers(device, render[@"fragment_buffers"], 0, 1, fBufs, &err) ||
            !parse_bound_bytes(render[@"fragment_bytes"], (NSMutableArray<NSDictionary *> *)fBytes, &err) ||
            !parse_bound_buffers(device, render[@"object_buffers"], 0, 1, oBufs, &err) ||
            !parse_bound_bytes(render[@"object_bytes"], (NSMutableArray<NSDictionary *> *)oBytes, &err) ||
            !parse_bound_buffers(device, mBufSrc, 0, 1, mBufs, &err) ||
            !parse_bound_bytes(mBytSrc, (NSMutableArray<NSDictionary *> *)mBytes, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }

        NSMutableArray<NSDictionary *> *boundResources = [NSMutableArray array];
        if (!parse_bound_resources(device, spec[@"resources"], boundResources, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }
        NSArray<NSDictionary *> *primaryBufs = isMesh ? mBufs : vBufs;
        NSMutableArray<NSMutableDictionary *> *primaryBytes = isMesh ? mBytes : vBytes;
        NSMutableArray<NSDictionary *> *boundTextures = [NSMutableArray array];
        if (!parse_bound_textures(device, spec[@"textures"], primaryBufs, boundResources, boundTextures, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }
        if (!apply_pointer_fixups(spec[@"pointer_fixups"], primaryBufs, primaryBytes, boundResources, &err) ||
            !apply_texture_fixups(spec[@"texture_fixups"], primaryBufs, primaryBytes, boundResources, boundTextures, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }

        // Parse draw parameters.
        MTLPrimitiveType primType = MTLPrimitiveTypeTriangle;
        if (!parse_primitive_type_value(render[@"primitive_type"], &primType)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                        @"invalid render.primitive_type", @"", 0, 0, 0, @[], nil);
        }
        NSUInteger vStart = 0, vCount = 3, instCount = 1, baseInst = 0;
        NSInteger baseVertex = 0;
        if (render[@"vertex_start"] && ![render[@"vertex_start"] isKindOfClass:[NSNull class]]) {
            (void)parse_json_uint(render[@"vertex_start"], &vStart, YES);
        }
        if (render[@"vertex_count"] && ![render[@"vertex_count"] isKindOfClass:[NSNull class]]) {
            (void)parse_json_uint(render[@"vertex_count"], &vCount, YES);
        }
        if (render[@"instance_count"] && ![render[@"instance_count"] isKindOfClass:[NSNull class]]) {
            (void)parse_json_uint(render[@"instance_count"], &instCount, NO);
        }
        if (render[@"base_instance"] && ![render[@"base_instance"] isKindOfClass:[NSNull class]]) {
            (void)parse_json_uint(render[@"base_instance"], &baseInst, YES);
        }
        if (render[@"base_vertex"] && ![render[@"base_vertex"] isKindOfClass:[NSNull class]]) {
            long long bv = 0;
            if (parse_exact_signed(render[@"base_vertex"], INT32_MIN, INT32_MAX, &bv)) baseVertex = (NSInteger)bv;
        }

        NSUInteger idxCount = 0, idxOff = 0;
        MTLIndexType idxType = MTLIndexTypeUInt16;
        id<MTLBuffer> idxBuf = nil;
        if (isIndexed) {
            if (!parse_json_uint(render[@"index_count"], &idxCount, NO)) {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                            @"indexed render draw requires positive 'index_count'", @"", 0, 0, 0, @[], nil);
            }
            if (!parse_index_type_value(render[@"index_type"], &idxType)) {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                            @"invalid render.index_type", @"", 0, 0, 0, @[], nil);
            }
            if (![render[@"index_buffer"] isKindOfClass:[NSDictionary class]]) {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                            @"indexed render draw requires 'index_buffer' object", @"", 0, 0, 0, @[], nil);
            }
            if (!allocate_buffer_from_dict(device, (NSDictionary *)render[@"index_buffer"], @"index_buffer",
                                           0, 1, YES, &idxBuf, &idxOff, NULL, NULL, NULL, &err)) {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
            }
        }

        MTLSize meshGrid = MTLSizeMake(1, 1, 1), objTpt = MTLSizeMake(1, 1, 1), meshTpt = MTLSizeMake(1, 1, 1);
        if (isMesh) {
            if (!parse_json_size3(render[@"mesh_grid"], &meshGrid, MTLSizeMake(1, 1, 1)) ||
                !parse_json_size3(render[@"object_tpt"], &objTpt, MTLSizeMake(1, 1, 1)) ||
                !parse_json_size3(render[@"mesh_tpt"], &meshTpt, MTLSizeMake(1, 1, 1))) {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"unsupported",
                                            @"invalid mesh_grid / object_tpt / mesh_tpt", @"", 0, 0, 0, @[], nil);
            }
        }

        // Snapshot all mutable stage buffers + resources if nondet_repeats > 1.
        NSMutableArray<NSDictionary *> *allMutable = [NSMutableArray array];
        [allMutable addObjectsFromArray:vBufs];
        [allMutable addObjectsFromArray:fBufs];
        [allMutable addObjectsFromArray:oBufs];
        [allMutable addObjectsFromArray:mBufs];
        [allMutable addObjectsFromArray:boundResources];
        NSArray<NSData *> *initSnaps = (nondetRepeats > 1) ? snapshot_buffer_entries(allMutable) : nil;

        NSArray<NSDictionary *> *outputBufs = (primaryBufs.count > 0) ? primaryBufs : fBufs;
        NSMutableArray<NSDictionary *> *outputs = [NSMutableArray array];
        NSMutableArray<NSArray<NSDictionary *> *> *repeatOutputs = emitRepeatOutputs ? [NSMutableArray arrayWithCapacity:nondetRepeats] : nil;

        uint64_t t0 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
        BOOL completed = YES;
        NSString *runErrMsg = @"";

        for (NSUInteger nr = 0; nr < nondetRepeats; nr++) {
            if (nr > 0) {
                if ((initSnaps && !restore_buffer_entries(allMutable, initSnaps, &err)) ||
                    !reset_standalone_textures(boundTextures, &err)) {
                    completed = NO;
                    runErrMsg = err ?: @"failed to restore render snapshots";
                    break;
                }
            }
            for (NSUInteger r = 0; r < repeats; r++) {
                id<MTLCommandBuffer> cmdBuf = [queue commandBuffer];
                id<MTLRenderCommandEncoder> renc = [cmdBuf renderCommandEncoderWithDescriptor:passDesc];
                if (!cmdBuf || !renc) {
                    completed = NO;
                    runErrMsg = @"failed to create command buffer or render command encoder";
                    break;
                }
                activeRenc = renc;
                rencEnded = NO;

                MTLViewport vp = { 0.0, 0.0, (double)width, (double)height, 0.0, 1.0 };
                if ([render[@"viewport"] isKindOfClass:[NSDictionary class]]) {
                    NSDictionary *vpd = render[@"viewport"];
                    if (is_json_number_not_bool(vpd[@"width"]) && is_json_number_not_bool(vpd[@"height"])) {
                        double vw = [vpd[@"width"] doubleValue];
                        double vh = [vpd[@"height"] doubleValue];
                        if (isfinite(vw) && isfinite(vh) && vw > 0.0 && vh > 0.0) {
                            vp.originX = is_json_number_not_bool(vpd[@"originX"]) ? [vpd[@"originX"] doubleValue] : 0.0;
                            vp.originY = is_json_number_not_bool(vpd[@"originY"]) ? [vpd[@"originY"] doubleValue] : 0.0;
                            vp.width = (vw > (double)width) ? (double)width : vw;
                            vp.height = (vh > (double)height) ? (double)height : vh;
                            if (is_json_number_not_bool(vpd[@"znear"])) vp.znear = [vpd[@"znear"] doubleValue];
                            if (is_json_number_not_bool(vpd[@"zfar"])) vp.zfar = [vpd[@"zfar"] doubleValue];
                        }
                    }
                }
                [renc setViewport:vp];

                NSUInteger cullMode = 0;
                if (render[@"cull_mode"] && parse_json_uint(render[@"cull_mode"], &cullMode, YES) && cullMode <= 2) {
                    [renc setCullMode:(MTLCullMode)cullMode];
                }
                NSUInteger winding = 0;
                if (render[@"front_facing_winding"] && parse_json_uint(render[@"front_facing_winding"], &winding, YES) && winding <= 1) {
                    [renc setFrontFacingWinding:(MTLWinding)winding];
                }

                [renc setRenderPipelineState:rpso];

                for (NSDictionary *be in vBufs) {
                    [renc setVertexBuffer:be[@"buffer"] offset:[be[@"offset"] unsignedIntegerValue]
                                  atIndex:[be[@"index"] unsignedIntegerValue]];
                }
                for (NSDictionary *by in vBytes) {
                    NSData *data = by[@"data"];
                    if (data.length > 0) {
                        [renc setVertexBytes:data.bytes length:data.length atIndex:[by[@"index"] unsignedIntegerValue]];
                    }
                }
                for (NSDictionary *be in fBufs) {
                    [renc setFragmentBuffer:be[@"buffer"] offset:[be[@"offset"] unsignedIntegerValue]
                                    atIndex:[be[@"index"] unsignedIntegerValue]];
                }
                for (NSDictionary *by in fBytes) {
                    NSData *data = by[@"data"];
                    if (data.length > 0) {
                        [renc setFragmentBytes:data.bytes length:data.length atIndex:[by[@"index"] unsignedIntegerValue]];
                    }
                }
                if (@available(macOS 13.0, *)) {
                    for (NSDictionary *be in oBufs) {
                        [renc setObjectBuffer:be[@"buffer"] offset:[be[@"offset"] unsignedIntegerValue]
                                      atIndex:[be[@"index"] unsignedIntegerValue]];
                    }
                    for (NSDictionary *by in oBytes) {
                        NSData *data = by[@"data"];
                        if (data.length > 0) {
                            [renc setObjectBytes:data.bytes length:data.length atIndex:[by[@"index"] unsignedIntegerValue]];
                        }
                    }
                    for (NSDictionary *be in mBufs) {
                        [renc setMeshBuffer:be[@"buffer"] offset:[be[@"offset"] unsignedIntegerValue]
                                    atIndex:[be[@"index"] unsignedIntegerValue]];
                    }
                    for (NSDictionary *by in mBytes) {
                        NSData *data = by[@"data"];
                        if (data.length > 0) {
                            [renc setMeshBytes:data.bytes length:data.length atIndex:[by[@"index"] unsignedIntegerValue]];
                        }
                    }
                }

                MTLRenderStages allStages = MTLRenderStageVertex | MTLRenderStageFragment;
                if (@available(macOS 13.0, *)) {
                    if (isMesh) allStages |= MTLRenderStageObject | MTLRenderStageMesh;
                }
                for (NSDictionary *re in boundResources) {
                    [renc useResource:re[@"buffer"]
                                usage:(MTLResourceUsage)[re[@"usage"] unsignedIntegerValue]
                               stages:allStages];
                }
                for (NSDictionary *te in boundTextures) {
                    id<MTLTexture> tex = te[@"texture"];
                    if ([te[@"has_bind_index"] boolValue]) {
                        NSUInteger tidx = [te[@"bind_index"] unsignedIntegerValue];
                        [renc setFragmentTexture:tex atIndex:tidx];
                        [renc setVertexTexture:tex atIndex:tidx];
                    }
                    [renc useResource:tex
                                usage:(MTLResourceUsage)[te[@"resource_usage"] unsignedIntegerValue]
                               stages:allStages];
                }

                if (isPrimitives) {
                    [renc drawPrimitives:primType vertexStart:vStart vertexCount:vCount
                           instanceCount:instCount baseInstance:baseInst];
                } else if (isIndexed) {
                    [renc drawIndexedPrimitives:primType indexCount:idxCount indexType:idxType
                                    indexBuffer:idxBuf indexBufferOffset:idxOff
                                  instanceCount:instCount baseVertex:baseVertex baseInstance:baseInst];
                } else if (isMeshTG) {
                    if (@available(macOS 13.0, *)) {
                        [renc drawMeshThreadgroups:meshGrid
                       threadsPerObjectThreadgroup:objTpt
                         threadsPerMeshThreadgroup:meshTpt];
                    }
                } else if (isMeshThreads) {
                    if (@available(macOS 13.0, *)) {
                        [renc drawMeshThreads:meshGrid
                  threadsPerObjectThreadgroup:objTpt
                    threadsPerMeshThreadgroup:meshTpt];
                    }
                }

                [renc endEncoding];
                rencEnded = YES;
                activeRenc = nil;

                commit_and_wait_completed_fence(cmdBuf);
                if (cmdBuf.status != MTLCommandBufferStatusCompleted) {
                    completed = NO;
                    runErrMsg = cmdBuf.error ? cmdBuf.error.localizedDescription : @"GPU render command buffer failed";
                    break;
                }
            }
            if (!completed) break;

            NSMutableArray<NSDictionary *> *compactCur = repeatOutputs ? [NSMutableArray arrayWithCapacity:outputBufs.count + boundResources.count] : nil;
            NSString *fatalErr = nil;
            if (!collect_buffer_outputs(outputBufs, (nr == 0), (nr == 0) ? outputs : nil, compactCur,
                                        &completed, &runErrMsg, &fatalErr) ||
                !collect_resource_repeat_outputs(boundResources, compactCur, &fatalErr)) {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"error", fatalErr, @"", 0, 0, 0, @[], nil);
            }
            if (repeatOutputs && compactCur) [repeatOutputs addObject:compactCur];
        }
        uint64_t t1 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
        uint64_t elapsedNs = (t1 >= t0) ? (t1 - t0) : 0;

        (void)ownedTargets;
        return make_replay_response(completed, devName, gpuFamily, fnName,
                                    completed ? @"completed" : @"error", runErrMsg, @"",
                                    elapsedNs, 0, 0, outputs, repeatOutputs);
    } @catch (NSException *ex) {
        safe_end_render_encoding(activeRenc, rencEnded);
        return make_replay_response(NO, devName, gpuFamily, fnName, @"error",
                                    format_exception(ex), @"", 0, 0, 0, @[], nil);
    }
}

static NSDictionary *execute_replay_spec(id<MTLDevice> device, id<MTLCommandQueue> queue,
                                         AirleanLRUCache *libCache, AirleanLRUCache *psoCache,
                                         NSDictionary *spec) {
    NSString *devName = device.name ?: @"Unknown";
    NSString *gpuFamily = detect_apple_gpu_family(device);

    NSString *dispatchKind = nil, *dkErr = nil;
    if (!parse_dispatch_kind(spec[@"dispatch_kind"], @"threads", &dispatchKind, &dkErr)) {
        NSString *kName = [spec[@"kernel"] isKindOfClass:[NSString class]] ? (NSString *)spec[@"kernel"] : @"";
        return make_replay_response(NO, devName, gpuFamily, kName, @"error", dkErr, @"", 0, 0, 0, @[], nil);
    }

    NSString *fnName = @"";
    id kernelObj = spec[@"kernel"];
    if ([kernelObj isKindOfClass:[NSString class]] && [(NSString *)kernelObj length] > 0) {
        fnName = (NSString *)kernelObj;
    } else if (![dispatchKind isEqualToString:@"render"]) {
        return make_replay_response(NO, devName, gpuFamily, @"", @"error",
                                    @"replay spec requires non-empty string 'kernel'", @"", 0, 0, 0, @[], nil);
    }

    NSUInteger repeats = 1;
    id repObj = spec[@"repeats"];
    if (repObj && ![repObj isKindOfClass:[NSNull class]] &&
        (!parse_json_uint(repObj, &repeats, NO) || repeats > kMaxReplayRepeats)) {
        return make_replay_response(NO, devName, gpuFamily, fnName, @"error",
                                    [NSString stringWithFormat:@"'repeats' must be an integer in 1..%lu",
                                     (unsigned long)kMaxReplayRepeats], @"", 0, 0, 0, @[], nil);
    }

    NSUInteger nondetRepeats = 1;
    BOOL emitRepeatOutputs = NO;
    id ndObj = spec[@"nondet_repeats"];
    if (ndObj && ![ndObj isKindOfClass:[NSNull class]]) {
        if (!parse_json_uint(ndObj, &nondetRepeats, NO) || nondetRepeats > kMaxReplayRepeats) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error",
                                        [NSString stringWithFormat:@"'nondet_repeats' must be an integer in 1..%lu",
                                         (unsigned long)kMaxReplayRepeats], @"", 0, 0, 0, @[], nil);
        }
        emitRepeatOutputs = YES;
    }

    if ([dispatchKind isEqualToString:@"render"]) {
        return execute_render_replay(device, queue, libCache, spec, devName, gpuFamily, fnName,
                                     repeats, nondetRepeats, emitRepeatOutputs);
    }

    MTLSize grid, tg;
    if (!parse_json_size3(spec[@"grid"], &grid, MTLSizeMake(1, 1, 1))) {
        return make_replay_response(NO, devName, gpuFamily, fnName, @"error",
                                    @"invalid 'grid' (expected array of 1..3 positive integers)", @"", 0, 0, 0, @[], nil);
    }
    if (!parse_json_size3(spec[@"threadgroup"], &tg, MTLSizeMake(1, 1, 1))) {
        return make_replay_response(NO, devName, gpuFamily, fnName, @"error",
                                    @"invalid 'threadgroup' (expected array of 1..3 positive integers)", @"", 0, 0, 0, @[], nil);
    }

    id<MTLComputeCommandEncoder> activeEnc = nil;
    BOOL encEnded = YES;
    @try {
        NSString *err = nil;
        id<MTLComputePipelineState> pso = nil;
        if (!build_compute_pipeline_cached(device, libCache, psoCache, spec, fnName, grid, tg, &pso, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }

        NSMutableArray<NSDictionary *> *boundBuffers = [NSMutableArray array];
        if (!parse_bound_buffers(device, spec[@"buffers"], 0, 1, boundBuffers, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }
        NSMutableArray<NSMutableDictionary *> *boundBytes = [NSMutableArray array];
        if (!parse_bound_bytes(spec[@"bytes_args"], (NSMutableArray<NSDictionary *> *)boundBytes, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }
        NSMutableArray<NSDictionary *> *boundResources = [NSMutableArray array];
        if (!parse_bound_resources(device, spec[@"resources"], boundResources, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }
        NSMutableArray<NSDictionary *> *boundTextures = [NSMutableArray array];
        if (!parse_bound_textures(device, spec[@"textures"], boundBuffers, boundResources, boundTextures, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }
        if (!apply_pointer_fixups(spec[@"pointer_fixups"], boundBuffers, boundBytes, boundResources, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }
        if (!apply_texture_fixups(spec[@"texture_fixups"], boundBuffers, boundBytes, boundResources, boundTextures, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }
        NSMutableArray<NSDictionary *> *tgMemList = [NSMutableArray array];
        if (!parse_threadgroup_memory(device, pso, spec[@"threadgroup_memory"], tgMemList, &err)) {
            return make_replay_response(NO, devName, gpuFamily, fnName, @"error", err, @"", 0, 0, 0, @[], nil);
        }

        // Snapshot buffers + resources after before/data/fixups when nondet_repeats > 1.
        NSMutableArray<NSDictionary *> *allMutable = [NSMutableArray arrayWithCapacity:boundBuffers.count + boundResources.count];
        [allMutable addObjectsFromArray:boundBuffers];
        [allMutable addObjectsFromArray:boundResources];
        NSArray<NSData *> *initSnaps = (nondetRepeats > 1) ? snapshot_buffer_entries(allMutable) : nil;

        NSMutableArray<NSDictionary *> *outputs = [NSMutableArray arrayWithCapacity:boundBuffers.count];
        NSMutableArray<NSArray<NSDictionary *> *> *repeatOutputs = emitRepeatOutputs ? [NSMutableArray arrayWithCapacity:nondetRepeats] : nil;

        uint64_t t0 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
        BOOL completed = YES;
        NSString *runErrMsg = @"";

        for (NSUInteger nr = 0; nr < nondetRepeats; nr++) {
            if (nr > 0) {
                if ((initSnaps && !restore_buffer_entries(allMutable, initSnaps, &err)) ||
                    !reset_standalone_textures(boundTextures, &err)) {
                    completed = NO;
                    runErrMsg = err ?: @"failed to restore initial snapshots";
                    break;
                }
            }
            for (NSUInteger r = 0; r < repeats; r++) {
                id<MTLCommandBuffer> cmdBuf = [queue commandBuffer];
                if (!encode_compute_dispatch(cmdBuf, pso, boundBuffers, boundBytes, boundResources,
                                             boundTextures, tgMemList, dispatchKind, grid, tg,
                                             &activeEnc, &encEnded)) {
                    completed = NO;
                    runErrMsg = @"failed to create command buffer or compute encoder";
                    break;
                }
                commit_and_wait_completed_fence(cmdBuf);
                if (cmdBuf.status != MTLCommandBufferStatusCompleted) {
                    completed = NO;
                    runErrMsg = cmdBuf.error ? cmdBuf.error.localizedDescription : @"GPU command buffer failed";
                    break;
                }
            }
            if (!completed) break;

            NSMutableArray<NSDictionary *> *compactCur = repeatOutputs ? [NSMutableArray arrayWithCapacity:boundBuffers.count + boundResources.count] : nil;
            NSString *fatalErr = nil;
            if (!collect_buffer_outputs(boundBuffers, (nr == 0), (nr == 0) ? outputs : nil, compactCur,
                                        &completed, &runErrMsg, &fatalErr) ||
                !collect_resource_repeat_outputs(boundResources, compactCur, &fatalErr)) {
                return make_replay_response(NO, devName, gpuFamily, fnName, @"error", fatalErr, @"", 0, 0, 0, @[], nil);
            }
            if (repeatOutputs && compactCur) [repeatOutputs addObject:compactCur];
        }
        uint64_t t1 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
        uint64_t elapsedNs = (t1 >= t0) ? (t1 - t0) : 0;

        return make_replay_response(completed, devName, gpuFamily, fnName,
                                    completed ? @"completed" : @"error", runErrMsg, @"",
                                    elapsedNs, pso.maxTotalThreadsPerThreadgroup,
                                    pso.threadExecutionWidth, outputs, repeatOutputs);
    } @catch (NSException *ex) {
        safe_end_encoding(activeEnc, encEnded);
        return make_replay_response(NO, devName, gpuFamily, fnName, @"error",
                                    format_exception(ex), @"", 0, 0, 0, @[], nil);
    }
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
    id<MTLCommandQueue> queue = [device newCommandQueue];
    if (!queue) return emit_replay_error(device.name ?: @"Unknown", detect_apple_gpu_family(device), @"",
                                         @"failed to create command queue", nil, 1);

    NSDictionary *res = execute_replay_spec(device, queue, nil, nil, spec);
    print_json(res);
    return [res[@"ok"] boolValue] ? 0 : 1;
}

static int cmd_serve_worker(void) {
    // Isolate protocol framing onto a dedicated fd BEFORE initializing Metal so stray
    // framework stdout writes redirect to stderr and can NEVER corrupt NDJSON framing.
    int protoFd = dup(STDOUT_FILENO);
    if (protoFd < 0) return 1;
    int protoFlags = fcntl(protoFd, F_GETFD);
    if (protoFlags >= 0) (void)fcntl(protoFd, F_SETFD, protoFlags | FD_CLOEXEC);
    if (dup2(STDERR_FILENO, STDOUT_FILENO) < 0) {
        close(protoFd);
        return 1;
    }
    FILE *protoOut = fdopen(protoFd, "w");
    if (!protoOut) {
        close(protoFd);
        return 1;
    }

    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    id<MTLCommandQueue> queue = device ? [device newCommandQueue] : nil;
    AirleanLRUCache *libCache = [[AirleanLRUCache alloc] initWithCapacity:kServeLibCacheCap];
    AirleanLRUCache *psoCache = [[AirleanLRUCache alloc] initWithCapacity:kServePsoCacheCap];

    // Flush startup diagnostics (e.g. Metal API/GPU Validation Enabled banner) with
    // explicit stderr barrier 0 before signaling ready on protoOut.
    fflush(stdout);
    fprintf(stderr, "\n__AIRLEAN_STDERR_END_0__\n");
    fflush(stderr);
    fputs("{\"ready\":true}\n", protoOut);
    fflush(protoOut);

    char *line = NULL;
    size_t cap = 0;
    uint64_t reqSeq = 0;
    for (;;) {
        errno = 0;
        ssize_t nread = getline(&line, &cap, stdin);
        if (nread < 0) break;
        @autoreleasepool {
            while (nread > 0 && (line[nread - 1] == '\n' || line[nread - 1] == '\r')) nread--;
            if (nread == 0) continue;
            reqSeq++;
            NSDictionary *res = nil;
            if ((uint64_t)nread > kMaxSpecFileBytes) {
                res = make_replay_response(NO, device ? (device.name ?: @"") : @"",
                                           device ? detect_apple_gpu_family(device) : @"",
                                           @"", @"error", @"serve request exceeds maximum size",
                                           @"", 0, 0, 0, @[], nil);
            } else if (!device || !queue) {
                res = make_replay_response(NO, @"", @"", @"", @"error",
                                           @"no default MTLDevice or command queue available",
                                           @"", 0, 0, 0, @[], nil);
            } else {
                NSData *lineData = [NSData dataWithBytesNoCopy:line length:(NSUInteger)nread freeWhenDone:NO];
                NSError *parseErr = nil;
                id specObj = [NSJSONSerialization JSONObjectWithData:lineData options:0 error:&parseErr];
                if (![specObj isKindOfClass:[NSDictionary class]]) {
                    res = make_replay_response(NO, device.name ?: @"Unknown", detect_apple_gpu_family(device),
                                               @"", @"error",
                                               parseErr ? parseErr.localizedDescription : @"serve request must be a JSON object",
                                               @"", 0, 0, 0, @[], nil);
                } else {
                    res = execute_replay_spec(device, queue, libCache, psoCache, (NSDictionary *)specObj);
                }
            }
            fflush(stdout);
            fprintf(stderr, "\n__AIRLEAN_STDERR_END_%llu__\n", (unsigned long long)reqSeq);
            fflush(stderr);
            print_json_to(protoOut, res);
        }
    }
    free(line);
    fflush(stdout);
    fflush(stderr);
    fflush(protoOut);
    fclose(protoOut);
    return 0;
}

static BOOL set_fd_cloexec_nonblock(int fd, BOOL nonblock) {
    int flags = fcntl(fd, F_GETFD);
    if (flags < 0 || fcntl(fd, F_SETFD, flags | FD_CLOEXEC) < 0) return NO;
    if (nonblock) {
        int fl = fcntl(fd, F_GETFL);
        if (fl < 0 || fcntl(fd, F_SETFL, fl | O_NONBLOCK) < 0) return NO;
    }
    return YES;
}

static BOOL spawn_serve_worker(const char *argv0, BOOL shaderValidation,
                               pid_t *outPid, int *outReqFd, int *outRespFd, int *outErrFd,
                               NSString **outErr) {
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
        *outErr = @"failed to locate airlean-metal-host executable for --serve worker";
        return NO;
    }

    int reqPipe[2] = { -1, -1 }, respPipe[2] = { -1, -1 }, errPipe[2] = { -1, -1 };
    if (pipe(reqPipe) != 0) {
        *outErr = [NSString stringWithFormat:@"pipe(req) failed: %s", strerror(errno)];
        return NO;
    }
    if (pipe(respPipe) != 0) {
        int saved = errno;
        close(reqPipe[0]); close(reqPipe[1]);
        *outErr = [NSString stringWithFormat:@"pipe(resp) failed: %s", strerror(saved)];
        return NO;
    }
    if (pipe(errPipe) != 0) {
        int saved = errno;
        close(reqPipe[0]); close(reqPipe[1]);
        close(respPipe[0]); close(respPipe[1]);
        *outErr = [NSString stringWithFormat:@"pipe(err) failed: %s", strerror(saved)];
        return NO;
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
    if (shaderValidation) {
        [envList addObjectsFromArray:@[
            @"MTL_SHADER_VALIDATION=1",
            @"MTL_DEBUG_LAYER=1",
            @"MTL_DEBUG_LAYER_ERROR_MODE=nslog",
            @"MTL_SHADER_VALIDATION_REPORT_TO_STDERR=1",
            [NSString stringWithFormat:@"%s=1", kShaderValReexecEnv],
        ]];
    }

    const char *rawArgv[2] = { exeUtf8, "--serve-worker" };
    char **spawnArgv = dup_argv(2, rawArgv);
    char **spawnEnvp = dup_nsstrings(envList);
    if (!spawnArgv || !spawnEnvp) {
        free_cstr_array(spawnArgv); free_cstr_array(spawnEnvp);
        close(reqPipe[0]); close(reqPipe[1]);
        close(respPipe[0]); close(respPipe[1]);
        close(errPipe[0]); close(errPipe[1]);
        *outErr = @"out of memory preparing --serve worker spawn";
        return NO;
    }

    posix_spawn_file_actions_t actions;
    int faRc = posix_spawn_file_actions_init(&actions);
    if (faRc != 0) {
        free_cstr_array(spawnArgv); free_cstr_array(spawnEnvp);
        close(reqPipe[0]); close(reqPipe[1]);
        close(respPipe[0]); close(respPipe[1]);
        close(errPipe[0]); close(errPipe[1]);
        *outErr = [NSString stringWithFormat:@"posix_spawn_file_actions_init failed: %s", strerror(faRc)];
        return NO;
    }
    if (reqPipe[0] != STDIN_FILENO) faRc = posix_spawn_file_actions_adddup2(&actions, reqPipe[0], STDIN_FILENO);
    if (faRc == 0 && respPipe[1] != STDOUT_FILENO) faRc = posix_spawn_file_actions_adddup2(&actions, respPipe[1], STDOUT_FILENO);
    if (faRc == 0 && errPipe[1] != STDERR_FILENO) faRc = posix_spawn_file_actions_adddup2(&actions, errPipe[1], STDERR_FILENO);
    int allFds[6] = { reqPipe[0], reqPipe[1], respPipe[0], respPipe[1], errPipe[0], errPipe[1] };
    for (int i = 0; faRc == 0 && i < 6; i++) {
        if (allFds[i] != STDIN_FILENO && allFds[i] != STDOUT_FILENO && allFds[i] != STDERR_FILENO) {
            faRc = posix_spawn_file_actions_addclose(&actions, allFds[i]);
        }
    }
    if (faRc != 0) {
        posix_spawn_file_actions_destroy(&actions);
        free_cstr_array(spawnArgv); free_cstr_array(spawnEnvp);
        close(reqPipe[0]); close(reqPipe[1]);
        close(respPipe[0]); close(respPipe[1]);
        close(errPipe[0]); close(errPipe[1]);
        *outErr = [NSString stringWithFormat:@"posix_spawn_file_actions setup failed: %s", strerror(faRc)];
        return NO;
    }

    posix_spawnattr_t attr;
    int attrRc = posix_spawnattr_init(&attr);
    if (attrRc != 0) {
        posix_spawn_file_actions_destroy(&actions);
        free_cstr_array(spawnArgv); free_cstr_array(spawnEnvp);
        close(reqPipe[0]); close(reqPipe[1]);
        close(respPipe[0]); close(respPipe[1]);
        close(errPipe[0]); close(errPipe[1]);
        *outErr = [NSString stringWithFormat:@"posix_spawnattr_init failed: %s", strerror(attrRc)];
        return NO;
    }
    attrRc = posix_spawnattr_setflags(&attr, POSIX_SPAWN_SETPGROUP);
    if (attrRc == 0) attrRc = posix_spawnattr_setpgroup(&attr, 0);
    if (attrRc != 0) {
        posix_spawnattr_destroy(&attr);
        posix_spawn_file_actions_destroy(&actions);
        free_cstr_array(spawnArgv); free_cstr_array(spawnEnvp);
        close(reqPipe[0]); close(reqPipe[1]);
        close(respPipe[0]); close(respPipe[1]);
        close(errPipe[0]); close(errPipe[1]);
        *outErr = [NSString stringWithFormat:@"posix_spawnattr setup failed: %s", strerror(attrRc)];
        return NO;
    }

    pid_t pid = 0;
    int rc = posix_spawn(&pid, spawnArgv[0], &actions, &attr, spawnArgv, spawnEnvp);
    posix_spawnattr_destroy(&attr);
    posix_spawn_file_actions_destroy(&actions);
    free_cstr_array(spawnArgv);
    free_cstr_array(spawnEnvp);
    close(reqPipe[0]);
    close(respPipe[1]);
    close(errPipe[1]);
    if (rc != 0) {
        close(reqPipe[1]); close(respPipe[0]); close(errPipe[0]);
        *outErr = [NSString stringWithFormat:@"posix_spawn failed for --serve worker: %s", strerror(rc)];
        return NO;
    }

    if (!set_fd_cloexec_nonblock(reqPipe[1], YES) ||
        !set_fd_cloexec_nonblock(respPipe[0], YES) ||
        !set_fd_cloexec_nonblock(errPipe[0], YES)) {
        close(reqPipe[1]); close(respPipe[0]); close(errPipe[0]);
        int st = 0;
        terminate_pg_and_wait(pid, &st);
        *outErr = @"failed to configure non-blocking serve pipes";
        return NO;
    }

    *outPid = pid;
    *outReqFd = reqPipe[1];
    *outRespFd = respPipe[0];
    *outErrFd = errPipe[0];
    return YES;
}

static void drain_fd_nonblock(int *fdPtr, NSMutableData *dest, NSUInteger maxBytes,
                              BOOL *truncatedOut, BOOL *eofOut) {
    if (*fdPtr < 0) return;
    char buf[4096];
    for (;;) {
        ssize_t n = read(*fdPtr, buf, sizeof(buf));
        if (n > 0) {
            if (dest.length < maxBytes) {
                NSUInteger avail = maxBytes - dest.length;
                NSUInteger toAppend = ((NSUInteger)n < avail) ? (NSUInteger)n : avail;
                [dest appendBytes:buf length:toAppend];
                if (toAppend < (NSUInteger)n) {
                    *truncatedOut = YES;
                    break;
                }
            } else {
                *truncatedOut = YES;
                break;
            }
        } else if (n == 0) {
            close(*fdPtr);
            *fdPtr = -1;
            *eofOut = YES;
            break;
        } else if (errno == EINTR) {
            continue;
        } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
            break;
        } else {
            close(*fdPtr);
            *fdPtr = -1;
            *eofOut = YES;
            break;
        }
    }
}

static void drain_fd_until_eof(int *fdPtr, NSMutableData *dest, NSUInteger maxBytes,
                               BOOL *truncatedOut, uint64_t deadline) {
    BOOL eof = NO;
    while (*fdPtr >= 0 && !eof && !*truncatedOut) {
        drain_fd_nonblock(fdPtr, dest, maxBytes, truncatedOut, &eof);
        if (*fdPtr < 0 || eof || *truncatedOut) break;
        uint64_t now = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW);
        if (now >= deadline) break;
        uint64_t remMs = (deadline - now) / 1000000ULL;
        int waitMs = (remMs > 100ULL) ? 100 : (int)(remMs > 0 ? remMs : 1);
        struct pollfd pfd = { *fdPtr, POLLIN, 0 };
        int pr = poll(&pfd, 1, waitMs);
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }
    }
}

static NSData *make_stderr_sentinel_data(uint64_t reqSeq) {
    NSString *s = [NSString stringWithFormat:@"\n__AIRLEAN_STDERR_END_%llu__\n", (unsigned long long)reqSeq];
    return [s dataUsingEncoding:NSUTF8StringEncoding];
}

static BOOL strip_stderr_sentinel(NSMutableData *errData, NSData *sentinel) {
    if (!errData || !sentinel || sentinel.length == 0 || errData.length < sentinel.length) return NO;
    NSRange r = [errData rangeOfData:sentinel options:0 range:NSMakeRange(0, errData.length)];
    if (r.location == NSNotFound) return NO;
    BOOL hasBefore = (r.location > 0);
    BOOL hasAfter = (r.location + r.length < errData.length);
    if (hasBefore && hasAfter) {
        const uint8_t *bytes = (const uint8_t *)errData.bytes;
        if (bytes[r.location - 1] != '\n') {
            const char nl = '\n';
            [errData replaceBytesInRange:r withBytes:&nl length:1];
            return YES;
        }
    }
    [errData replaceBytesInRange:r withBytes:NULL length:0];
    return YES;
}

static BOOL drain_fd_until_sentinel(int *fdPtr, NSMutableData *dest, NSUInteger maxBytes,
                                    NSData *sentinel, BOOL *truncatedOut, BOOL *eofOut,
                                    uint64_t deadline) {
    for (;;) {
        if (dest.length >= sentinel.length) {
            NSRange r = [dest rangeOfData:sentinel options:0 range:NSMakeRange(0, dest.length)];
            if (r.location != NSNotFound) return YES;
        }
        if (*fdPtr < 0 || *eofOut || *truncatedOut) break;
        drain_fd_nonblock(fdPtr, dest, maxBytes, truncatedOut, eofOut);
        if (dest.length >= sentinel.length) {
            NSRange r = [dest rangeOfData:sentinel options:0 range:NSMakeRange(0, dest.length)];
            if (r.location != NSNotFound) return YES;
        }
        if (*fdPtr < 0 || *eofOut || *truncatedOut) break;
        uint64_t now = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW);
        if (now >= deadline) break;
        uint64_t remMs = (deadline - now) / 1000000ULL;
        int waitMs = (remMs > 100ULL) ? 100 : (int)(remMs > 0 ? remMs : 1);
        struct pollfd pfd = { *fdPtr, POLLIN, 0 };
        int pr = poll(&pfd, 1, waitMs);
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }
    }
    return NO;
}

static BOOL wait_worker_ready_handshake(pid_t pid, int *reqFd, int *respFd, int *errFd,
                                        NSMutableData *respCarry, NSString **outErr) {
    uint64_t deadline = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) + 30000000000ULL;
    NSMutableData *startupErr = [NSMutableData data];
    BOOL respEof = NO, errEof = NO, respTrunc = NO, errTrunc = NO;
    NSUInteger nlIdx = NSNotFound;

    while (!respEof && !respTrunc && !errTrunc && !g_serve_stop) {
        const uint8_t *rb = (const uint8_t *)respCarry.bytes;
        for (NSUInteger i = 0; i < respCarry.length; i++) {
            if (rb[i] == '\n') { nlIdx = i; break; }
        }
        if (nlIdx != NSNotFound) break;

        uint64_t now = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW);
        if (now >= deadline) break;
        uint64_t remMs = (deadline - now) / 1000000ULL;
        int waitMs = (remMs > 200ULL) ? 200 : (int)(remMs > 0 ? remMs : 1);

        struct pollfd pfds[2];
        nfds_t nfds = 0;
        int idxResp = -1, idxErr = -1;
        if (*respFd >= 0 && !respEof) {
            idxResp = (int)nfds;
            pfds[nfds++] = (struct pollfd){ *respFd, POLLIN, 0 };
        }
        if (*errFd >= 0 && !errEof && !errTrunc) {
            idxErr = (int)nfds;
            pfds[nfds++] = (struct pollfd){ *errFd, POLLIN, 0 };
        }
        if (nfds == 0) break;
        int pr = poll(pfds, nfds, waitMs);
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (idxResp >= 0 && (pfds[idxResp].revents & (POLLIN | POLLHUP | POLLERR))) {
            drain_fd_nonblock(respFd, respCarry, kMaxReexecOutputBytes, &respTrunc, &respEof);
        }
        if (idxErr >= 0 && (pfds[idxErr].revents & (POLLIN | POLLHUP | POLLERR))) {
            drain_fd_nonblock(errFd, startupErr, kMaxReexecOutputBytes, &errTrunc, &errEof);
        }
    }

    if (nlIdx == NSNotFound) {
        if (*reqFd >= 0) { close(*reqFd); *reqFd = -1; }
        if (*respFd >= 0) { close(*respFd); *respFd = -1; }
        if (*errFd >= 0) { close(*errFd); *errFd = -1; }
        int st = 0;
        terminate_pg_and_wait(pid, &st);
        [respCarry setLength:0];
        *outErr = errTrunc
            ? @"serve worker startup stderr exceeded 16 MiB limit"
            : @"serve worker failed to complete startup ready handshake";
        return NO;
    }

    // Explicitly validate the ready handshake JSON line: must be {"ready": true}.
    NSUInteger lineLen = nlIdx;
    const uint8_t *rbBytes = (const uint8_t *)respCarry.bytes;
    while (lineLen > 0 && rbBytes[lineLen - 1] == '\r') lineLen--;
    NSData *readyLineData = [respCarry subdataWithRange:NSMakeRange(0, lineLen)];
    id readyParsed = (readyLineData.length > 0)
        ? [NSJSONSerialization JSONObjectWithData:readyLineData options:0 error:nil]
        : nil;
    BOOL readyOk = [readyParsed isKindOfClass:[NSDictionary class]] &&
                   is_json_bool(((NSDictionary *)readyParsed)[@"ready"]) &&
                   [(NSNumber *)((NSDictionary *)readyParsed)[@"ready"] boolValue];
    if (!readyOk) {
        if (*reqFd >= 0) { close(*reqFd); *reqFd = -1; }
        if (*respFd >= 0) { close(*respFd); *respFd = -1; }
        if (*errFd >= 0) { close(*errFd); *errFd = -1; }
        int st = 0;
        terminate_pg_and_wait(pid, &st);
        [respCarry setLength:0];
        *outErr = @"serve worker sent invalid ready handshake";
        return NO;
    }

    NSUInteger consume = nlIdx + 1;
    if (consume < respCarry.length) {
        NSData *tail = [respCarry subdataWithRange:NSMakeRange(consume, respCarry.length - consume)];
        [respCarry setData:tail];
    } else {
        [respCarry setLength:0];
    }

    // Drain startup stderr through barrier 0 so startup banners can never bleed into Request 1.
    NSData *startupSentinel = make_stderr_sentinel_data(0);
    uint64_t sentDeadline = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) + 2000000000ULL;
    if (sentDeadline > deadline) sentDeadline = deadline;
    BOOL sawStartupSentinel = drain_fd_until_sentinel(errFd, startupErr, kMaxReexecOutputBytes,
                                                      startupSentinel, &errTrunc, &errEof, sentDeadline);
    if (!sawStartupSentinel || errTrunc) {
        if (*reqFd >= 0) { close(*reqFd); *reqFd = -1; }
        if (*respFd >= 0) { close(*respFd); *respFd = -1; }
        if (*errFd >= 0) { close(*errFd); *errFd = -1; }
        int st = 0;
        terminate_pg_and_wait(pid, &st);
        [respCarry setLength:0];
        *outErr = errTrunc
            ? @"serve worker startup stderr exceeded 16 MiB limit"
            : @"serve worker failed to flush startup stderr barrier";
        return NO;
    }
    drain_fd_nonblock(errFd, startupErr, kMaxReexecOutputBytes, &errTrunc, &errEof);
    return YES;
}

static int cmd_serve(const char *argv0, BOOL shaderValidation) {
    signal(SIGPIPE, SIG_IGN);
    g_serve_stop = 0;
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = handle_serve_stop_signal;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = 0;
    sigaction(SIGTERM, &sa, NULL);
    sigaction(SIGINT, &sa, NULL);

    pid_t workerPid = 0;
    uint64_t workerReqSeq = 0;
    int reqFd = -1, respFd = -1, errFd = -1;
    NSMutableData *respCarry = [NSMutableData data];

    char *line = NULL;
    size_t cap = 0;
    for (;;) {
        if (g_serve_stop) break;
        errno = 0;
        ssize_t nread = getline(&line, &cap, stdin);
        if (nread < 0) break;
        @autoreleasepool {
            while (nread > 0 && (line[nread - 1] == '\n' || line[nread - 1] == '\r')) nread--;
            if (nread == 0) continue;
            if ((uint64_t)nread > kMaxSpecFileBytes) {
                print_json(make_replay_response(NO, @"", @"", @"", @"error",
                                                @"serve request exceeds maximum size", @"", 0, 0, 0, @[], nil));
                continue;
            }

            // Before dispatching Request N+1, verify existing worker is healthy and has ZERO
            // stray async stderr bytes queued between dispatches; if anything arrived, recycle immediately!
            if (workerPid > 0) {
                int st = 0;
                pid_t dead = waitpid(workerPid, &st, WNOHANG);
                if (dead == workerPid || dead < 0) {
                    if (reqFd >= 0) { close(reqFd); reqFd = -1; }
                    if (respFd >= 0) { close(respFd); respFd = -1; }
                    if (errFd >= 0) { close(errFd); errFd = -1; }
                    workerPid = 0;
                    workerReqSeq = 0;
                    [respCarry setLength:0];
                } else {
                    NSMutableData *strayErr = [NSMutableData data];
                    BOOL strayTrunc = NO, strayEof = NO;
                    drain_fd_nonblock(&errFd, strayErr, 4096, &strayTrunc, &strayEof);
                    if (strayErr.length > 0 || strayTrunc || strayEof || errFd < 0 || respFd < 0 || reqFd < 0) {
                        if (strayErr.length > 0 || strayTrunc) {
                            fprintf(stderr,
                                    "airlean-metal-host --serve: recycling worker pid %d after %lu stray inter-dispatch stderr byte(s)%s\n",
                                    (int)workerPid, (unsigned long)strayErr.length,
                                    strayTrunc ? " (truncated)" : "");
                            fflush(stderr);
                        }
                        if (reqFd >= 0) { close(reqFd); reqFd = -1; }
                        if (respFd >= 0) { close(respFd); respFd = -1; }
                        if (errFd >= 0) { close(errFd); errFd = -1; }
                        BOOL reapTimedOut = NO;
                        pid_t w = waitpid_with_timeout(workerPid, 2.0, &st, &reapTimedOut);
                        if (!reapTimedOut && w <= 0) {
                            terminate_pg_and_wait(workerPid, &st);
                        }
                        workerPid = 0;
                        workerReqSeq = 0;
                        [respCarry setLength:0];
                    }
                }
            }

            if (workerPid <= 0) {
                NSString *spawnErr = nil;
                [respCarry setLength:0];
                workerReqSeq = 0;
                if (!spawn_serve_worker(argv0, shaderValidation, &workerPid, &reqFd, &respFd, &errFd, &spawnErr) ||
                    !wait_worker_ready_handshake(workerPid, &reqFd, &respFd, &errFd, respCarry, &spawnErr)) {
                    workerPid = 0;
                    workerReqSeq = 0;
                    print_json(make_replay_response(NO, @"", @"", @"", @"error",
                                                    spawnErr ?: @"failed to spawn --serve worker",
                                                    @"", 0, 0, 0, @[], nil));
                    continue;
                }
            }

            double timeoutSec = kDefaultReplayTimeoutSec;
            const char *timeoutEnv = getenv("AIRLEAN_REPLAY_TIMEOUT_SEC");
            if (timeoutEnv && *timeoutEnv) {
                double parsed = 0.0;
                if (parse_pos_double_arg(timeoutEnv, &parsed, 3600.0)) timeoutSec = parsed;
            }
            uint64_t deadline = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) + (uint64_t)(timeoutSec * 1e9);

            workerReqSeq++;
            NSData *sentinelData = make_stderr_sentinel_data(workerReqSeq);

            NSMutableData *reqPayload = [NSMutableData dataWithCapacity:(NSUInteger)nread + 1];
            [reqPayload appendBytes:line length:(NSUInteger)nread];
            const char nl = '\n';
            [reqPayload appendBytes:&nl length:1];

            NSMutableData *errData = [NSMutableData data];
            NSUInteger reqSent = 0;
            BOOL reqFailed = NO, respEof = NO, errEof = NO;
            BOOL respTruncated = NO, errTruncated = NO, timedOut = NO;
            NSString *ioErrMsg = nil;
            NSUInteger nlIdx = NSNotFound;

            while (!reqFailed && !respTruncated && !errTruncated && !timedOut && !g_serve_stop) {
                if (reqSent == reqPayload.length) {
                    const uint8_t *rb = (const uint8_t *)respCarry.bytes;
                    for (NSUInteger i = 0; i < respCarry.length; i++) {
                        if (rb[i] == '\n') { nlIdx = i; break; }
                    }
                    if (nlIdx != NSNotFound) break;
                    if (respEof) break;
                }

                uint64_t now = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW);
                if (now >= deadline) { timedOut = YES; break; }
                uint64_t remNs = deadline - now;
                int waitMs = (remNs / 1000000ULL > (uint64_t)INT_MAX) ? INT_MAX : (int)(remNs / 1000000ULL);
                if (waitMs < 1) waitMs = 1;

                struct pollfd pfds[3];
                nfds_t nfds = 0;
                int idxReq = -1, idxResp = -1, idxErr = -1;
                if (reqSent < reqPayload.length && reqFd >= 0) {
                    idxReq = (int)nfds;
                    pfds[nfds++] = (struct pollfd){ reqFd, POLLOUT, 0 };
                }
                if (respFd >= 0 && !respEof) {
                    idxResp = (int)nfds;
                    pfds[nfds++] = (struct pollfd){ respFd, POLLIN, 0 };
                }
                if (errFd >= 0 && !errEof) {
                    idxErr = (int)nfds;
                    pfds[nfds++] = (struct pollfd){ errFd, POLLIN, 0 };
                }
                if (nfds == 0) break;

                int pr = poll(pfds, nfds, waitMs);
                if (pr < 0) {
                    if (errno == EINTR) continue;
                    reqFailed = YES;
                    ioErrMsg = [NSString stringWithFormat:@"poll failed on serve worker: %s", strerror(errno)];
                    break;
                }
                if (pr == 0) { timedOut = YES; break; }

                if (idxReq >= 0 && (pfds[idxReq].revents & (POLLOUT | POLLERR | POLLHUP))) {
                    const uint8_t *src = (const uint8_t *)reqPayload.bytes + reqSent;
                    NSUInteger rem = reqPayload.length - reqSent;
                    ssize_t nw = write(reqFd, src, rem);
                    if (nw > 0) {
                        reqSent += (NSUInteger)nw;
                    } else if (nw < 0 && errno != EINTR && errno != EAGAIN && errno != EWOULDBLOCK) {
                        reqFailed = YES;
                        ioErrMsg = [NSString stringWithFormat:@"write to serve worker failed: %s", strerror(errno)];
                    }
                }
                if (idxResp >= 0 && (pfds[idxResp].revents & (POLLIN | POLLHUP | POLLERR))) {
                    drain_fd_nonblock(&respFd, respCarry, kMaxReexecOutputBytes, &respTruncated, &respEof);
                }
                if (idxErr >= 0 && (pfds[idxErr].revents & (POLLIN | POLLHUP | POLLERR))) {
                    drain_fd_nonblock(&errFd, errData, kMaxReexecOutputBytes, &errTruncated, &errEof);
                }
            }

            if (g_serve_stop) break;

            if (timedOut || respTruncated || errTruncated || reqFailed || nlIdx == NSNotFound) {
                if (reqFd >= 0) { close(reqFd); reqFd = -1; }
                if (!timedOut && !respTruncated && !errTruncated && errFd >= 0) {
                    uint64_t drainDeadline = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) + 5000000000ULL;
                    if (drainDeadline > deadline) drainDeadline = deadline;
                    drain_fd_until_eof(&errFd, errData, kMaxReexecOutputBytes, &errTruncated, drainDeadline);
                } else if (errFd >= 0) {
                    drain_fd_nonblock(&errFd, errData, kMaxReexecOutputBytes, &errTruncated, &errEof);
                }
                (void)strip_stderr_sentinel(errData, sentinelData);
                if (respFd >= 0) { close(respFd); respFd = -1; }
                if (errFd >= 0) { close(errFd); errFd = -1; }
                int status = 0;
                if (workerPid > 0) {
                    terminate_pg_and_wait(workerPid, &status);
                    workerPid = 0;
                    workerReqSeq = 0;
                }
                [respCarry setLength:0];

                NSString *errStr = utf8_or_latin1(errData);
                NSString *failMsg = nil;
                if (timedOut) {
                    failMsg = [NSString stringWithFormat:@"serve worker timed out after %.0fs", timeoutSec];
                } else if (respTruncated) {
                    failMsg = @"serve worker stdout exceeded 16 MiB limit";
                } else if (errTruncated) {
                    NSMutableDictionary *d = [make_replay_response(NO, @"", @"", @"", @"error",
                                                                   @"serve worker stderr exceeded 16 MiB limit",
                                                                   errStr, 0, 0, 0, @[], nil) mutableCopy];
                    d[@"stderr_truncated"] = @YES;
                    print_json(d);
                    continue;
                } else if (WIFSIGNALED(status)) {
                    failMsg = [NSString stringWithFormat:@"serve worker terminated by signal %d", WTERMSIG(status)];
                } else if (WIFEXITED(status) && WEXITSTATUS(status) != 0) {
                    failMsg = [NSString stringWithFormat:@"serve worker exited with code %d", WEXITSTATUS(status)];
                } else {
                    failMsg = ioErrMsg ?: @"serve worker closed stdout unexpectedly (EOF)";
                }
                print_json(make_replay_response(NO, @"", @"", @"", @"error", failMsg, errStr, 0, 0, 0, @[], nil));
                continue;
            }

            // Extract one NDJSON response line from respCarry.
            NSData *respLineData = [respCarry subdataWithRange:NSMakeRange(0, nlIdx)];
            NSUInteger consume = nlIdx + 1;
            if (consume < respCarry.length) {
                NSData *tail = [respCarry subdataWithRange:NSMakeRange(consume, respCarry.length - consume)];
                [respCarry setData:tail];
            } else {
                [respCarry setLength:0];
            }

            // Synchronize stderr for Request N by draining until the per-dispatch sentinel arrives.
            // Once a complete JSON response line has been received, grant a dedicated 2.0s
            // post-response budget independent of the execution deadline.
            uint64_t sentDeadline = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) + 2000000000ULL;
            BOOL sawSentinel = drain_fd_until_sentinel(&errFd, errData, kMaxReexecOutputBytes,
                                                       sentinelData, &errTruncated, &errEof, sentDeadline);
            if (sawSentinel) {
                drain_fd_nonblock(&errFd, errData, kMaxReexecOutputBytes, &errTruncated, &errEof);
                (void)strip_stderr_sentinel(errData, sentinelData);
            }

            id parsed = (respLineData.length > 0)
                ? [NSJSONSerialization JSONObjectWithData:respLineData options:0 error:nil]
                : nil;
            if (![parsed isKindOfClass:[NSDictionary class]]) {
                if (reqFd >= 0) { close(reqFd); reqFd = -1; }
                uint64_t drainDeadline = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) + 2000000000ULL;
                drain_fd_until_eof(&errFd, errData, kMaxReexecOutputBytes, &errTruncated, drainDeadline);
                if (!sawSentinel) (void)strip_stderr_sentinel(errData, sentinelData);
                if (respFd >= 0) { close(respFd); respFd = -1; }
                if (errFd >= 0) { close(errFd); errFd = -1; }
                int status = 0;
                if (workerPid > 0) {
                    terminate_pg_and_wait(workerPid, &status);
                    workerPid = 0;
                    workerReqSeq = 0;
                }
                [respCarry setLength:0];
                print_json(make_replay_response(NO, @"", @"", @"", @"error",
                                                @"serve worker produced invalid JSON output",
                                                utf8_or_latin1(errData), 0, 0, 0, @[], nil));
                continue;
            }

            NSMutableDictionary *merged = [(NSDictionary *)parsed mutableCopy];
            BOOL respOk = [merged[@"ok"] boolValue];
            BOOL respCompleted = [merged[@"status"] isKindOfClass:[NSString class]] &&
                                 [merged[@"status"] isEqualToString:@"completed"];

            // CRITICAL Zero-FP: ANY non-empty stderr, truncation, non-completed status,
            // error/exception, or missing stderr barrier recycles the worker after draining all
            // remaining stderr bytes into THIS response so stderr can NEVER bleed across dispatches!
            BOOL needRecycle = (errData.length > 0 || errTruncated || !respOk || !respCompleted || !sawSentinel);
            if (needRecycle) {
                if (reqFd >= 0) { close(reqFd); reqFd = -1; }
                uint64_t drainDeadline = clock_gettime_nsec_np(CLOCK_MONOTONIC_RAW) + 2000000000ULL;
                drain_fd_until_eof(&errFd, errData, kMaxReexecOutputBytes, &errTruncated, drainDeadline);
                if (!sawSentinel) (void)strip_stderr_sentinel(errData, sentinelData);
                if (respFd >= 0) { close(respFd); respFd = -1; }
                if (errFd >= 0) { close(errFd); errFd = -1; }
                if (workerPid > 0) {
                    int status = 0;
                    BOOL reapTimedOut = NO;
                    pid_t w = waitpid_with_timeout(workerPid, 5.0, &status, &reapTimedOut);
                    if (!reapTimedOut && w <= 0) {
                        terminate_pg_and_wait(workerPid, &status);
                    }
                    workerPid = 0;
                    workerReqSeq = 0;
                }
                [respCarry setLength:0];
            }

            NSString *errStr = utf8_or_latin1(errData);
            NSString *existing = [merged[@"shader_validation_stderr"] isKindOfClass:[NSString class]]
                ? (NSString *)merged[@"shader_validation_stderr"] : @"";
            if (existing.length > 0 && errStr.length > 0) {
                merged[@"shader_validation_stderr"] = [NSString stringWithFormat:@"%@\n%@", existing, errStr];
            } else {
                merged[@"shader_validation_stderr"] = (errStr.length > 0) ? errStr : existing;
            }
            if (errTruncated) {
                merged[@"ok"] = @NO;
                merged[@"status"] = @"error";
                merged[@"error"] = @"shader validation worker stderr exceeded 16 MiB limit";
                merged[@"stderr_truncated"] = @YES;
            }
            print_json(merged);
        }
    }

    free(line);
    if (reqFd >= 0) { close(reqFd); reqFd = -1; }
    if (respFd >= 0) { close(respFd); respFd = -1; }
    if (errFd >= 0) { close(errFd); errFd = -1; }
    if (workerPid > 0) {
        int st = 0;
        BOOL timedOut = NO;
        pid_t w = waitpid_with_timeout_grace(workerPid, 0.5, 1000000000ULL, &st, &timedOut);
        if (!timedOut && w <= 0) {
            terminate_pg_and_wait_grace(workerPid, &st, 1000000000ULL);
        }
        workerPid = 0;
    }
    return 0;
}

static void print_usage(void) {
    fprintf(stderr,
            "usage:\n"
            "  airlean-metal-host --info\n"
            "  airlean-metal-host --run <file.metallib> --kernel <name> --grid <N|WxHxD> --tg <T|TxTyTz>"
            " [--buffers <K>] [--buf-bytes <B>]\n"
            "  airlean-metal-host --record <out-dir> [--dylib <path>] [--quiet] [--no-snapshot] [--timeout <sec>] -- <cmd> [args...]\n"
            "  airlean-metal-host --replay <spec.json>\n"
            "  airlean-metal-host --serve [--shader-validation]\n");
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
            if (strcmp(argv[1], "--serve") == 0) {
                BOOL shaderVal = NO;
                if (argc == 3 && strcmp(argv[2], "--shader-validation") == 0) {
                    shaderVal = YES;
                } else if (argc != 2) {
                    print_usage();
                    return 2;
                }
                return cmd_serve(argv[0], shaderVal);
            }
            if (strcmp(argv[1], "--serve-worker") == 0) {
                if (argc != 2) { print_usage(); return 2; }
                return cmd_serve_worker();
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
