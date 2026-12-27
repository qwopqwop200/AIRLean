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
 *   airlean-metal-host --record <out-dir> [--dylib <path>] -- <cmd> [args...]
 *   airlean-metal-host --replay <spec.json>
 *   airlean-metal-host --litmus <spec.json>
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
#include <spawn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static const NSUInteger kMaxMetalComputeBuffers = 31;
static const NSUInteger kMaxMetalSetBytesLength = 4096;
static const unsigned long long kMaxMetalFunctionConstantIndex = 65535ULL;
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

static int emit_litmus_error(NSString *devName, NSString *gpuFamily, NSString *kernelName,
                             NSString *errMsg, int code) {
    print_json(@{
        @"ok": @NO,
        @"histogram": @[],
        @"device": devName ?: @"",
        @"gpu_family": gpuFamily ?: @"",
        @"kernel": kernelName ?: @"",
        @"runs": @(0),
        @"trials": @(0),
        @"elapsed_ns": @(0),
        @"error": errMsg ?: @"unknown litmus error",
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

static BOOL parse_strict_u64_key(NSString *keyStr, unsigned long long *outVal) {
    if (!keyStr || keyStr.length == 0) return NO;
    const char *s = keyStr.UTF8String;
    NSUInteger utf8Len = [keyStr lengthOfBytesUsingEncoding:NSUTF8StringEncoding];
    if (!s || utf8Len == 0 || s[0] < '0' || s[0] > '9') return NO;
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

static void ensure_parent_dir(NSString *path) {
    NSString *parent = [path stringByDeletingLastPathComponent];
    if (parent.length > 0 && ![parent isEqualToString:@"."]) {
        [[NSFileManager defaultManager] createDirectoryAtPath:parent
                                  withIntermediateDirectories:YES attributes:nil error:nil];
    }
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
            memset(buf.contents, 0, bufBytes);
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

static BOOL is_readable_regular_file(NSFileManager *fm, NSString *path) {
    if (!path || path.length == 0) return NO;
    BOOL isDir = NO;
    return [fm fileExistsAtPath:path isDirectory:&isDir] && !isDir && [fm isReadableFileAtPath:path];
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
    NSArray<NSString *> *entries = [fm contentsOfDirectoryAtPath:dirPath error:nil];
    NSString *bestPath = nil;
    NSDate *bestDate = nil;
    for (NSString *name in entries) {
        if (![name hasPrefix:@"libmtlrec-"] || ![name hasSuffix:@".dylib"]) continue;
        NSString *full = [dirPath stringByAppendingPathComponent:name];
        if (!is_readable_regular_file(fm, full)) continue;
        NSDate *mtime = [fm attributesOfItemAtPath:full error:nil][NSFileModificationDate];
        if (!bestPath || (mtime && (!bestDate || [mtime compare:bestDate] == NSOrderedDescending))) {
            bestPath = full;
            bestDate = mtime;
        }
    }
    return bestPath ? canonicalize_abs_path(bestPath, YES) : nil;
}

static NSString *resolve_interpose_dylib(const char *explicitPath) {
    NSFileManager *fm = [NSFileManager defaultManager];
    if (explicitPath && *explicitPath) {
        NSString *p = [NSString stringWithUTF8String:explicitPath];
        return (p && is_readable_regular_file(fm, p)) ? canonicalize_abs_path(p, YES) : nil;
    }
    const char *envDylib = getenv("AIRLEAN_RECORDER_DYLIB");
    if (envDylib && *envDylib) {
        NSString *p = [NSString stringWithUTF8String:envDylib];
        if (p && is_readable_regular_file(fm, p)) return canonicalize_abs_path(p, YES);
    }
    NSString *absExe = canonicalize_abs_path(current_executable_path(), YES);
    if (absExe.length > 0) {
        NSString *sibling = [[absExe stringByDeletingLastPathComponent] stringByAppendingPathComponent:@"libmtlrec.dylib"];
        if (is_readable_regular_file(fm, sibling)) return canonicalize_abs_path(sibling, YES);
    }
    for (NSString *cand in @[ @"out/bin/libmtlrec.dylib", @"../out/bin/libmtlrec.dylib" ]) {
        if (is_readable_regular_file(fm, cand)) return canonicalize_abs_path(cand, YES);
    }
    for (NSString *dir in @[ @"out/cache/record", @"../out/cache/record" ]) {
        NSString *hashed = find_newest_hashed_mtlrec(fm, dir);
        if (hashed) return hashed;
    }
    NSArray<NSString *> *fallbacks = @[
        @"out/cache/record/libmtlrec.dylib", @"../out/cache/record/libmtlrec.dylib",
        @"out/recorder/libairlean_interpose.dylib", @"airlean/libairlean_interpose.dylib",
        @"../out/recorder/libairlean_interpose.dylib", @"../airlean/libairlean_interpose.dylib",
    ];
    for (NSString *cand in fallbacks) {
        if (is_readable_regular_file(fm, cand)) return canonicalize_abs_path(cand, YES);
    }
    return nil;
}

static int cmd_record(const char *outDir, const char *dylibOpt, int cmdArgc, const char *cmdArgv[]) {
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
    NSString *dylibPath = resolve_interpose_dylib(dylibOpt);
    if (!dylibPath) {
        NSString *msg = dylibOptStr
            ? [NSString stringWithFormat:@"interpose dylib not found: %@", dylibOptStr]
            : @"interpose dylib not found (checked AIRLEAN_RECORDER_DYLIB, <exe>/libmtlrec.dylib, out/bin/libmtlrec.dylib, out/cache/record/libmtlrec-*.dylib); pass --dylib <path>";
        return emit_record_error(outDirStr, nil, msg, 1);
    }

    ensure_parent_dir(outDirStr);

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
            if ([entry hasPrefix:@"MTLREC_SNAPSHOT="]) hasSnapshot = YES;
            [envList addObject:entry];
        }
    }
    NSString *insertVal = (existingInsert.length > 0)
        ? [NSString stringWithFormat:@"%@:%@", dylibPath, existingInsert] : dylibPath;
    [envList addObject:[NSString stringWithFormat:@"DYLD_INSERT_LIBRARIES=%@", insertVal]];
    [envList addObject:[NSString stringWithFormat:@"MTLREC_OUT=%@", outDirStr]];
    if (!hasSnapshot) {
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
    posix_spawn_file_actions_init(&actions);
    if (fcntl(STDERR_FILENO, F_GETFD) != -1) {
        posix_spawn_file_actions_adddup2(&actions, STDERR_FILENO, STDOUT_FILENO);
    } else {
        posix_spawn_file_actions_addopen(&actions, STDOUT_FILENO, "/dev/null", O_WRONLY, 0);
    }

    pid_t pid = 0;
    int rc = posix_spawnp(&pid, spawnArgv[0], &actions, NULL, spawnArgv, spawnEnvp);
    posix_spawn_file_actions_destroy(&actions);
    free_cstr_array(spawnArgv);
    free_cstr_array(spawnEnvp);
    if (rc != 0) {
        return emit_record_error(outDirStr, dylibPath,
                                 [NSString stringWithFormat:@"posix_spawnp failed: %s", strerror(rc)], 1);
    }

    int status = 0;
    if (waitpid_nointr(pid, &status) < 0) {
        return emit_record_error(outDirStr, dylibPath,
                                 [NSString stringWithFormat:@"waitpid failed: %s", strerror(errno)], 1);
    }

    int exitCode = 0;
    NSMutableDictionary *res = [@{ @"ok": @YES, @"out_dir": outDirStr, @"dylib": dylibPath } mutableCopy];
    if (WIFEXITED(status)) {
        exitCode = WEXITSTATUS(status);
    } else if (WIFSIGNALED(status)) {
        int sig = WTERMSIG(status);
        exitCode = -sig;
        res[@"signal"] = @(sig);
    }
    res[@"exit_code"] = @(exitCode);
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

static BOOL load_json_spec_file(const char *specPath, NSString *flagName, NSString *label,
                                NSDictionary **outSpec, NSString **outErr, int *outCode) {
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
    NSError *err = nil;
    NSData *specData = [NSData dataWithContentsOfFile:specFile options:0 error:&err];
    if (!specData) {
        *outErr = err ? err.localizedDescription : [NSString stringWithFormat:@"failed to read %@ spec", label];
        *outCode = 1;
        return NO;
    }
    err = nil;
    id specObj = [NSJSONSerialization JSONObjectWithData:specData options:0 error:&err];
    if (![specObj isKindOfClass:[NSDictionary class]]) {
        *outErr = err ? err.localizedDescription : [NSString stringWithFormat:@"%@ spec must be a JSON object", label];
        *outCode = 1;
        return NO;
    }
    *outSpec = (NSDictionary *)specObj;
    return YES;
}

static MTLCompileOptions *build_compile_options(id optObj) {
    MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
    if (![optObj isKindOfClass:[NSDictionary class]]) return opts;
    NSDictionary *optDict = (NSDictionary *)optObj;
    id fmObj = optDict[@"fast_math"];
    if ([fmObj isKindOfClass:[NSNumber class]]) {
        BOOL fm = [(NSNumber *)fmObj boolValue];
        if (@available(macOS 15.0, *)) {
            opts.mathMode = fm ? MTLMathModeFast : MTLMathModeSafe;
            opts.mathFloatingPointFunctions = fm ? MTLMathFloatingPointFunctionsFast
                                                 : MTLMathFloatingPointFunctionsPrecise;
        } else {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
            opts.fastMathEnabled = fm;
#pragma clang diagnostic pop
        }
    }
    id lvObj = optDict[@"language_version"];
    if ([lvObj isKindOfClass:[NSString class]]) {
        NSString *lv = [(NSString *)lvObj stringByTrimmingCharactersInSet:
                        [NSCharacterSet whitespaceAndNewlineCharacterSet]];
        for (NSString *pfx in @[ @"macos-metal", @"ios-metal", @"metal" ]) {
            if ([lv hasPrefix:pfx]) { lv = [lv substringFromIndex:pfx.length]; break; }
        }
        NSArray<NSString *> *parts = [lv componentsSeparatedByString:@"."];
        unsigned long long maj = 0, min = 0;
        if (parts.count == 2 && parse_strict_u64_key(parts[0], &maj) &&
            parse_strict_u64_key(parts[1], &min) && maj >= 1 && maj <= 10 && min <= 20) {
            opts.languageVersion = (MTLLanguageVersion)(((NSUInteger)maj << 16) | (NSUInteger)min);
        }
    }
    return opts;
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
        NSError *err = nil;
        id<MTLLibrary> lib = [device newLibraryWithSource:(NSString *)srcObj
                                                  options:build_compile_options(spec[@"compile_options"])
                                                    error:&err];
        if (!lib) *outErr = err ? err.localizedDescription : @"failed to compile MSL source";
        return lib;
    }
    *outErr = @"spec must contain non-empty 'metallib' or 'source'";
    return nil;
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
            if (![entry[@"type"] isKindOfClass:[NSString class]] || ![entry[@"value"] isKindOfClass:[NSNumber class]]) {
                *outErr = [NSString stringWithFormat:@"function_constants[%@] requires string 'type' and numeric/bool 'value'", keyStr];
                return nil;
            }
            NSString *t = (NSString *)entry[@"type"];
            NSNumber *n = (NSNumber *)entry[@"value"];
#define SET_FC(NAME, CTYPE, EXPR, MTYPE) \
            else if ([t isEqualToString:@NAME]) { CTYPE v = (EXPR); [fcv setConstantValue:&v type:(MTYPE) atIndex:(NSUInteger)idx]; }
            if (0) {}
            SET_FC("bool",   bool,     [n boolValue] ? true : false,       MTLDataTypeBool)
            SET_FC("int",    int32_t,  (int32_t)[n intValue],              MTLDataTypeInt)
            SET_FC("uint",   uint32_t, (uint32_t)[n unsignedIntValue],     MTLDataTypeUInt)
            SET_FC("float",  float,    [n floatValue],                     MTLDataTypeFloat)
            SET_FC("short",  int16_t,  (int16_t)[n shortValue],            MTLDataTypeShort)
            SET_FC("ushort", uint16_t, (uint16_t)[n unsignedShortValue],   MTLDataTypeUShort)
            SET_FC("char",   int8_t,   (int8_t)[n charValue],              MTLDataTypeChar)
            SET_FC("uchar",  uint8_t,  (uint8_t)[n unsignedCharValue],     MTLDataTypeUChar)
            SET_FC("long",   int64_t,  (int64_t)[n longLongValue],         MTLDataTypeLong)
            SET_FC("ulong",  uint64_t, (uint64_t)[n unsignedLongLongValue], MTLDataTypeULong)
            else {
                *outErr = [NSString stringWithFormat:@"unsupported function constant type: %@", t];
                return nil;
            }
#undef SET_FC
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

static BOOL parse_bound_buffers(id<MTLDevice> device, id bufsObj, NSUInteger defaultLen,
                                NSUInteger minTail, BOOL keepInitData,
                                BOOL hasExplicitHistSlot, NSUInteger explicitHistIdx,
                                NSInteger *outHistArrIdx,
                                NSMutableArray<NSDictionary *> *outBuffers, NSString **outErr) {
    if (!bufsObj || [bufsObj isKindOfClass:[NSNull class]]) return YES;
    if (![bufsObj isKindOfClass:[NSArray class]]) {
        *outErr = @"'buffers' must be a JSON array";
        return NO;
    }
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
            if (![NSURL fileURLWithPath:fileStr]) {
                *outErr = [NSString stringWithFormat:@"invalid buffer file path in buffer %lu", (unsigned long)idx];
                return NO;
            }
            NSError *fErr = nil;
            initData = [NSData dataWithContentsOfFile:fileStr options:0 error:&fErr];
            if (!initData) {
                *outErr = fErr ? fErr.localizedDescription : @"failed to read buffer file";
                return NO;
            }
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
            if (![NSURL fileURLWithPath:bFileStr]) {
                *outErr = [NSString stringWithFormat:@"invalid before_file path in buffer %lu", (unsigned long)idx];
                return NO;
            }
            NSError *bfErr = nil;
            beforeData = [NSData dataWithContentsOfFile:bFileStr options:0 error:&bfErr];
            if (!beforeData) {
                *outErr = bfErr ? bfErr.localizedDescription : @"failed to read before_file";
                return NO;
            }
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
        if (!keepInitData) {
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
        if (keepInitData && initData) rec[@"init_data"] = initData;
        [outBuffers addObject:rec];

        if (outHistArrIdx) {
            if (hasExplicitHistSlot) {
                if (idx == explicitHistIdx) *outHistArrIdx = (NSInteger)i;
            } else if (*outHistArrIdx < 0 &&
                       (([bd[@"is_histogram"] isKindOfClass:[NSNumber class]] && [(NSNumber *)bd[@"is_histogram"] boolValue]) ||
                        ([bd[@"histogram"] isKindOfClass:[NSNumber class]] && [(NSNumber *)bd[@"histogram"] boolValue]))) {
                *outHistArrIdx = (NSInteger)i;
            }
        }
    }
    return YES;
}

static BOOL parse_bound_bytes(id bytesObj, NSMutableArray<NSDictionary *> *outBytes, NSString **outErr) {
    if (!bytesObj || [bytesObj isKindOfClass:[NSNull class]]) return YES;
    if (![bytesObj isKindOfClass:[NSArray class]]) {
        *outErr = @"'bytes_args' must be a JSON array";
        return NO;
    }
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
        NSString *holderKind = [fd[@"holder_kind"] isKindOfClass:[NSString class]] ? (NSString *)fd[@"holder_kind"] : @"buffer";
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

static int reexec_with_shader_validation(const char *argv0, const char *specPath) {
    NSString *exePathStr = current_executable_path();
    if (!exePathStr && argv0 && *argv0) exePathStr = [NSString stringWithUTF8String:argv0];
    const char *exeUtf8 = exePathStr.UTF8String;
    if (!exeUtf8) {
        return emit_replay_error(@"", @"", @"",
                                 @"failed to locate airlean-metal-host executable for shader validation re-exec", nil, 1);
    }

    int outPipe[2] = { -1, -1 }, errPipe[2] = { -1, -1 };
    if (pipe(outPipe) != 0) {
        return emit_replay_error(@"", @"", @"", [NSString stringWithFormat:@"pipe(stdout) failed: %s", strerror(errno)], nil, 1);
    }
    if (pipe(errPipe) != 0) {
        int savedErr = errno;
        close(outPipe[0]); close(outPipe[1]);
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

    const char *rawArgv[3] = { exeUtf8, "--replay", specPath };
    char **spawnArgv = dup_argv(3, rawArgv);
    char **spawnEnvp = dup_nsstrings(envList);
    if (!spawnArgv || !spawnEnvp) {
        free_cstr_array(spawnArgv); free_cstr_array(spawnEnvp);
        close(outPipe[0]); close(outPipe[1]); close(errPipe[0]); close(errPipe[1]);
        return emit_replay_error(@"", @"", @"", @"out of memory preparing shader validation re-exec", nil, 1);
    }

    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_init(&actions);
    if (outPipe[1] != STDOUT_FILENO) posix_spawn_file_actions_adddup2(&actions, outPipe[1], STDOUT_FILENO);
    if (errPipe[1] != STDERR_FILENO) posix_spawn_file_actions_adddup2(&actions, errPipe[1], STDERR_FILENO);
    int closeFds[4] = { outPipe[0], outPipe[1], errPipe[0], errPipe[1] };
    for (int i = 0; i < 4; i++) {
        if (closeFds[i] != STDOUT_FILENO && closeFds[i] != STDERR_FILENO) {
            posix_spawn_file_actions_addclose(&actions, closeFds[i]);
        }
    }

    pid_t pid = 0;
    int rc = posix_spawnp(&pid, spawnArgv[0], &actions, NULL, spawnArgv, spawnEnvp);
    posix_spawn_file_actions_destroy(&actions);
    free_cstr_array(spawnArgv);
    free_cstr_array(spawnEnvp);
    close(outPipe[1]);
    close(errPipe[1]);
    if (rc != 0) {
        close(outPipe[0]); close(errPipe[0]);
        return emit_replay_error(@"", @"", @"",
                                 [NSString stringWithFormat:@"posix_spawnp failed for shader validation: %s", strerror(rc)], nil, 1);
    }

    NSMutableData *outData = [NSMutableData data];
    NSMutableData *errData = [NSMutableData data];
    struct pollfd fds[2] = { { outPipe[0], POLLIN, 0 }, { errPipe[0], POLLIN, 0 } };
    int openCount = 2;
    char buf[4096];
    while (openCount > 0) {
        int pr = poll(fds, 2, -1);
        if (pr < 0) { if (errno == EINTR) continue; break; }
        for (int i = 0; i < 2; i++) {
            if (fds[i].fd < 0 || !(fds[i].revents & (POLLIN | POLLHUP | POLLERR))) continue;
            ssize_t n = read(fds[i].fd, buf, sizeof(buf));
            if (n > 0) {
                [(i == 0 ? outData : errData) appendBytes:buf length:(NSUInteger)n];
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
    pid_t w = waitpid_nointr(pid, &status);

    NSString *errStr = utf8_or_latin1(errData);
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
    NSString *specErr = nil;
    int specCode = 1;
    if (!load_json_spec_file(specPath, @"--replay", @"replay", &spec, &specErr, &specCode)) {
        return emit_replay_error(@"", @"", @"", specErr, nil, specCode);
    }

    id svObj = spec[@"shader_validation"];
    if ([svObj isKindOfClass:[NSNumber class]] && [(NSNumber *)svObj boolValue]) {
        const char *reexecEnv = getenv(kShaderValReexecEnv);
        if (!reexecEnv || strcmp(reexecEnv, "1") != 0) {
            return reexec_with_shader_validation(argv0, specPath);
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
    if (repObj && ![repObj isKindOfClass:[NSNull class]] && !parse_json_uint(repObj, &repeats, NO)) {
        return emit_replay_error(devName, gpuFamily, fnName, @"'repeats' must be an integer >= 1", nil, 1);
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
        if (!parse_bound_buffers(device, spec[@"buffers"], 0, 1, NO, NO, 0, NULL, boundBuffers, &err)) {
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
            const uint8_t *basePtr = (const uint8_t *)buf.contents + offset;
            NSString *digest = sha256_hex(basePtr, (size_t)outLen);
            if (dumpPath.length > 0) {
                ensure_parent_dir(dumpPath);
                NSData *outBytes = [NSData dataWithBytes:basePtr length:outLen];
                NSError *wErr = nil;
                if (![outBytes writeToFile:dumpPath options:NSDataWritingAtomic error:&wErr]) {
                    completed = NO;
                    runErrMsg = wErr ? wErr.localizedDescription : @"failed to write output dump_path";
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

static int cmd_litmus(const char *specPath) {
    NSDictionary *spec = nil;
    NSString *specErr = nil;
    int specCode = 1;
    if (!load_json_spec_file(specPath, @"--litmus", @"litmus", &spec, &specErr, &specCode)) {
        return emit_litmus_error(@"", @"", @"", specErr, specCode);
    }

    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    if (!device) return emit_litmus_error(@"", @"", @"", @"no default MTLDevice available", 1);
    NSString *devName = device.name ?: @"Unknown";
    NSString *gpuFamily = detect_apple_gpu_family(device);

    id srcObj = spec[@"source"];
    if (![srcObj isKindOfClass:[NSString class]] || [(NSString *)srcObj length] == 0) {
        return emit_litmus_error(devName, gpuFamily, @"", @"litmus spec requires non-empty string 'source'", 1);
    }
    id kernelObj = spec[@"kernel"];
    if (![kernelObj isKindOfClass:[NSString class]] || [(NSString *)kernelObj length] == 0) {
        return emit_litmus_error(devName, gpuFamily, @"", @"litmus spec requires non-empty string 'kernel'", 1);
    }
    NSString *fnName = (NSString *)kernelObj;

    MTLSize grid, tg;
    if (!parse_json_size3(spec[@"grid"], &grid, MTLSizeMake(1, 1, 1))) {
        return emit_litmus_error(devName, gpuFamily, fnName, @"invalid 'grid'", 1);
    }
    if (!parse_json_size3(spec[@"threadgroup"], &tg, MTLSizeMake(32, 1, 1))) {
        return emit_litmus_error(devName, gpuFamily, fnName, @"invalid 'threadgroup'", 1);
    }

    NSString *dispatchKind = nil, *dkErr = nil;
    if (!parse_dispatch_kind(spec[@"dispatch_kind"], @"threadgroups", &dispatchKind, &dkErr)) {
        return emit_litmus_error(devName, gpuFamily, fnName, dkErr, 1);
    }

    NSUInteger trials = 1024;
    id trialsObj = spec[@"trials"];
    if (trialsObj && ![trialsObj isKindOfClass:[NSNull class]]) {
        NSUInteger parsedTrials = 0;
        if (parse_json_uint(trialsObj, &parsedTrials, NO)) trials = parsedTrials;
    }
    NSUInteger runs = 1;
    id runsObj = spec[@"runs"];
    if (runsObj && ![runsObj isKindOfClass:[NSNull class]] && !parse_json_uint(runsObj, &runs, NO)) {
        return emit_litmus_error(devName, gpuFamily, fnName, @"'runs' must be an integer >= 1", 1);
    }

    BOOL hasExplicitHistSlot = NO;
    NSUInteger explicitHistIdx = 0;
    id histSlotObj = spec[@"histogram_buffer_index"];
    if (histSlotObj && ![histSlotObj isKindOfClass:[NSNull class]]) {
        if (!parse_json_uint(histSlotObj, &explicitHistIdx, YES) || explicitHistIdx >= kMaxMetalComputeBuffers) {
            return emit_litmus_error(devName, gpuFamily, fnName,
                                     [NSString stringWithFormat:@"invalid 'histogram_buffer_index' (expected integer in 0..%lu)",
                                      (unsigned long)(kMaxMetalComputeBuffers - 1)], 1);
        }
        hasExplicitHistSlot = YES;
    }

    id<MTLComputeCommandEncoder> activeEnc = nil;
    BOOL encEnded = YES;
    uint64_t *histAcc = NULL;
    @try {
        NSError *libErr = nil;
        id<MTLLibrary> library = [device newLibraryWithSource:(NSString *)srcObj
                                                      options:build_compile_options(spec[@"compile_options"])
                                                        error:&libErr];
        if (!library) {
            return emit_litmus_error(devName, gpuFamily, fnName,
                                     libErr ? libErr.localizedDescription : @"failed to compile litmus MSL source", 1);
        }

        NSString *err = nil;
        id<MTLComputePipelineState> pso = nil;
        id<MTLCommandQueue> queue = nil;
        if (!build_compute_pipeline(device, library, fnName, spec[@"function_constants"], grid, tg, &pso, &queue, &err)) {
            return emit_litmus_error(devName, gpuFamily, fnName, err, 1);
        }

        NSMutableArray<NSDictionary *> *boundBuffers = [NSMutableArray array];
        NSInteger histArrIdx = -1;
        if (!parse_bound_buffers(device, spec[@"buffers"], 16 * sizeof(uint32_t), sizeof(uint32_t), YES,
                                 hasExplicitHistSlot, explicitHistIdx, &histArrIdx, boundBuffers, &err)) {
            return emit_litmus_error(devName, gpuFamily, fnName, err, 1);
        }
        if (boundBuffers.count > 0) {
            if (hasExplicitHistSlot && histArrIdx < 0) {
                return emit_litmus_error(devName, gpuFamily, fnName,
                                         [NSString stringWithFormat:@"histogram_buffer_index %lu not found in litmus buffers",
                                          (unsigned long)explicitHistIdx], 1);
            }
            if (histArrIdx < 0) histArrIdx = (NSInteger)(boundBuffers.count - 1);
        } else {
            NSUInteger defaultBytes = 16 * sizeof(uint32_t);
            id<MTLBuffer> buf = [device newBufferWithLength:defaultBytes options:MTLResourceStorageModeShared];
            if (!buf) return emit_litmus_error(devName, gpuFamily, fnName, @"failed to allocate default histogram buffer", 1);
            [boundBuffers addObject:@{
                @"index": @(hasExplicitHistSlot ? explicitHistIdx : 0),
                @"offset": @(0),
                @"out_len": @(defaultBytes),
                @"alloc_len": @(defaultBytes),
                @"buffer": buf,
            }];
            histArrIdx = 0;
        }

        NSMutableArray<NSDictionary *> *boundBytes = [NSMutableArray array];
        if (!parse_bound_bytes(spec[@"bytes_args"], boundBytes, &err)) {
            return emit_litmus_error(devName, gpuFamily, fnName, err, 1);
        }

        NSDictionary *histEntry = boundBuffers[(NSUInteger)histArrIdx];
        NSUInteger histLen = [histEntry[@"out_len"] unsignedIntegerValue];
        NSUInteger histCount = histLen / sizeof(uint32_t);
        histAcc = (histCount > 0) ? (uint64_t *)calloc(histCount, sizeof(uint64_t)) : NULL;
        if (histCount > 0 && !histAcc) {
            return emit_litmus_error(devName, gpuFamily, fnName, @"out of memory allocating histogram accumulator", 1);
        }

        uint64_t t0 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
        for (NSUInteger r = 0; r < runs; r++) {
            for (NSDictionary *be in boundBuffers) {
                id<MTLBuffer> buf = be[@"buffer"];
                memset(buf.contents, 0, [be[@"alloc_len"] unsignedIntegerValue]);
                NSData *initData = be[@"init_data"];
                if (initData && initData.length > 0) {
                    memcpy((uint8_t *)buf.contents + [be[@"offset"] unsignedIntegerValue],
                           initData.bytes, initData.length);
                }
            }
            id<MTLCommandBuffer> cmdBuf = [queue commandBuffer];
            if (!encode_compute_dispatch(cmdBuf, pso, boundBuffers, boundBytes, nil,
                                         dispatchKind, grid, tg, &activeEnc, &encEnded)) {
                free(histAcc); histAcc = NULL;
                return emit_litmus_error(devName, gpuFamily, fnName, @"failed to create litmus command buffer/encoder", 1);
            }
            [cmdBuf commit];
            [cmdBuf waitUntilCompleted];
            if (cmdBuf.status != MTLCommandBufferStatusCompleted) {
                free(histAcc); histAcc = NULL;
                return emit_litmus_error(devName, gpuFamily, fnName,
                                         cmdBuf.error ? cmdBuf.error.localizedDescription : @"litmus GPU execution failed", 1);
            }
            id<MTLBuffer> histBuf = histEntry[@"buffer"];
            NSUInteger histOff = [histEntry[@"offset"] unsignedIntegerValue];
            if (histOff > histBuf.length || histLen > histBuf.length - histOff) {
                free(histAcc); histAcc = NULL;
                return emit_litmus_error(devName, gpuFamily, fnName, @"histogram readback range exceeds allocated buffer length", 1);
            }
            const uint8_t *histBase = (const uint8_t *)histBuf.contents + histOff;
            for (NSUInteger j = 0; j < histCount; j++) {
                uint32_t val = 0;
                memcpy(&val, histBase + j * sizeof(uint32_t), sizeof(uint32_t));
                histAcc[j] += (uint64_t)val;
            }
        }
        uint64_t t1 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
        uint64_t elapsedNs = (t1 >= t0) ? (t1 - t0) : 0;

        NSMutableArray<NSNumber *> *histOut = [NSMutableArray arrayWithCapacity:histCount];
        for (NSUInteger j = 0; j < histCount; j++) [histOut addObject:@(histAcc[j])];
        free(histAcc); histAcc = NULL;

        print_json(@{
            @"ok": @YES,
            @"histogram": histOut,
            @"runs": @(runs),
            @"trials": @(trials),
            @"device": devName,
            @"gpu_family": gpuFamily,
            @"kernel": fnName,
            @"elapsed_ns": @(elapsedNs),
        });
        return 0;
    } @catch (NSException *ex) {
        safe_end_encoding(activeEnc, encEnded);
        free(histAcc);
        return emit_litmus_error(devName, gpuFamily, fnName, format_exception(ex), 1);
    }
}

static void print_usage(void) {
    fprintf(stderr,
            "usage:\n"
            "  airlean-metal-host --info\n"
            "  airlean-metal-host --run <file.metallib> --kernel <name> --grid <N|WxHxD> --tg <T|TxTyTz>"
            " [--buffers <K>] [--buf-bytes <B>]\n"
            "  airlean-metal-host --record <out-dir> [--dylib <path>] -- <cmd> [args...]\n"
            "  airlean-metal-host --replay <spec.json>\n"
            "  airlean-metal-host --litmus <spec.json>\n");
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
            if (strcmp(argv[1], "--litmus") == 0) {
                if (argc != 3) { print_usage(); return 2; }
                return cmd_litmus(argv[2]);
            }
            if (strcmp(argv[1], "--help") == 0 || strcmp(argv[1], "-h") == 0) {
                print_usage();
                return 0;
            }

            BOOL isRecord = NO;
            for (int i = 1; i < argc; i++) {
                if (strcmp(argv[i], "--") == 0) break;
                if (strcmp(argv[i], "--record") == 0) { isRecord = YES; break; }
            }
            if (isRecord) {
                const char *outDir = NULL, *dylibPath = NULL;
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
                    } else {
                        NSString *argStr = [NSString stringWithUTF8String:argv[i]] ?: @"<non-utf8>";
                        return emit_error([NSString stringWithFormat:@"invalid --record argument: %@", argStr], 2);
                    }
                }
                if (!outDir || !*outDir || sepIdx < 0 || sepIdx + 1 >= argc) {
                    return emit_error(@"--record requires <out-dir> and -- <cmd> [args...]", 2);
                }
                return cmd_record(outDir, dylibPath, argc - (sepIdx + 1), &argv[sepIdx + 1]);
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
