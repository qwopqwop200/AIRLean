/*
 * airlean-metal-host (lean/ffi/metal_host.m)
 *
 * Standalone Python-free Objective-C Metal host bridge for AIRLean.
 *
 * TCB BOUNDARY NOTICE:
 *   This file is the OS / Apple Metal host boundary and lives 100% OUTSIDE
 *   Lean 4's Trusted Computing Base. It is compiled into an independent native
 *   executable (`out/bin/airlean-metal-host`) via clang (`-fobjc-arc -O2 -framework Foundation -framework Metal`)
 *   and is NEVER linked into Lean via `@[extern]`, `@[export]`, or `unsafe`.
 *   Pure Lean 4 code (`lean/AIRLean/Native/MetalHost.lean`, invoked by
 *   `lean/Cmd/NativeCli.lean`) communicates with this binary strictly over
 *   process stdout JSON via `IO.Process`.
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
#include <mach-o/dyld.h>
#include <poll.h>
#include <spawn.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static void print_json(NSDictionary *dict) {
    NSError *err = nil;
    NSData *data = [NSJSONSerialization dataWithJSONObject:dict
                                                   options:NSJSONWritingSortedKeys
                                                     error:&err];
    if (!data || err) {
        fprintf(stdout, "{\"ok\":false,\"error\":\"json serialization failed\"}\n");
        return;
    }
    fwrite(data.bytes, 1, data.length, stdout);
    fputc('\n', stdout);
    fflush(stdout);
}

static NSString *detect_apple_gpu_family(id<MTLDevice> device) {
    /*
     * Numeric MTLGPUFamilyApple7..11 values (1007..1011) match Apple's Metal
     * header definitions and compile cleanly across macOS 15+ SDKs even if
     * newer enum names are not yet declared in an older SDK.
     */
    struct {
        NSInteger family;
        const char *label;
    } families[] = {
        { 1011, "Apple11" },
        { 1010, "Apple10" },
        { 1009, "Apple9"  },
        { 1008, "Apple8"  },
        { 1007, "Apple7"  },
    };
    size_t count = sizeof(families) / sizeof(families[0]);
    for (size_t i = 0; i < count; i++) {
        if ([device supportsFamily:(MTLGPUFamily)families[i].family]) {
            return [NSString stringWithUTF8String:families[i].label];
        }
    }
    return @"Unknown";
}

static BOOL parse_size3(const char *arg, MTLSize *outSize) {
    if (!arg || !*arg) {
        return NO;
    }
    unsigned long long vals[3] = { 1, 1, 1 };
    const char *p = arg;
    for (int i = 0; i < 3; i++) {
        if (*p < '0' || *p > '9') {
            return NO;
        }
        errno = 0;
        char *end = NULL;
        unsigned long long v = strtoull(p, &end, 10);
        if (errno == ERANGE || end == p || v == 0) {
            return NO;
        }
        vals[i] = v;
        if (*end == '\0') {
            break;
        }
        if ((*end == 'x' || *end == 'X' || *end == ',') && i < 2) {
            p = end + 1;
        } else {
            return NO;
        }
    }
    *outSize = MTLSizeMake((NSUInteger)vals[0], (NSUInteger)vals[1], (NSUInteger)vals[2]);
    return YES;
}

static BOOL parse_uint_arg(const char *arg, NSUInteger *outVal, BOOL allowZero) {
    if (!arg || arg[0] < '0' || arg[0] > '9') {
        return NO;
    }
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(arg, &end, 10);
    if (errno == ERANGE || end == arg || *end != '\0') {
        return NO;
    }
    if (!allowZero && v == 0) {
        return NO;
    }
    *outVal = (NSUInteger)v;
    return YES;
}

static int cmd_info(void) {
    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    if (!device) {
        print_json(@{
            @"ok": @NO,
            @"available": @NO,
            @"error": @"no default MTLDevice available",
        });
        return 1;
    }

    MTLSize maxTG = device.maxThreadsPerThreadgroup;
    NSString *family = detect_apple_gpu_family(device);

    print_json(@{
        @"ok": @YES,
        @"available": @YES,
        @"name": device.name ?: @"Unknown",
        @"registry_id": @(device.registryID),
        @"gpu_family": family,
        @"has_unified_memory": @(device.hasUnifiedMemory),
        @"max_threads_per_threadgroup": @{
            @"width": @(maxTG.width),
            @"height": @(maxTG.height),
            @"depth": @(maxTG.depth),
        },
        @"max_threadgroup_memory_length": @(device.maxThreadgroupMemoryLength),
        @"recommended_max_working_set_size": @(device.recommendedMaxWorkingSetSize),
        @"max_buffer_length": @(device.maxBufferLength),
    });
    return 0;
}

static int cmd_run(const char *libPath, const char *kernelName,
                   MTLSize grid, MTLSize tg,
                   NSUInteger numBuffers, NSUInteger bufBytes) {
    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    if (!device) {
        print_json(@{
            @"ok": @NO,
            @"error": @"no default MTLDevice available",
        });
        return 1;
    }

    NSString *pathStr = [NSString stringWithUTF8String:libPath];
    NSURL *url = [NSURL fileURLWithPath:pathStr];
    NSError *err = nil;
    id<MTLLibrary> library = [device newLibraryWithURL:url error:&err];
    if (!library) {
        print_json(@{
            @"ok": @NO,
            @"device": device.name ?: @"Unknown",
            @"error": err ? err.localizedDescription : @"failed to load metallib",
        });
        return 1;
    }

    NSString *fnName = [NSString stringWithUTF8String:kernelName];
    id<MTLFunction> fn = [library newFunctionWithName:fnName];
    if (!fn) {
        print_json(@{
            @"ok": @NO,
            @"device": device.name ?: @"Unknown",
            @"kernel": fnName,
            @"error": [NSString stringWithFormat:@"kernel '%@' not found in metallib", fnName],
        });
        return 1;
    }

    id<MTLComputePipelineState> pso = [device newComputePipelineStateWithFunction:fn error:&err];
    if (!pso) {
        print_json(@{
            @"ok": @NO,
            @"device": device.name ?: @"Unknown",
            @"kernel": fnName,
            @"error": err ? err.localizedDescription : @"failed to build compute pipeline",
        });
        return 1;
    }

    id<MTLCommandQueue> queue = [device newCommandQueue];
    if (!queue) {
        print_json(@{
            @"ok": @NO,
            @"device": device.name ?: @"Unknown",
            @"kernel": fnName,
            @"error": @"failed to create command queue",
        });
        return 1;
    }

    id<MTLCommandBuffer> cmdBuf = [queue commandBuffer];
    id<MTLComputeCommandEncoder> enc = [cmdBuf computeCommandEncoder];
    if (!cmdBuf || !enc) {
        print_json(@{
            @"ok": @NO,
            @"device": device.name ?: @"Unknown",
            @"kernel": fnName,
            @"error": @"failed to create command buffer or compute encoder",
        });
        return 1;
    }

    NSMutableArray<id<MTLBuffer>> *buffers = [NSMutableArray arrayWithCapacity:numBuffers];
    for (NSUInteger i = 0; i < numBuffers; i++) {
        id<MTLBuffer> buf = [device newBufferWithLength:bufBytes options:MTLResourceStorageModeShared];
        if (!buf) {
            [enc endEncoding];
            print_json(@{
                @"ok": @NO,
                @"device": device.name ?: @"Unknown",
                @"kernel": fnName,
                @"error": @"failed to allocate smoke buffer",
            });
            return 1;
        }
        memset(buf.contents, 0, bufBytes);
        [buffers addObject:buf];
        [enc setBuffer:buf offset:0 atIndex:i];
    }

    [enc setComputePipelineState:pso];
    [enc dispatchThreads:grid threadsPerThreadgroup:tg];
    [enc endEncoding];

    [cmdBuf commit];
    [cmdBuf waitUntilCompleted];

    BOOL completed = (cmdBuf.status == MTLCommandBufferStatusCompleted);
    NSString *statusStr = completed ? @"completed" : @"error";
    NSMutableDictionary *out = [@{
        @"ok": @(completed),
        @"device": device.name ?: @"Unknown",
        @"gpu_family": detect_apple_gpu_family(device),
        @"kernel": fnName,
        @"grid": @[@(grid.width), @(grid.height), @(grid.depth)],
        @"threadgroup": @[@(tg.width), @(tg.height), @(tg.depth)],
        @"max_total_threads_per_threadgroup": @(pso.maxTotalThreadsPerThreadgroup),
        @"thread_execution_width": @(pso.threadExecutionWidth),
        @"status": statusStr,
    } mutableCopy];
    if (cmdBuf.error) {
        out[@"error"] = cmdBuf.error.localizedDescription;
    }
    print_json(out);
    return completed ? 0 : 1;
}

static NSString *resolve_interpose_dylib(const char *explicitPath) {
    NSFileManager *fm = [NSFileManager defaultManager];
    if (explicitPath && *explicitPath) {
        NSString *p = [NSString stringWithUTF8String:explicitPath];
        if ([fm isReadableFileAtPath:p]) {
            return p;
        }
        return nil;
    }
    NSArray<NSString *> *candidates = @[
        @"out/recorder/libairlean_interpose.dylib",
        @"airlean/libairlean_interpose.dylib",
        @"out/cache/record/libmtlrec.dylib",
        @"../out/recorder/libairlean_interpose.dylib",
        @"../airlean/libairlean_interpose.dylib",
    ];
    for (NSString *cand in candidates) {
        if ([fm isReadableFileAtPath:cand]) {
            return cand;
        }
    }
    return nil;
}

static int cmd_record(const char *outDir, const char *dylibOpt,
                      int cmdArgc, const char *cmdArgv[]) {
    if (!outDir || !*outDir || cmdArgc <= 0 || !cmdArgv || !cmdArgv[0] || !*cmdArgv[0]) {
        print_json(@{
            @"ok": @NO,
            @"error": @"--record requires <out-dir> and -- <cmd> [args...]",
        });
        return 2;
    }

    NSString *outDirStr = [NSString stringWithUTF8String:outDir];
    NSString *dylibPath = resolve_interpose_dylib(dylibOpt);
    if (!dylibPath) {
        NSString *msg = dylibOpt
            ? [NSString stringWithFormat:@"interpose dylib not found: %s", dylibOpt]
            : @"interpose dylib not found in default paths (out/recorder/libairlean_interpose.dylib, airlean/libairlean_interpose.dylib); pass --dylib <path>";
        print_json(@{
            @"ok": @NO,
            @"out_dir": outDirStr,
            @"error": msg,
        });
        return 1;
    }

    // Ensure parent directory exists for MTLREC_OUT without colliding if outDir is a file path.
    NSString *parentDir = [outDirStr stringByDeletingLastPathComponent];
    if (parentDir.length > 0 && ![parentDir isEqualToString:@"."]) {
        [[NSFileManager defaultManager] createDirectoryAtPath:parentDir
                                  withIntermediateDirectories:YES
                                                   attributes:nil
                                                        error:nil];
    }

    // Build child environment with DYLD_INSERT_LIBRARIES and MTLREC_OUT=<out-dir>.
    NSMutableArray<NSString *> *envList = [NSMutableArray array];
    NSString *existingInsert = nil;
    char **env = *_NSGetEnviron();
    if (env) {
        for (char **ep = env; *ep; ep++) {
            NSString *entry = [NSString stringWithUTF8String:*ep];
            if (!entry) {
                continue;
            }
            if ([entry hasPrefix:@"DYLD_INSERT_LIBRARIES="]) {
                existingInsert = [entry substringFromIndex:[@"DYLD_INSERT_LIBRARIES=" length]];
                continue;
            }
            if ([entry hasPrefix:@"MTLREC_OUT="]) {
                continue;
            }
            [envList addObject:entry];
        }
    }

    NSString *insertVal = (existingInsert && existingInsert.length > 0)
        ? [NSString stringWithFormat:@"%@:%@", dylibPath, existingInsert]
        : dylibPath;
    [envList addObject:[NSString stringWithFormat:@"DYLD_INSERT_LIBRARIES=%@", insertVal]];
    [envList addObject:[NSString stringWithFormat:@"MTLREC_OUT=%@", outDirStr]];

    size_t nArg = (size_t)cmdArgc;
    size_t nEnv = (size_t)envList.count;
    char **spawnArgv = (char **)calloc(nArg + 1, sizeof(char *));
    char **spawnEnvp = (char **)calloc(nEnv + 1, sizeof(char *));
    if (!spawnArgv || !spawnEnvp) {
        free(spawnArgv);
        free(spawnEnvp);
        print_json(@{
            @"ok": @NO,
            @"out_dir": outDirStr,
            @"error": @"out of memory preparing posix_spawn arguments",
        });
        return 1;
    }

    for (size_t i = 0; i < nArg; i++) {
        spawnArgv[i] = strdup(cmdArgv[i]);
    }
    for (size_t i = 0; i < nEnv; i++) {
        spawnEnvp[i] = strdup(envList[i].UTF8String);
    }

    pid_t pid = 0;
    int rc = posix_spawnp(&pid, spawnArgv[0], NULL, NULL, spawnArgv, spawnEnvp);

    for (size_t i = 0; i < nArg; i++) free(spawnArgv[i]);
    for (size_t i = 0; i < nEnv; i++) free(spawnEnvp[i]);
    free(spawnArgv);
    free(spawnEnvp);

    if (rc != 0) {
        print_json(@{
            @"ok": @NO,
            @"out_dir": outDirStr,
            @"dylib": dylibPath,
            @"error": [NSString stringWithFormat:@"posix_spawnp failed: %s", strerror(rc)],
        });
        return 1;
    }

    int status = 0;
    pid_t w = -1;
    do {
        w = waitpid(pid, &status, 0);
    } while (w < 0 && errno == EINTR);

    if (w < 0) {
        print_json(@{
            @"ok": @NO,
            @"out_dir": outDirStr,
            @"dylib": dylibPath,
            @"error": [NSString stringWithFormat:@"waitpid failed: %s", strerror(errno)],
        });
        return 1;
    }

    int exitCode = 0;
    NSMutableDictionary *res = [@{
        @"ok": @YES,
        @"out_dir": outDirStr,
        @"dylib": dylibPath,
    } mutableCopy];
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
    size_t remaining = len;
    while (remaining > 0) {
        CC_LONG chunk = (remaining > (size_t)0x10000000U) ? (CC_LONG)0x10000000U : (CC_LONG)remaining;
        CC_SHA256_Update(&ctx, p, chunk);
        p += chunk;
        remaining -= chunk;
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
    if (!obj || [obj isKindOfClass:[NSNull class]]) {
        *outSize = defaultVal;
        return YES;
    }
    if (![obj isKindOfClass:[NSArray class]]) {
        return NO;
    }
    NSArray *arr = (NSArray *)obj;
    if (arr.count < 1 || arr.count > 3) {
        return NO;
    }
    NSUInteger vals[3] = { 1, 1, 1 };
    for (NSUInteger i = 0; i < arr.count; i++) {
        id elem = arr[i];
        if (![elem isKindOfClass:[NSNumber class]]) {
            return NO;
        }
        long long v = [(NSNumber *)elem longLongValue];
        if (v <= 0) {
            return NO;
        }
        vals[i] = (NSUInteger)v;
    }
    *outSize = MTLSizeMake(vals[0], vals[1], vals[2]);
    return YES;
}

static MTLCompileOptions *build_compile_options(id optObj) {
    MTLCompileOptions *opts = [[MTLCompileOptions alloc] init];
    if (![optObj isKindOfClass:[NSDictionary class]]) {
        return opts;
    }
    NSDictionary *optDict = (NSDictionary *)optObj;
    id fmObj = optDict[@"fast_math"];
    if ([fmObj isKindOfClass:[NSNumber class]]) {
        BOOL fm = [(NSNumber *)fmObj boolValue];
        if (@available(macOS 15.0, *)) {
            opts.mathMode = fm ? MTLMathModeFast : MTLMathModeSafe;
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
        if ([lv hasPrefix:@"macos-metal"]) {
            lv = [lv substringFromIndex:[@"macos-metal" length]];
        } else if ([lv hasPrefix:@"ios-metal"]) {
            lv = [lv substringFromIndex:[@"ios-metal" length]];
        } else if ([lv hasPrefix:@"metal"]) {
            lv = [lv substringFromIndex:[@"metal" length]];
        }
        NSArray<NSString *> *parts = [lv componentsSeparatedByString:@"."];
        if (parts.count == 2) {
            long long maj = [parts[0] longLongValue];
            long long min = [parts[1] longLongValue];
            if (maj >= 1 && maj <= 10 && min >= 0 && min <= 20) {
                opts.languageVersion = (MTLLanguageVersion)(((NSUInteger)maj << 16) | (NSUInteger)min);
            }
        }
    }
    return opts;
}

static id<MTLLibrary> load_library_from_spec(id<MTLDevice> device, NSDictionary *spec,
                                             NSString **outErr) {
    id libObj = spec[@"metallib"];
    if ([libObj isKindOfClass:[NSString class]] && [(NSString *)libObj length] > 0) {
        NSURL *url = [NSURL fileURLWithPath:(NSString *)libObj];
        NSError *err = nil;
        id<MTLLibrary> lib = [device newLibraryWithURL:url error:&err];
        if (!lib) {
            *outErr = err ? err.localizedDescription : @"failed to load metallib";
        }
        return lib;
    }
    id srcObj = spec[@"source"];
    if ([srcObj isKindOfClass:[NSString class]] && [(NSString *)srcObj length] > 0) {
        MTLCompileOptions *opts = build_compile_options(spec[@"compile_options"]);
        NSError *err = nil;
        id<MTLLibrary> lib = [device newLibraryWithSource:(NSString *)srcObj options:opts error:&err];
        if (!lib) {
            *outErr = err ? err.localizedDescription : @"failed to compile MSL source";
        }
        return lib;
    }
    *outErr = @"spec must contain non-empty 'metallib' or 'source'";
    return nil;
}

static id<MTLFunction> make_function_from_spec(id<MTLLibrary> library, NSString *fnName,
                                               id fcObj, NSString **outErr) {
    if ([fcObj isKindOfClass:[NSDictionary class]] && [(NSDictionary *)fcObj count] > 0) {
        NSDictionary *fcDict = (NSDictionary *)fcObj;
        MTLFunctionConstantValues *fcv = [[MTLFunctionConstantValues alloc] init];
        for (id rawKey in fcDict) {
            if (![rawKey isKindOfClass:[NSString class]]) {
                *outErr = @"function_constants key must be a string index";
                return nil;
            }
            NSString *keyStr = (NSString *)rawKey;
            char *endPtr = NULL;
            unsigned long long idx = strtoull(keyStr.UTF8String, &endPtr, 10);
            if (!endPtr || *endPtr != '\0') {
                *outErr = [NSString stringWithFormat:@"invalid function_constants index: %@", keyStr];
                return nil;
            }
            id valObj = fcDict[keyStr];
            if (![valObj isKindOfClass:[NSDictionary class]]) {
                *outErr = [NSString stringWithFormat:@"function_constants[%@] must be an object", keyStr];
                return nil;
            }
            NSDictionary *entry = (NSDictionary *)valObj;
            id typeObj = entry[@"type"];
            id numObj = entry[@"value"];
            if (![typeObj isKindOfClass:[NSString class]] || ![numObj isKindOfClass:[NSNumber class]]) {
                *outErr = [NSString stringWithFormat:@"function_constants[%@] requires string 'type' and numeric/bool 'value'", keyStr];
                return nil;
            }
            NSString *t = (NSString *)typeObj;
            NSNumber *n = (NSNumber *)numObj;
            if ([t isEqualToString:@"bool"]) {
                bool v = [n boolValue] ? true : false;
                [fcv setConstantValue:&v type:MTLDataTypeBool atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"int"]) {
                int32_t v = (int32_t)[n intValue];
                [fcv setConstantValue:&v type:MTLDataTypeInt atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"uint"]) {
                uint32_t v = (uint32_t)[n unsignedIntValue];
                [fcv setConstantValue:&v type:MTLDataTypeUInt atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"float"]) {
                float v = [n floatValue];
                [fcv setConstantValue:&v type:MTLDataTypeFloat atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"short"]) {
                int16_t v = (int16_t)[n shortValue];
                [fcv setConstantValue:&v type:MTLDataTypeShort atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"ushort"]) {
                uint16_t v = (uint16_t)[n unsignedShortValue];
                [fcv setConstantValue:&v type:MTLDataTypeUShort atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"char"]) {
                int8_t v = (int8_t)[n charValue];
                [fcv setConstantValue:&v type:MTLDataTypeChar atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"uchar"]) {
                uint8_t v = (uint8_t)[n unsignedCharValue];
                [fcv setConstantValue:&v type:MTLDataTypeUChar atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"long"]) {
                int64_t v = (int64_t)[n longLongValue];
                [fcv setConstantValue:&v type:MTLDataTypeLong atIndex:(NSUInteger)idx];
            } else if ([t isEqualToString:@"ulong"]) {
                uint64_t v = (uint64_t)[n unsignedLongLongValue];
                [fcv setConstantValue:&v type:MTLDataTypeULong atIndex:(NSUInteger)idx];
            } else {
                *outErr = [NSString stringWithFormat:@"unsupported function constant type: %@", t];
                return nil;
            }
        }
        NSError *err = nil;
        id<MTLFunction> fn = [library newFunctionWithName:fnName constantValues:fcv error:&err];
        if (!fn) {
            *outErr = err ? err.localizedDescription
                          : [NSString stringWithFormat:@"kernel '%@' not found with function constants", fnName];
        }
        return fn;
    }
    id<MTLFunction> fn = [library newFunctionWithName:fnName];
    if (!fn) {
        *outErr = [NSString stringWithFormat:@"kernel '%@' not found in library", fnName];
    }
    return fn;
}

static NSString *utf8_or_latin1(NSData *data) {
    if (!data || data.length == 0) {
        return @"";
    }
    NSString *s = [[NSString alloc] initWithData:data encoding:NSUTF8StringEncoding];
    if (!s) {
        s = [[NSString alloc] initWithData:data encoding:NSISOLatin1StringEncoding];
    }
    return s ?: @"";
}

static int reexec_with_shader_validation(const char *argv0, const char *specPath) {
    uint32_t exeSize = 0;
    _NSGetExecutablePath(NULL, &exeSize);
    NSString *exePathStr = nil;
    if (exeSize > 0) {
        char *exeBuf = (char *)malloc((size_t)exeSize + 1);
        if (exeBuf) {
            if (_NSGetExecutablePath(exeBuf, &exeSize) == 0) {
                exePathStr = [NSString stringWithUTF8String:exeBuf];
            }
            free(exeBuf);
        }
    }
    if (!exePathStr && argv0 && *argv0) {
        exePathStr = [NSString stringWithUTF8String:argv0];
    }
    if (!exePathStr) {
        print_json(@{
            @"ok": @NO,
            @"status": @"error",
            @"error": @"failed to locate airlean-metal-host executable for shader validation re-exec",
            @"shader_validation_stderr": @"",
            @"device": @"",
            @"gpu_family": @"",
            @"kernel": @"",
            @"elapsed_ns": @(0),
            @"max_total_threads_per_threadgroup": @(0),
            @"thread_execution_width": @(0),
            @"outputs": @[],
        });
        return 1;
    }

    int outPipe[2] = { -1, -1 };
    int errPipe[2] = { -1, -1 };
    if (pipe(outPipe) != 0) {
        print_json(@{
            @"ok": @NO,
            @"status": @"error",
            @"error": [NSString stringWithFormat:@"pipe(stdout) failed: %s", strerror(errno)],
            @"shader_validation_stderr": @"",
            @"device": @"",
            @"gpu_family": @"",
            @"kernel": @"",
            @"elapsed_ns": @(0),
            @"max_total_threads_per_threadgroup": @(0),
            @"thread_execution_width": @(0),
            @"outputs": @[],
        });
        return 1;
    }
    if (pipe(errPipe) != 0) {
        int savedErr = errno;
        close(outPipe[0]);
        close(outPipe[1]);
        print_json(@{
            @"ok": @NO,
            @"status": @"error",
            @"error": [NSString stringWithFormat:@"pipe(stderr) failed: %s", strerror(savedErr)],
            @"shader_validation_stderr": @"",
            @"device": @"",
            @"gpu_family": @"",
            @"kernel": @"",
            @"elapsed_ns": @(0),
            @"max_total_threads_per_threadgroup": @(0),
            @"thread_execution_width": @(0),
            @"outputs": @[],
        });
        return 1;
    }

    NSMutableArray<NSString *> *envList = [NSMutableArray array];
    char **env = *_NSGetEnviron();
    if (env) {
        for (char **ep = env; *ep; ep++) {
            NSString *entry = [NSString stringWithUTF8String:*ep];
            if (!entry) continue;
            if ([entry hasPrefix:@"MTL_SHADER_VALIDATION="] ||
                [entry hasPrefix:@"MTL_DEBUG_LAYER="] ||
                [entry hasPrefix:@"MTL_DEBUG_LAYER_ERROR_MODE="] ||
                [entry hasPrefix:@"MTL_SHADER_VALIDATION_REPORT_TO_STDERR="]) {
                continue;
            }
            [envList addObject:entry];
        }
    }
    [envList addObject:@"MTL_SHADER_VALIDATION=1"];
    [envList addObject:@"MTL_DEBUG_LAYER=1"];
    [envList addObject:@"MTL_DEBUG_LAYER_ERROR_MODE=nslog"];
    [envList addObject:@"MTL_SHADER_VALIDATION_REPORT_TO_STDERR=1"];

    size_t nEnv = (size_t)envList.count;
    char **spawnEnvp = (char **)calloc(nEnv + 1, sizeof(char *));
    char *exeDup = strdup(exePathStr.UTF8String);
    char *flagDup = strdup("--replay");
    char *specDup = strdup(specPath);
    if (!spawnEnvp || !exeDup || !flagDup || !specDup) {
        free(spawnEnvp);
        free(exeDup);
        free(flagDup);
        free(specDup);
        close(outPipe[0]);
        close(outPipe[1]);
        close(errPipe[0]);
        close(errPipe[1]);
        print_json(@{
            @"ok": @NO,
            @"status": @"error",
            @"error": @"out of memory preparing shader validation re-exec",
            @"shader_validation_stderr": @"",
            @"device": @"",
            @"gpu_family": @"",
            @"kernel": @"",
            @"elapsed_ns": @(0),
            @"max_total_threads_per_threadgroup": @(0),
            @"thread_execution_width": @(0),
            @"outputs": @[],
        });
        return 1;
    }

    BOOL envAllocOk = YES;
    for (size_t i = 0; i < nEnv; i++) {
        spawnEnvp[i] = strdup(envList[i].UTF8String);
        if (!spawnEnvp[i]) {
            envAllocOk = NO;
            break;
        }
    }
    if (!envAllocOk) {
        for (size_t i = 0; i < nEnv; i++) free(spawnEnvp[i]);
        free(spawnEnvp);
        free(exeDup);
        free(flagDup);
        free(specDup);
        close(outPipe[0]);
        close(outPipe[1]);
        close(errPipe[0]);
        close(errPipe[1]);
        print_json(@{
            @"ok": @NO,
            @"status": @"error",
            @"error": @"out of memory duplicating environment for shader validation",
            @"shader_validation_stderr": @"",
            @"device": @"",
            @"gpu_family": @"",
            @"kernel": @"",
            @"elapsed_ns": @(0),
            @"max_total_threads_per_threadgroup": @(0),
            @"thread_execution_width": @(0),
            @"outputs": @[],
        });
        return 1;
    }

    char *spawnArgv[4] = { exeDup, flagDup, specDup, NULL };
    posix_spawn_file_actions_t actions;
    posix_spawn_file_actions_init(&actions);
    posix_spawn_file_actions_adddup2(&actions, outPipe[1], STDOUT_FILENO);
    posix_spawn_file_actions_adddup2(&actions, errPipe[1], STDERR_FILENO);
    posix_spawn_file_actions_addclose(&actions, outPipe[0]);
    posix_spawn_file_actions_addclose(&actions, outPipe[1]);
    posix_spawn_file_actions_addclose(&actions, errPipe[0]);
    posix_spawn_file_actions_addclose(&actions, errPipe[1]);

    pid_t pid = 0;
    int rc = posix_spawnp(&pid, exeDup, &actions, NULL, spawnArgv, spawnEnvp);
    posix_spawn_file_actions_destroy(&actions);

    for (size_t i = 0; i < nEnv; i++) free(spawnEnvp[i]);
    free(spawnEnvp);
    free(exeDup);
    free(flagDup);
    free(specDup);

    close(outPipe[1]);
    close(errPipe[1]);

    if (rc != 0) {
        close(outPipe[0]);
        close(errPipe[0]);
        print_json(@{
            @"ok": @NO,
            @"status": @"error",
            @"error": [NSString stringWithFormat:@"posix_spawnp failed for shader validation: %s", strerror(rc)],
            @"shader_validation_stderr": @"",
            @"device": @"",
            @"gpu_family": @"",
            @"kernel": @"",
            @"elapsed_ns": @(0),
            @"max_total_threads_per_threadgroup": @(0),
            @"thread_execution_width": @(0),
            @"outputs": @[],
        });
        return 1;
    }

    NSMutableData *outData = [NSMutableData data];
    NSMutableData *errData = [NSMutableData data];
    struct pollfd fds[2];
    fds[0].fd = outPipe[0];
    fds[0].events = POLLIN;
    fds[1].fd = errPipe[0];
    fds[1].events = POLLIN;
    int openCount = 2;
    char buf[4096];

    while (openCount > 0) {
        int pr = poll(fds, 2, -1);
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }
        for (int i = 0; i < 2; i++) {
            if (fds[i].fd < 0) continue;
            if (fds[i].revents & (POLLIN | POLLHUP | POLLERR)) {
                ssize_t n = read(fds[i].fd, buf, sizeof(buf));
                if (n > 0) {
                    if (i == 0) {
                        [outData appendBytes:buf length:(NSUInteger)n];
                    } else {
                        [errData appendBytes:buf length:(NSUInteger)n];
                    }
                } else if (n == 0 || (n < 0 && errno != EINTR)) {
                    close(fds[i].fd);
                    fds[i].fd = -1;
                    openCount--;
                }
            }
        }
    }
    if (fds[0].fd >= 0) close(fds[0].fd);
    if (fds[1].fd >= 0) close(fds[1].fd);

    int status = 0;
    pid_t w = -1;
    do {
        w = waitpid(pid, &status, 0);
    } while (w < 0 && errno == EINTR);

    NSString *errStr = utf8_or_latin1(errData);
    NSError *jsonErr = nil;
    id parsed = (outData.length > 0)
        ? [NSJSONSerialization JSONObjectWithData:outData options:0 error:&jsonErr]
        : nil;

    if ([parsed isKindOfClass:[NSDictionary class]]) {
        NSMutableDictionary *merged = [(NSDictionary *)parsed mutableCopy];
        NSString *existing = [merged[@"shader_validation_stderr"] isKindOfClass:[NSString class]]
            ? (NSString *)merged[@"shader_validation_stderr"]
            : @"";
        if (existing.length > 0 && errStr.length > 0) {
            merged[@"shader_validation_stderr"] = [NSString stringWithFormat:@"%@\n%@", existing, errStr];
        } else if (errStr.length > 0) {
            merged[@"shader_validation_stderr"] = errStr;
        } else {
            merged[@"shader_validation_stderr"] = existing;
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
    print_json(@{
        @"ok": @NO,
        @"status": @"error",
        @"error": failMsg,
        @"shader_validation_stderr": errStr,
        @"device": @"",
        @"gpu_family": @"",
        @"kernel": @"",
        @"elapsed_ns": @(0),
        @"max_total_threads_per_threadgroup": @(0),
        @"thread_execution_width": @(0),
        @"outputs": @[],
    });
    return 1;
}

static void emit_replay_error(NSString *deviceName, NSString *gpuFamily, NSString *kernelName,
                              NSString *errMsg) {
    print_json(@{
        @"ok": @NO,
        @"device": deviceName ?: @"",
        @"gpu_family": gpuFamily ?: @"",
        @"kernel": kernelName ?: @"",
        @"status": @"error",
        @"error": errMsg ?: @"unknown replay error",
        @"shader_validation_stderr": @"",
        @"elapsed_ns": @(0),
        @"max_total_threads_per_threadgroup": @(0),
        @"thread_execution_width": @(0),
        @"outputs": @[],
    });
}

static int cmd_replay(const char *argv0, const char *specPath) {
    if (!specPath || !*specPath) {
        emit_replay_error(@"", @"", @"", @"--replay requires <spec.json>");
        return 2;
    }

    NSString *specFile = [NSString stringWithUTF8String:specPath];
    NSError *readErr = nil;
    NSData *specData = [NSData dataWithContentsOfFile:specFile options:0 error:&readErr];
    if (!specData) {
        emit_replay_error(@"", @"", @"",
                          readErr ? readErr.localizedDescription : @"failed to read replay spec");
        return 1;
    }
    NSError *jsonErr = nil;
    id specObj = [NSJSONSerialization JSONObjectWithData:specData options:0 error:&jsonErr];
    if (![specObj isKindOfClass:[NSDictionary class]]) {
        emit_replay_error(@"", @"", @"",
                          jsonErr ? jsonErr.localizedDescription : @"replay spec must be a JSON object");
        return 1;
    }
    NSDictionary *spec = (NSDictionary *)specObj;

    id svObj = spec[@"shader_validation"];
    if ([svObj isKindOfClass:[NSNumber class]] && [(NSNumber *)svObj boolValue]) {
        const char *svEnv = getenv("MTL_SHADER_VALIDATION");
        if (!svEnv || strcmp(svEnv, "1") != 0) {
            return reexec_with_shader_validation(argv0, specPath);
        }
    }

    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    if (!device) {
        emit_replay_error(@"", @"", @"", @"no default MTLDevice available");
        return 1;
    }
    NSString *devName = device.name ?: @"Unknown";
    NSString *gpuFamily = detect_apple_gpu_family(device);

    id kernelObj = spec[@"kernel"];
    if (![kernelObj isKindOfClass:[NSString class]] || [(NSString *)kernelObj length] == 0) {
        emit_replay_error(devName, gpuFamily, @"", @"replay spec requires non-empty string 'kernel'");
        return 1;
    }
    NSString *fnName = (NSString *)kernelObj;

    NSString *dispatchKind = @"threads";
    id dkObj = spec[@"dispatch_kind"];
    if ([dkObj isKindOfClass:[NSString class]] && [(NSString *)dkObj length] > 0) {
        dispatchKind = (NSString *)dkObj;
    }
    if (![dispatchKind isEqualToString:@"threads"] && ![dispatchKind isEqualToString:@"threadgroups"]) {
        emit_replay_error(devName, gpuFamily, fnName,
                          [NSString stringWithFormat:@"invalid dispatch_kind '%@' (expected 'threads' or 'threadgroups')", dispatchKind]);
        return 1;
    }

    MTLSize grid, tg;
    if (!parse_json_size3(spec[@"grid"], &grid, MTLSizeMake(1, 1, 1))) {
        emit_replay_error(devName, gpuFamily, fnName, @"invalid 'grid' (expected array of 1..3 positive integers)");
        return 1;
    }
    if (!parse_json_size3(spec[@"threadgroup"], &tg, MTLSizeMake(1, 1, 1))) {
        emit_replay_error(devName, gpuFamily, fnName, @"invalid 'threadgroup' (expected array of 1..3 positive integers)");
        return 1;
    }

    NSUInteger repeats = 1;
    id repObj = spec[@"repeats"];
    if ([repObj isKindOfClass:[NSNumber class]]) {
        long long rv = [(NSNumber *)repObj longLongValue];
        if (rv < 1) {
            emit_replay_error(devName, gpuFamily, fnName, @"'repeats' must be >= 1");
            return 1;
        }
        repeats = (NSUInteger)rv;
    }

    NSString *libErr = nil;
    id<MTLLibrary> library = load_library_from_spec(device, spec, &libErr);
    if (!library) {
        emit_replay_error(devName, gpuFamily, fnName, libErr);
        return 1;
    }

    NSString *fnErr = nil;
    id<MTLFunction> fn = make_function_from_spec(library, fnName, spec[@"function_constants"], &fnErr);
    if (!fn) {
        emit_replay_error(devName, gpuFamily, fnName, fnErr);
        return 1;
    }

    NSError *psoErr = nil;
    id<MTLComputePipelineState> pso = [device newComputePipelineStateWithFunction:fn error:&psoErr];
    if (!pso) {
        emit_replay_error(devName, gpuFamily, fnName,
                          psoErr ? psoErr.localizedDescription : @"failed to build compute pipeline");
        return 1;
    }

    id<MTLCommandQueue> queue = [device newCommandQueue];
    if (!queue) {
        emit_replay_error(devName, gpuFamily, fnName, @"failed to create command queue");
        return 1;
    }

    // Prepare buffers
    NSMutableArray<NSDictionary *> *boundBuffers = [NSMutableArray array];
    id bufsObj = spec[@"buffers"];
    if ([bufsObj isKindOfClass:[NSArray class]]) {
        for (id item in (NSArray *)bufsObj) {
            if (![item isKindOfClass:[NSDictionary class]]) {
                emit_replay_error(devName, gpuFamily, fnName, @"buffer entry must be a JSON object");
                return 1;
            }
            NSDictionary *bd = (NSDictionary *)item;
            if (![bd[@"index"] isKindOfClass:[NSNumber class]]) {
                emit_replay_error(devName, gpuFamily, fnName, @"buffer entry requires integer 'index'");
                return 1;
            }
            NSUInteger idx = [(NSNumber *)bd[@"index"] unsignedIntegerValue];
            NSUInteger offset = [bd[@"offset"] isKindOfClass:[NSNumber class]]
                ? [(NSNumber *)bd[@"offset"] unsignedIntegerValue] : 0;
            NSUInteger reqLen = [bd[@"length"] isKindOfClass:[NSNumber class]]
                ? [(NSNumber *)bd[@"length"] unsignedIntegerValue] : 0;

            NSData *initData = nil;
            if ([bd[@"file"] isKindOfClass:[NSString class]] && [(NSString *)bd[@"file"] length] > 0) {
                NSError *fErr = nil;
                initData = [NSData dataWithContentsOfFile:(NSString *)bd[@"file"] options:0 error:&fErr];
                if (!initData) {
                    emit_replay_error(devName, gpuFamily, fnName,
                                      fErr ? fErr.localizedDescription : @"failed to read buffer file");
                    return 1;
                }
            } else if ([bd[@"data_b64"] isKindOfClass:[NSString class]] && [(NSString *)bd[@"data_b64"] length] > 0) {
                initData = [[NSData alloc] initWithBase64EncodedString:(NSString *)bd[@"data_b64"]
                                                               options:NSDataBase64DecodingIgnoreUnknownCharacters];
                if (!initData) {
                    emit_replay_error(devName, gpuFamily, fnName,
                                      [NSString stringWithFormat:@"invalid base64 in buffer %lu", (unsigned long)idx]);
                    return 1;
                }
            }

            NSUInteger outLen = (reqLen > 0) ? reqLen : (initData ? initData.length : 0);
            NSUInteger needLen = offset + outLen;
            if (initData && offset + initData.length > needLen) {
                needLen = offset + initData.length;
            }
            NSUInteger allocLen = (needLen > 0) ? needLen : 1;
            id<MTLBuffer> buf = [device newBufferWithLength:allocLen options:MTLResourceStorageModeShared];
            if (!buf) {
                emit_replay_error(devName, gpuFamily, fnName,
                                  [NSString stringWithFormat:@"failed to allocate buffer %lu (%lu bytes)",
                                   (unsigned long)idx, (unsigned long)allocLen]);
                return 1;
            }
            memset(buf.contents, 0, allocLen);
            if (initData && initData.length > 0) {
                memcpy((uint8_t *)buf.contents + offset, initData.bytes, initData.length);
            }
            NSString *dumpPath = [bd[@"dump_path"] isKindOfClass:[NSString class]]
                ? (NSString *)bd[@"dump_path"] : @"";
            [boundBuffers addObject:@{
                @"index": @(idx),
                @"offset": @(offset),
                @"out_len": @(outLen),
                @"buffer": buf,
                @"dump_path": dumpPath,
            }];
        }
    }

    // Prepare bytes_args
    NSMutableArray<NSDictionary *> *boundBytes = [NSMutableArray array];
    id bytesObj = spec[@"bytes_args"];
    if ([bytesObj isKindOfClass:[NSArray class]]) {
        for (id item in (NSArray *)bytesObj) {
            if (![item isKindOfClass:[NSDictionary class]]) {
                emit_replay_error(devName, gpuFamily, fnName, @"bytes_args entry must be a JSON object");
                return 1;
            }
            NSDictionary *bd = (NSDictionary *)item;
            if (![bd[@"index"] isKindOfClass:[NSNumber class]] ||
                ![bd[@"data_b64"] isKindOfClass:[NSString class]]) {
                emit_replay_error(devName, gpuFamily, fnName, @"bytes_args entry requires 'index' and 'data_b64'");
                return 1;
            }
            NSUInteger idx = [(NSNumber *)bd[@"index"] unsignedIntegerValue];
            NSData *data = [[NSData alloc] initWithBase64EncodedString:(NSString *)bd[@"data_b64"]
                                                               options:NSDataBase64DecodingIgnoreUnknownCharacters];
            if (!data) {
                emit_replay_error(devName, gpuFamily, fnName,
                                  [NSString stringWithFormat:@"invalid base64 in bytes_args %lu", (unsigned long)idx]);
                return 1;
            }
            [boundBytes addObject:@{
                @"index": @(idx),
                @"data": data,
            }];
        }
    }

    // Prepare threadgroup_memory
    NSMutableArray<NSDictionary *> *tgMemList = [NSMutableArray array];
    id tgMemObj = spec[@"threadgroup_memory"];
    if ([tgMemObj isKindOfClass:[NSDictionary class]]) {
        NSDictionary *tgDict = (NSDictionary *)tgMemObj;
        for (id rawKey in tgDict) {
            if (![rawKey isKindOfClass:[NSString class]] || ![tgDict[rawKey] isKindOfClass:[NSNumber class]]) {
                emit_replay_error(devName, gpuFamily, fnName, @"threadgroup_memory entries must map string index to integer bytes");
                return 1;
            }
            NSString *k = (NSString *)rawKey;
            char *endPtr = NULL;
            unsigned long long idx = strtoull(k.UTF8String, &endPtr, 10);
            if (!endPtr || *endPtr != '\0') {
                emit_replay_error(devName, gpuFamily, fnName,
                                  [NSString stringWithFormat:@"invalid threadgroup_memory index: %@", k]);
                return 1;
            }
            NSUInteger bytesLen = [(NSNumber *)tgDict[rawKey] unsignedIntegerValue];
            [tgMemList addObject:@{ @"index": @((NSUInteger)idx), @"length": @(bytesLen) }];
        }
    }

    uint64_t t0 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
    BOOL completed = YES;
    NSString *runErrMsg = @"";

    for (NSUInteger r = 0; r < repeats; r++) {
        id<MTLCommandBuffer> cmdBuf = [queue commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cmdBuf computeCommandEncoder];
        if (!cmdBuf || !enc) {
            completed = NO;
            runErrMsg = @"failed to create command buffer or compute encoder";
            break;
        }
        [enc setComputePipelineState:pso];
        for (NSDictionary *be in boundBuffers) {
            id<MTLBuffer> buf = be[@"buffer"];
            NSUInteger offset = [be[@"offset"] unsignedIntegerValue];
            NSUInteger idx = [be[@"index"] unsignedIntegerValue];
            [enc setBuffer:buf offset:offset atIndex:idx];
        }
        for (NSDictionary *by in boundBytes) {
            NSData *data = by[@"data"];
            NSUInteger idx = [by[@"index"] unsignedIntegerValue];
            if (data.length > 0) {
                [enc setBytes:data.bytes length:data.length atIndex:idx];
            }
        }
        for (NSDictionary *tm in tgMemList) {
            NSUInteger len = [tm[@"length"] unsignedIntegerValue];
            NSUInteger idx = [tm[@"index"] unsignedIntegerValue];
            [enc setThreadgroupMemoryLength:len atIndex:idx];
        }
        if ([dispatchKind isEqualToString:@"threadgroups"]) {
            [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
        } else {
            [enc dispatchThreads:grid threadsPerThreadgroup:tg];
        }
        [enc endEncoding];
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
    NSFileManager *fm = [NSFileManager defaultManager];
    for (NSDictionary *be in boundBuffers) {
        id<MTLBuffer> buf = be[@"buffer"];
        NSUInteger idx = [be[@"index"] unsignedIntegerValue];
        NSUInteger offset = [be[@"offset"] unsignedIntegerValue];
        NSUInteger outLen = [be[@"out_len"] unsignedIntegerValue];
        NSString *dumpPath = be[@"dump_path"];
        const uint8_t *basePtr = (const uint8_t *)buf.contents + offset;
        NSString *digest = sha256_hex(basePtr, (size_t)outLen);

        if (dumpPath.length > 0) {
            NSString *parent = [dumpPath stringByDeletingLastPathComponent];
            if (parent.length > 0 && ![parent isEqualToString:@"."]) {
                [fm createDirectoryAtPath:parent withIntermediateDirectories:YES attributes:nil error:nil];
            }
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
}

static void emit_litmus_error(NSString *devName, NSString *gpuFamily, NSString *kernelName,
                              NSString *errMsg) {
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
}

static int cmd_litmus(const char *specPath) {
    if (!specPath || !*specPath) {
        emit_litmus_error(@"", @"", @"", @"--litmus requires <spec.json>");
        return 2;
    }

    NSString *specFile = [NSString stringWithUTF8String:specPath];
    NSError *readErr = nil;
    NSData *specData = [NSData dataWithContentsOfFile:specFile options:0 error:&readErr];
    if (!specData) {
        emit_litmus_error(@"", @"", @"",
                          readErr ? readErr.localizedDescription : @"failed to read litmus spec");
        return 1;
    }
    NSError *jsonErr = nil;
    id specObj = [NSJSONSerialization JSONObjectWithData:specData options:0 error:&jsonErr];
    if (![specObj isKindOfClass:[NSDictionary class]]) {
        emit_litmus_error(@"", @"", @"",
                          jsonErr ? jsonErr.localizedDescription : @"litmus spec must be a JSON object");
        return 1;
    }
    NSDictionary *spec = (NSDictionary *)specObj;

    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    if (!device) {
        emit_litmus_error(@"", @"", @"", @"no default MTLDevice available");
        return 1;
    }
    NSString *devName = device.name ?: @"Unknown";
    NSString *gpuFamily = detect_apple_gpu_family(device);

    id srcObj = spec[@"source"];
    if (![srcObj isKindOfClass:[NSString class]] || [(NSString *)srcObj length] == 0) {
        emit_litmus_error(devName, gpuFamily, @"", @"litmus spec requires non-empty string 'source'");
        return 1;
    }
    id kernelObj = spec[@"kernel"];
    if (![kernelObj isKindOfClass:[NSString class]] || [(NSString *)kernelObj length] == 0) {
        emit_litmus_error(devName, gpuFamily, @"", @"litmus spec requires non-empty string 'kernel'");
        return 1;
    }
    NSString *fnName = (NSString *)kernelObj;

    MTLSize grid, tg;
    if (!parse_json_size3(spec[@"grid"], &grid, MTLSizeMake(1, 1, 1))) {
        emit_litmus_error(devName, gpuFamily, fnName, @"invalid 'grid'");
        return 1;
    }
    if (!parse_json_size3(spec[@"threadgroup"], &tg, MTLSizeMake(32, 1, 1))) {
        emit_litmus_error(devName, gpuFamily, fnName, @"invalid 'threadgroup'");
        return 1;
    }

    NSString *dispatchKind = @"threadgroups";
    id dkObj = spec[@"dispatch_kind"];
    if ([dkObj isKindOfClass:[NSString class]] && [(NSString *)dkObj length] > 0) {
        dispatchKind = (NSString *)dkObj;
    }

    NSUInteger trials = 1024;
    if ([spec[@"trials"] isKindOfClass:[NSNumber class]]) {
        long long tv = [(NSNumber *)spec[@"trials"] longLongValue];
        if (tv > 0) trials = (NSUInteger)tv;
    }
    NSUInteger runs = 1;
    if ([spec[@"runs"] isKindOfClass:[NSNumber class]]) {
        long long rv = [(NSNumber *)spec[@"runs"] longLongValue];
        if (rv < 1) {
            emit_litmus_error(devName, gpuFamily, fnName, @"'runs' must be >= 1");
            return 1;
        }
        runs = (NSUInteger)rv;
    }

    MTLCompileOptions *opts = build_compile_options(spec[@"compile_options"]);
    NSError *err = nil;
    id<MTLLibrary> library = [device newLibraryWithSource:(NSString *)srcObj options:opts error:&err];
    if (!library) {
        emit_litmus_error(devName, gpuFamily, fnName,
                          err ? err.localizedDescription : @"failed to compile litmus MSL source");
        return 1;
    }
    id<MTLFunction> fn = [library newFunctionWithName:fnName];
    if (!fn) {
        emit_litmus_error(devName, gpuFamily, fnName,
                          [NSString stringWithFormat:@"litmus kernel '%@' not found", fnName]);
        return 1;
    }
    id<MTLComputePipelineState> pso = [device newComputePipelineStateWithFunction:fn error:&err];
    if (!pso) {
        emit_litmus_error(devName, gpuFamily, fnName,
                          err ? err.localizedDescription : @"failed to create litmus compute pipeline");
        return 1;
    }
    id<MTLCommandQueue> queue = [device newCommandQueue];
    if (!queue) {
        emit_litmus_error(devName, gpuFamily, fnName, @"failed to create command queue");
        return 1;
    }

    NSMutableArray<NSDictionary *> *boundBuffers = [NSMutableArray array];
    NSInteger histArrIdx = -1;
    NSNumber *explicitHistSlot = [spec[@"histogram_buffer_index"] isKindOfClass:[NSNumber class]]
        ? (NSNumber *)spec[@"histogram_buffer_index"] : nil;

    id bufsObj = spec[@"buffers"];
    if ([bufsObj isKindOfClass:[NSArray class]] && [(NSArray *)bufsObj count] > 0) {
        NSArray *bufArr = (NSArray *)bufsObj;
        for (NSUInteger i = 0; i < bufArr.count; i++) {
            id item = bufArr[i];
            if (![item isKindOfClass:[NSDictionary class]]) {
                emit_litmus_error(devName, gpuFamily, fnName, @"litmus buffer entry must be a JSON object");
                return 1;
            }
            NSDictionary *bd = (NSDictionary *)item;
            if (![bd[@"index"] isKindOfClass:[NSNumber class]]) {
                emit_litmus_error(devName, gpuFamily, fnName, @"litmus buffer entry requires 'index'");
                return 1;
            }
            NSUInteger idx = [(NSNumber *)bd[@"index"] unsignedIntegerValue];
            NSUInteger offset = [bd[@"offset"] isKindOfClass:[NSNumber class]]
                ? [(NSNumber *)bd[@"offset"] unsignedIntegerValue] : 0;
            NSUInteger reqLen = [bd[@"length"] isKindOfClass:[NSNumber class]]
                ? [(NSNumber *)bd[@"length"] unsignedIntegerValue] : 0;

            NSData *initData = nil;
            if ([bd[@"data_b64"] isKindOfClass:[NSString class]] && [(NSString *)bd[@"data_b64"] length] > 0) {
                initData = [[NSData alloc] initWithBase64EncodedString:(NSString *)bd[@"data_b64"]
                                                               options:NSDataBase64DecodingIgnoreUnknownCharacters];
                if (!initData) {
                    emit_litmus_error(devName, gpuFamily, fnName, @"invalid base64 in litmus buffer");
                    return 1;
                }
            }
            NSUInteger outLen = (reqLen > 0) ? reqLen : (initData ? initData.length : 16 * sizeof(uint32_t));
            NSUInteger needLen = offset + outLen;
            if (initData && offset + initData.length > needLen) {
                needLen = offset + initData.length;
            }
            NSUInteger allocLen = (needLen > 0) ? needLen : sizeof(uint32_t);
            id<MTLBuffer> buf = [device newBufferWithLength:allocLen options:MTLResourceStorageModeShared];
            if (!buf) {
                emit_litmus_error(devName, gpuFamily, fnName, @"failed to allocate litmus buffer");
                return 1;
            }
            NSMutableDictionary *rec = [@{
                @"index": @(idx),
                @"offset": @(offset),
                @"out_len": @(outLen),
                @"alloc_len": @(allocLen),
                @"buffer": buf,
            } mutableCopy];
            if (initData) {
                rec[@"init_data"] = initData;
            }
            [boundBuffers addObject:rec];

            if (explicitHistSlot && idx == [explicitHistSlot unsignedIntegerValue]) {
                histArrIdx = (NSInteger)i;
            } else if (histArrIdx < 0 &&
                       (([bd[@"is_histogram"] isKindOfClass:[NSNumber class]] && [(NSNumber *)bd[@"is_histogram"] boolValue]) ||
                        ([bd[@"histogram"] isKindOfClass:[NSNumber class]] && [(NSNumber *)bd[@"histogram"] boolValue]))) {
                histArrIdx = (NSInteger)i;
            }
        }
        if (histArrIdx < 0) {
            histArrIdx = (NSInteger)(boundBuffers.count - 1);
        }
    } else {
        NSUInteger defaultBytes = 16 * sizeof(uint32_t);
        id<MTLBuffer> buf = [device newBufferWithLength:defaultBytes options:MTLResourceStorageModeShared];
        if (!buf) {
            emit_litmus_error(devName, gpuFamily, fnName, @"failed to allocate default histogram buffer");
            return 1;
        }
        [boundBuffers addObject:@{
            @"index": @(0),
            @"offset": @(0),
            @"out_len": @(defaultBytes),
            @"alloc_len": @(defaultBytes),
            @"buffer": buf,
        }];
        histArrIdx = 0;
    }

    // Optional bytes_args
    NSMutableArray<NSDictionary *> *boundBytes = [NSMutableArray array];
    id bytesObj = spec[@"bytes_args"];
    if ([bytesObj isKindOfClass:[NSArray class]]) {
        for (id item in (NSArray *)bytesObj) {
            if (![item isKindOfClass:[NSDictionary class]]) continue;
            NSDictionary *bd = (NSDictionary *)item;
            if (![bd[@"index"] isKindOfClass:[NSNumber class]] ||
                ![bd[@"data_b64"] isKindOfClass:[NSString class]]) {
                continue;
            }
            NSData *data = [[NSData alloc] initWithBase64EncodedString:(NSString *)bd[@"data_b64"]
                                                               options:NSDataBase64DecodingIgnoreUnknownCharacters];
            if (data && data.length > 0) {
                [boundBytes addObject:@{
                    @"index": bd[@"index"],
                    @"data": data,
                }];
            }
        }
    }

    NSDictionary *histEntry = boundBuffers[(NSUInteger)histArrIdx];
    NSUInteger histLen = [histEntry[@"out_len"] unsignedIntegerValue];
    NSUInteger histCount = histLen / sizeof(uint32_t);
    uint64_t *histAcc = (histCount > 0) ? (uint64_t *)calloc(histCount, sizeof(uint64_t)) : NULL;
    if (histCount > 0 && !histAcc) {
        emit_litmus_error(devName, gpuFamily, fnName, @"out of memory allocating histogram accumulator");
        return 1;
    }

    uint64_t t0 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
    for (NSUInteger r = 0; r < runs; r++) {
        for (NSDictionary *be in boundBuffers) {
            id<MTLBuffer> buf = be[@"buffer"];
            NSUInteger allocLen = [be[@"alloc_len"] unsignedIntegerValue];
            memset(buf.contents, 0, allocLen);
            NSData *initData = be[@"init_data"];
            if (initData && initData.length > 0) {
                NSUInteger offset = [be[@"offset"] unsignedIntegerValue];
                memcpy((uint8_t *)buf.contents + offset, initData.bytes, initData.length);
            }
        }
        id<MTLCommandBuffer> cmdBuf = [queue commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cmdBuf computeCommandEncoder];
        if (!cmdBuf || !enc) {
            free(histAcc);
            emit_litmus_error(devName, gpuFamily, fnName, @"failed to create litmus command buffer/encoder");
            return 1;
        }
        [enc setComputePipelineState:pso];
        for (NSDictionary *be in boundBuffers) {
            id<MTLBuffer> buf = be[@"buffer"];
            NSUInteger offset = [be[@"offset"] unsignedIntegerValue];
            NSUInteger idx = [be[@"index"] unsignedIntegerValue];
            [enc setBuffer:buf offset:offset atIndex:idx];
        }
        for (NSDictionary *by in boundBytes) {
            NSData *data = by[@"data"];
            NSUInteger idx = [by[@"index"] unsignedIntegerValue];
            [enc setBytes:data.bytes length:data.length atIndex:idx];
        }
        if ([dispatchKind isEqualToString:@"threads"]) {
            [enc dispatchThreads:grid threadsPerThreadgroup:tg];
        } else {
            [enc dispatchThreadgroups:grid threadsPerThreadgroup:tg];
        }
        [enc endEncoding];
        [cmdBuf commit];
        [cmdBuf waitUntilCompleted];
        if (cmdBuf.status != MTLCommandBufferStatusCompleted) {
            free(histAcc);
            emit_litmus_error(devName, gpuFamily, fnName,
                              cmdBuf.error ? cmdBuf.error.localizedDescription : @"litmus GPU execution failed");
            return 1;
        }
        id<MTLBuffer> histBuf = histEntry[@"buffer"];
        NSUInteger histOff = [histEntry[@"offset"] unsignedIntegerValue];
        const uint32_t *u32 = (const uint32_t *)((const uint8_t *)histBuf.contents + histOff);
        for (NSUInteger j = 0; j < histCount; j++) {
            histAcc[j] += (uint64_t)u32[j];
        }
    }
    uint64_t t1 = clock_gettime_nsec_np(CLOCK_UPTIME_RAW);
    uint64_t elapsedNs = (t1 >= t0) ? (t1 - t0) : 0;

    NSMutableArray<NSNumber *> *histOut = [NSMutableArray arrayWithCapacity:histCount];
    for (NSUInteger j = 0; j < histCount; j++) {
        [histOut addObject:@(histAcc[j])];
    }
    free(histAcc);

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
        if (argc < 2) {
            print_usage();
            return 2;
        }
        if (strcmp(argv[1], "--info") == 0) {
            if (argc != 2) {
                print_usage();
                return 2;
            }
            return cmd_info();
        }
        if (strcmp(argv[1], "--replay") == 0) {
            if (argc != 3) {
                print_usage();
                return 2;
            }
            return cmd_replay(argv[0], argv[2]);
        }
        if (strcmp(argv[1], "--litmus") == 0) {
            if (argc != 3) {
                print_usage();
                return 2;
            }
            return cmd_litmus(argv[2]);
        }
        if (strcmp(argv[1], "--help") == 0 || strcmp(argv[1], "-h") == 0) {
            print_usage();
            return 0;
        }

        // Check if --record mode was requested (before any `--` separator).
        BOOL isRecord = NO;
        for (int i = 1; i < argc; i++) {
            if (strcmp(argv[i], "--") == 0) break;
            if (strcmp(argv[i], "--record") == 0) {
                isRecord = YES;
                break;
            }
        }
        if (isRecord) {
            const char *outDir = NULL;
            const char *dylibPath = NULL;
            int sepIdx = -1;
            for (int i = 1; i < argc; i++) {
                if (strcmp(argv[i], "--") == 0) {
                    sepIdx = i;
                    break;
                } else if (strcmp(argv[i], "--record") == 0) {
                    if (i + 1 >= argc || strcmp(argv[i + 1], "--") == 0) {
                        print_json(@{
                            @"ok": @NO,
                            @"error": @"--record requires a value (<out-dir>)",
                        });
                        return 2;
                    }
                    outDir = argv[++i];
                } else if (strcmp(argv[i], "--dylib") == 0) {
                    if (i + 1 >= argc || strcmp(argv[i + 1], "--") == 0) {
                        print_json(@{
                            @"ok": @NO,
                            @"error": @"--dylib requires a value (<path>)",
                        });
                        return 2;
                    }
                    dylibPath = argv[++i];
                } else {
                    print_json(@{
                        @"ok": @NO,
                        @"error": [NSString stringWithFormat:@"invalid --record argument: %s", argv[i]],
                    });
                    return 2;
                }
            }
            if (!outDir || !*outDir || sepIdx < 0 || sepIdx + 1 >= argc) {
                print_json(@{
                    @"ok": @NO,
                    @"error": @"--record requires <out-dir> and -- <cmd> [args...]",
                });
                return 2;
            }
            return cmd_record(outDir, dylibPath, argc - (sepIdx + 1), &argv[sepIdx + 1]);
        }

        const char *libPath = NULL;
        const char *kernelName = NULL;
        const char *gridStr = NULL;
        const char *tgStr = NULL;
        NSUInteger numBuffers = 4;
        NSUInteger bufBytes = 4096;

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
                    print_json(@{
                        @"ok": @NO,
                        @"error": @"invalid --buffers count (expected non-negative integer)",
                    });
                    return 2;
                }
            } else if (strcmp(argv[i], "--buf-bytes") == 0 && i + 1 < argc) {
                if (!parse_uint_arg(argv[++i], &bufBytes, NO)) {
                    print_json(@{
                        @"ok": @NO,
                        @"error": @"invalid --buf-bytes size (expected positive integer)",
                    });
                    return 2;
                }
            } else {
                print_usage();
                return 2;
            }
        }

        if (!libPath || !kernelName || !gridStr || !tgStr) {
            print_usage();
            return 2;
        }

        MTLSize grid, tg;
        if (!parse_size3(gridStr, &grid) || !parse_size3(tgStr, &tg)) {
            print_json(@{
                @"ok": @NO,
                @"error": @"invalid --grid or --tg dimensions (expected positive N or WxHxD)",
            });
            return 2;
        }

        return cmd_run(libPath, kernelName, grid, tg, numBuffers, bufBytes);
    }
}
