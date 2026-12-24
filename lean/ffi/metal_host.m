/*
 * airlean-metal-host (lean/ffi/metal_host.m)
 *
 * Standalone Python-free Objective-C Metal host bridge for AIRLean.
 *
 * TCB BOUNDARY NOTICE:
 *   This file is the OS / Apple Metal host boundary and lives 100% OUTSIDE
 *   Lean 4's Trusted Computing Base. It is compiled into an independent native
 *   executable (`out/bin/airlean-metal-host`) using `scripts/build_native_host.sh`
 *   and is NEVER linked into Lean via `@[extern]`, `@[export]`, or `unsafe`.
 *   Pure Lean 4 code (`lean/Cmd/NativeCli.lean`) communicates with this binary
 *   strictly over process stdout JSON via `IO.Process`.
 *
 * Usage:
 *   airlean-metal-host --info
 *   airlean-metal-host --run <file.metallib> --kernel <name> --grid <N|WxHxD> --tg <T|TxTyTz>
 *                      [--buffers <K>] [--buf-bytes <B>]
 *   airlean-metal-host --record <out-dir> [--dylib <path>] -- <cmd> [args...]
 */

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <crt_externs.h>
#include <errno.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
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
        char *end = NULL;
        unsigned long long v = strtoull(p, &end, 10);
        if (end == p || v == 0) {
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
        @"airlean/record/libairlean_interpose.dylib",
        @"out/cache/record/libmtlrec.dylib",
        @"../out/recorder/libairlean_interpose.dylib",
        @"../airlean/record/libairlean_interpose.dylib",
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
            : @"interpose dylib not found in default paths (out/recorder/libairlean_interpose.dylib, airlean/record/libairlean_interpose.dylib); pass --dylib <path>";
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

static void print_usage(void) {
    fprintf(stderr,
            "usage:\n"
            "  airlean-metal-host --info\n"
            "  airlean-metal-host --run <file.metallib> --kernel <name> --grid <N|WxHxD> --tg <T|TxTyTz>"
            " [--buffers <K>] [--buf-bytes <B>]\n"
            "  airlean-metal-host --record <out-dir> [--dylib <path>] -- <cmd> [args...]\n");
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
                } else if (strcmp(argv[i], "--record") == 0 && i + 1 < argc && strcmp(argv[i + 1], "--") != 0) {
                    outDir = argv[++i];
                } else if (strcmp(argv[i], "--dylib") == 0 && i + 1 < argc && strcmp(argv[i + 1], "--") != 0) {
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
                numBuffers = (NSUInteger)strtoull(argv[++i], NULL, 10);
            } else if (strcmp(argv[i], "--buf-bytes") == 0 && i + 1 < argc) {
                bufBytes = (NSUInteger)strtoull(argv[++i], NULL, 10);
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
        if (bufBytes == 0) {
            bufBytes = 4096;
        }

        return cmd_run(libPath, kernelName, grid, tg, numBuffers, bufBytes);
    }
}
