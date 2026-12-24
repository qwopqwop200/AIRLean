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
 */

#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

static void print_usage(void) {
    fprintf(stderr,
            "usage:\n"
            "  airlean-metal-host --info\n"
            "  airlean-metal-host --run <file.metallib> --kernel <name> --grid <N|WxHxD> --tg <T|TxTyTz>"
            " [--buffers <K>] [--buf-bytes <B>]\n");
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
