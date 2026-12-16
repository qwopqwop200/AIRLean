#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <dlfcn.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

typedef void (*mark_fn)(const char *);
typedef void (*ext_push_fn)(unsigned long long, unsigned long long);
typedef void (*ext_pop_fn)(unsigned long long);
typedef void (*ext_range_fn)(unsigned long long, unsigned long long, unsigned long long, const char *);
typedef void (*ext_range_end_fn)(unsigned long long, unsigned long long);

static id<MTLDevice> g_dev;
static id<MTLCommandQueue> g_q;
static id<MTLComputePipelineState> g_pso;
static mark_fn g_mark;
static ext_push_fn g_push;
static ext_pop_fn g_pop;
static ext_range_fn g_range;
static ext_range_end_fn g_range_end;

static void *worker(void *arg) {
    int tid = *(int *)arg;
    @autoreleasepool {
        for (int i = 0; i < 6; i++) {
            if (g_mark) g_mark("tsan-stress");
            if (g_push && g_pop) {
                unsigned long long fake = 0x100000ULL + (unsigned long long)tid * 0x1000ULL + (unsigned long long)i;
                g_push(fake, 64);
                g_pop(fake);
            }
            if (g_range && g_range_end) {
                unsigned long long fake = 0x200000ULL + (unsigned long long)tid * 0x1000ULL;
                g_range(fake, 0, 64, "annotation");
                g_range_end(fake, 0);
            }
            if (g_pso && g_q) {
                id<MTLBuffer> buf = [g_dev newBufferWithLength:256 options:MTLResourceStorageModeShared];
                id<MTLCommandBuffer> cb = [g_q commandBuffer];
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                [enc setComputePipelineState:g_pso];
                [enc setBuffer:buf offset:0 atIndex:0];
                int val = tid * 100 + i;
                [enc setBytes:&val length:sizeof(val) atIndex:1];
                [enc dispatchThreads:MTLSizeMake(16, 1, 1) threadsPerThreadgroup:MTLSizeMake(16, 1, 1)];
                [enc endEncoding];
                [cb commit];
                [cb waitUntilCompleted];
            }
        }
    }
    return NULL;
}

int main(void) {
    @autoreleasepool {
        g_mark = (mark_fn)dlsym(RTLD_DEFAULT, "mtlrec_mark");
        g_push = (ext_push_fn)dlsym(RTLD_DEFAULT, "mtlrec_extent_push");
        g_pop = (ext_pop_fn)dlsym(RTLD_DEFAULT, "mtlrec_extent_pop");
        g_range = (ext_range_fn)dlsym(RTLD_DEFAULT, "mtlrec_extent_range");
        g_range_end = (ext_range_end_fn)dlsym(RTLD_DEFAULT, "mtlrec_extent_range_end");
        const char *no_gpu = getenv("AIRLEAN_NO_GPU");
        if (!no_gpu || strcmp(no_gpu, "1") != 0) {
            g_dev = MTLCreateSystemDefaultDevice();
            if (g_dev) {
                g_q = [g_dev newCommandQueue];
                NSError *err = nil;
                id<MTLLibrary> lib = [g_dev newLibraryWithSource:
                    @"kernel void stress_k(device int *out [[buffer(0)]], constant int &v [[buffer(1)]], uint i [[thread_position_in_grid]]) { out[i] = v + int(i); }"
                    options:nil error:&err];
                if (lib) {
                    id<MTLFunction> fn = [lib newFunctionWithName:@"stress_k"];
                    g_pso = [g_dev newComputePipelineStateWithFunction:fn error:&err];
                }
            }
        }
        pthread_t th[4];
        int ids[4] = {0, 1, 2, 3};
        for (int t = 0; t < 4; t++) pthread_create(&th[t], NULL, worker, &ids[t]);
        for (int t = 0; t < 4; t++) pthread_join(th[t], NULL);
    }
    return 0;
}
