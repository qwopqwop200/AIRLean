// Multi-threaded Metal stress harness used by scripts/preflight.sh (--only recorder) under ThreadSanitizer
// to exercise concurrent command encoding, shared events, marks, extents, and log rotation.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <dlfcn.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

typedef void (*mark_fn)(const char *);
typedef void (*ext_push_fn)(unsigned long long, unsigned long long);
typedef void (*ext_pop_fn)(unsigned long long);
typedef void (*ext_range_fn)(unsigned long long, unsigned long long, unsigned long long);
typedef void (*ext_range_end_fn)(unsigned long long, unsigned long long);
typedef int (*rotate_fn)(const char *);

static id<MTLDevice> g_dev;
static id<MTLCommandQueue> g_q;
static id<MTLComputePipelineState> g_pso;
static id<MTLBuffer> g_shared_buf;
static id<MTLSharedEvent> g_shared_ev;
static mark_fn g_mark;
static ext_push_fn g_push;
static ext_pop_fn g_pop;
static ext_range_fn g_range;
static ext_range_end_fn g_range_end;
static rotate_fn g_rotate;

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
                g_range(fake, 0, 64);
                g_range_end(fake, 0);
            }
            if (g_shared_ev) {
                // Stress kSeen / RecEventSeen concurrent signaledValue polling + setSignaledValue:
                [g_shared_ev setSignaledValue:(uint64_t)(tid * 16 + i + 1)];
                (void)[g_shared_ev signaledValue];
                (void)[g_shared_ev signaledValue];
            }
            if (g_pso && g_q) {
                id<MTLBuffer> buf = [g_dev newBufferWithLength:256 options:MTLResourceStorageModeShared];
                id<MTLCommandBuffer> cb = [g_q commandBuffer];
                id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
                [enc setComputePipelineState:g_pso];
                // Bind shared buffer across threads to stress RecBufTag->gen / g_gen
                [enc setBuffer:(i % 2 == 0 && g_shared_buf ? g_shared_buf : buf) offset:0 atIndex:0];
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

typedef struct {
    id<MTLComputeCommandEncoder> enc;
    id<MTLBuffer> buf;
    int tid;
} RaceArg;

static void *enc_race_worker(void *arg) {
    RaceArg *ra = (RaceArg *)arg;
    @autoreleasepool {
        for (int i = 0; i < 64; i++) {
            int val = ra->tid * 1000 + i;
            [ra->enc setBuffer:ra->buf offset:0 atIndex:0];
            [ra->enc setBytes:&val length:sizeof(val) atIndex:1];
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
        g_rotate = (rotate_fn)dlsym(RTLD_DEFAULT, "mtlrec_rotate");
        const char *no_gpu = getenv("AIRLEAN_NO_GPU");
        if (!no_gpu || strcmp(no_gpu, "1") != 0) {
            g_dev = MTLCreateSystemDefaultDevice();
            if (g_dev) {
                g_q = [g_dev newCommandQueue];
                g_shared_buf = [g_dev newBufferWithLength:256 options:MTLResourceStorageModeShared];
                g_shared_ev = [g_dev newSharedEvent];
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

        // Stress e->busy_sel contention on a shared compute encoder (serialized inside enc_busy_in)
        if (g_q && g_shared_buf) {
            id<MTLCommandBuffer> rcb = [g_q commandBuffer];
            id<MTLComputeCommandEncoder> renc = [rcb computeCommandEncoder];
            RaceArg ra0 = {renc, g_shared_buf, 0};
            RaceArg ra1 = {renc, g_shared_buf, 1};
            pthread_t rt0, rt1;
            pthread_create(&rt0, NULL, enc_race_worker, &ra0);
            pthread_create(&rt1, NULL, enc_race_worker, &ra1);
            pthread_join(rt0, NULL);
            pthread_join(rt1, NULL);
            [renc endEncoding];
        }

        // Rotate recording and re-run workers to stress g_gen + RecBufTag->gen + write_line across rotation
        const char *out_env = getenv("MTLREC_OUT");
        if (g_rotate && out_env && *out_env) {
            char rot[1024];
            snprintf(rot, sizeof rot, "%s.rot.jsonl", out_env);
            if (g_rotate(rot) == 0) {
                for (int t = 0; t < 4; t++) pthread_create(&th[t], NULL, worker, &ids[t]);
                for (int t = 0; t < 4; t++) pthread_join(th[t], NULL);
            }
        }
    }
    return 0;
}
