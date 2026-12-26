// Multi-threaded Metal stress harness used by scripts/preflight.sh (--only recorder) under ThreadSanitizer
// to exercise concurrent command encoding, shared events, marks, extents, and log rotation.
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <dlfcn.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef void (*mark_fn)(const char *);
typedef void (*ext_push_fn)(unsigned long long, unsigned long long);
typedef void (*ext_pop_fn)(unsigned long long);
typedef void (*ext_range_fn)(unsigned long long, unsigned long long, unsigned long long);
typedef void (*ext_range_end_fn)(unsigned long long, unsigned long long);
typedef int (*rotate_fn)(const char *);
typedef long (*seq_fn)(void);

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
static seq_fn g_seq;
static atomic_int g_worker_err = 0;

#define FAIL(...) do { fprintf(stderr, "tsan_stress: " __VA_ARGS__); return 1; } while (0)
#define WORKER_FAIL(...) do { fprintf(stderr, "tsan_stress: " __VA_ARGS__); atomic_store(&g_worker_err, 1); return NULL; } while (0)
#define LOAD_SYM(var, T, name) do { \
    if (!((var) = (T)dlsym(RTLD_DEFAULT, (name)))) { \
        const char *_e = dlerror(); \
        FAIL("missing required symbol %s (%s)\n", (name), _e ? _e : "not found"); \
    } \
} while (0)

static void *worker(void *arg) {
    int tid = *(int *)arg;
    @autoreleasepool {
        for (int i = 0; i < 6; i++) {
            g_mark("tsan-stress");
            unsigned long long fake = 0x100000ULL + (unsigned long long)tid * 0x1000ULL + (unsigned long long)i;
            g_push(fake, 64);
            g_pop(fake);
            unsigned long long rfake = 0x200000ULL + (unsigned long long)tid * 0x1000ULL;
            g_range(rfake, 0, 64);
            g_range_end(rfake, 0);
            if (g_shared_ev) {
                [g_shared_ev setSignaledValue:(uint64_t)(tid * 16 + i + 1)];
                (void)[g_shared_ev signaledValue];
                (void)[g_shared_ev signaledValue];
            }
            if (g_pso && g_q) {
                id<MTLBuffer> buf = [g_dev newBufferWithLength:256 options:MTLResourceStorageModeShared];
                id<MTLCommandBuffer> cb = [g_q commandBuffer];
                id<MTLComputeCommandEncoder> enc = cb ? [cb computeCommandEncoder] : nil;
                if (!buf || !cb || !enc) WORKER_FAIL("failed to allocate Metal buffer/commandBuffer/encoder\n");
                [enc setComputePipelineState:g_pso];
                [enc setBuffer:(i % 2 == 0 && g_shared_buf ? g_shared_buf : buf) offset:0 atIndex:0];
                int val = tid * 100 + i;
                [enc setBytes:&val length:sizeof(val) atIndex:1];
                [enc dispatchThreads:MTLSizeMake(16, 1, 1) threadsPerThreadgroup:MTLSizeMake(16, 1, 1)];
                [enc endEncoding];
                [cb commit];
                [cb waitUntilCompleted];
                if ([cb error] != nil)
                    WORKER_FAIL("command buffer error: %s\n", [[[cb error] localizedDescription] UTF8String]);
            }
        }
    }
    return NULL;
}

typedef struct {
    id<MTLComputeCommandEncoder> enc;
    id<MTLBuffer> buf;
    atomic_int *ready;
    int tid;
} RaceArg;

static void *enc_race_worker(void *arg) {
    RaceArg *ra = (RaceArg *)arg;
    atomic_fetch_add_explicit(ra->ready, 1, memory_order_acq_rel);
    while (atomic_load_explicit(ra->ready, memory_order_acquire) < 2) sched_yield();
    @autoreleasepool {
        for (int i = 0; i < 64; i++) {
            int val = ra->tid * 1000 + i;
            [ra->enc setBuffer:ra->buf offset:0 atIndex:0];
            [ra->enc setBytes:&val length:sizeof(val) atIndex:1];
        }
    }
    return NULL;
}

static int run_workers(int count) {
    pthread_t th[4];
    int ids[4] = {0, 1, 2, 3}, created = 0, status = 0, rc;
    for (int t = 0; t < count; t++) {
        if ((rc = pthread_create(&th[t], NULL, worker, &ids[t])) != 0) {
            fprintf(stderr, "tsan_stress: pthread_create(%d) failed: %s\n", t, strerror(rc));
            status = 1;
            break;
        }
        created++;
    }
    for (int t = 0; t < created; t++) {
        if ((rc = pthread_join(th[t], NULL)) != 0) {
            fprintf(stderr, "tsan_stress: pthread_join(%d) failed: %s\n", t, strerror(rc));
            status = 1;
        }
    }
    return status || atomic_load(&g_worker_err) != 0;
}

int main(void) {
    @autoreleasepool {
        LOAD_SYM(g_mark, mark_fn, "mtlrec_mark");
        LOAD_SYM(g_push, ext_push_fn, "mtlrec_extent_push");
        LOAD_SYM(g_pop, ext_pop_fn, "mtlrec_extent_pop");
        LOAD_SYM(g_range, ext_range_fn, "mtlrec_extent_range");
        LOAD_SYM(g_range_end, ext_range_end_fn, "mtlrec_extent_range_end");
        LOAD_SYM(g_rotate, rotate_fn, "mtlrec_rotate");
        LOAD_SYM(g_seq, seq_fn, "mtlrec_seq");

        const char *no_gpu = getenv("AIRLEAN_NO_GPU");
        if (!(no_gpu && *no_gpu && strcmp(no_gpu, "0") != 0) && (g_dev = MTLCreateSystemDefaultDevice())) {
            g_q = [g_dev newCommandQueue];
            g_shared_buf = [g_dev newBufferWithLength:256 options:MTLResourceStorageModeShared];
            g_shared_ev = [g_dev newSharedEvent];
            NSError *err = nil;
            id<MTLLibrary> lib = [g_dev newLibraryWithSource:
                @"kernel void stress_k(device int *out [[buffer(0)]], constant int &v [[buffer(1)]], uint i [[thread_position_in_grid]]) { out[i] = v + int(i); }"
                options:nil error:&err];
            id<MTLFunction> fn = lib ? [lib newFunctionWithName:@"stress_k"] : nil;
            g_pso = fn ? [g_dev newComputePipelineStateWithFunction:fn error:&err] : nil;
            if (!g_q || !g_shared_buf || !g_shared_ev || !lib || !fn || !g_pso)
                FAIL("Metal setup failed: %s\n", err ? [[err localizedDescription] UTF8String] : "nil Metal object");
        }
        if (run_workers(4) != 0) return 1;

        if (g_q && g_shared_buf && g_seq() >= 0) {
            id<MTLCommandBuffer> rcb = [g_q commandBuffer];
            id<MTLComputeCommandEncoder> renc = rcb ? [rcb computeCommandEncoder] : nil;
            if (!rcb || !renc) FAIL("failed to create race command buffer/encoder\n");
            atomic_int ready = 0;
            RaceArg ra[2] = {{renc, g_shared_buf, &ready, 0}, {renc, g_shared_buf, &ready, 1}};
            pthread_t rt[2];
            int rc0 = pthread_create(&rt[0], NULL, enc_race_worker, &ra[0]);
            if (rc0 != 0) { [renc endEncoding]; FAIL("pthread_create(rt0) failed: %s\n", strerror(rc0)); }
            int rc1 = pthread_create(&rt[1], NULL, enc_race_worker, &ra[1]);
            if (rc1 != 0) {
                atomic_store_explicit(&ready, 2, memory_order_release);
                (void)pthread_join(rt[0], NULL);
                [renc endEncoding];
                FAIL("pthread_create(rt1) failed: %s\n", strerror(rc1));
            }
            int jr0 = pthread_join(rt[0], NULL), jr1 = pthread_join(rt[1], NULL);
            [renc endEncoding];
            if (jr0 || jr1) FAIL("pthread_join(enc_race) failed: %d / %d\n", jr0, jr1);
        }

        const char *out_env = getenv("MTLREC_OUT");
        if (out_env && *out_env) {
            char rot[1024];
            int n = snprintf(rot, sizeof rot, "%s.rot.jsonl", out_env);
            if (n < 0 || (size_t)n >= sizeof rot) FAIL("MTLREC_OUT too long for rotation path\n");
            long active = g_seq();
            int rrc = g_rotate(rot);
            if (rrc == 0) {
                if (run_workers(4) != 0) return 1;
            } else if (!(rrc == -1 && active < 0)) {
                FAIL("mtlrec_rotate(%s) failed with rc=%d (active=%ld)\n", rot, rrc, active);
            }
        }
    }
    return 0;
}
