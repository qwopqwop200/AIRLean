#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

int main(void) {
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) return 2;
        NSError *err = nil;
        NSURL *url = [NSURL fileURLWithPath:@METALLIB_PATH];
        id<MTLLibrary> lib = [dev newLibraryWithURL:url error:&err];
        if (!lib) return 3;
        id<MTLFunction> fn = [lib newFunctionWithName:@"vec_add"];
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
        if (!pso) return 4;
        constexpr NSUInteger n = 64;
        id<MTLBuffer> a = [dev newBufferWithLength:n * sizeof(float) options:MTLResourceStorageModeShared];
        id<MTLBuffer> b = [dev newBufferWithLength:n * sizeof(float) options:MTLResourceStorageModeShared];
        float *ap = (float *)a.contents;
        for (NSUInteger i = 0; i < n; ++i) ap[i] = (float)i;
        id<MTLCommandQueue> q = [dev newCommandQueue];
        id<MTLCommandBuffer> cb = [q commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:pso];
        [enc setBuffer:a offset:0 atIndex:0];
        [enc setBuffer:b offset:0 atIndex:1];
        [enc dispatchThreads:MTLSizeMake(n, 1, 1) threadsPerThreadgroup:MTLSizeMake(32, 1, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        float *bp = (float *)b.contents;
        for (NSUInteger i = 0; i < n; ++i) {
            if (bp[i] != (float)i + 1.0f) return 5;
        }
    }
    return 0;
}
