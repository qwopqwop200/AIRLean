// device_queue.m — Device, library, function-constant, heap, residency-set, queue & command-buffer hooks
#import "internal.h"

// --------------------------------------------------------------------------- device hooks

static void touch_heap_buffers(RecCB *cb, NSArray *heaps) {
    if (!cb || !heaps.count) return;
    NSMutableArray *hits = [NSMutableArray array];
    LOCK;
    for (size_t i = 0; i < g_bufreg_n; i++) {
        RecBufRef *r = (__bridge RecBufRef *)g_bufreg[i].ref;
        if (!r || r->dead) continue;
        id<MTLBuffer> b = r->buf;
        if (b) [hits addObject:b];
    }
    UNLOCK;
    for (id<MTLBuffer> b in hits) {
        id<MTLHeap> h = nil;
        @try { h = b.heap; } @catch (NSException *ex) {}
        if (h && [heaps containsObject:h]) touch(cb, b);
    }
}

static void touch_indirect_writes(RecCB *cb, RecEnc *e) {
    if (!cb || !e) return;
    NSMutableArray *heaps = [NSMutableArray array];
    if (e->used.count) {
        for (id r in e->used.allObjects) {
            if ([r conformsToProtocol:@protocol(MTLBuffer)]) touch(cb, r);
            else if ([r conformsToProtocol:@protocol(MTLTexture)]) {
                id tb = texture_buffer((id<MTLTexture>)r);
                if (tb) touch(cb, tb);
            }
        }
    }
    if (e->usedHeaps.count) [heaps addObjectsFromArray:e->usedHeaps.allObjects];
    NSMutableArray *rsetObjs = [NSMutableArray array];
    LOCK;
    id qobj = cb->queueObj;
    NSHashTable *qsets = qobj ? objc_getAssociatedObject(qobj, kQRsets) : nil;
    BOOL unknownQ = (cb->isMtl4 || qobj == nil);
    for (RecRSet *rs in g_rsets) {
        if (rs->requested ||
            (cb->rsets && [cb->rsets containsObject:rs]) ||
            (qsets && [qsets containsObject:rs]) ||
            (unknownQ && rs->queues.anyObject != nil)) {
            [rsetObjs addObject:rs];
        }
    }
    UNLOCK;
    for (RecRSet *rs in rsetObjs) {
        NSArray *allocs = nil;
        LOCK;
        if (rs->committed.count) allocs = [rs->committed.allObjects copy];
        UNLOCK;
        for (id a in allocs) {
            if ([a conformsToProtocol:@protocol(MTLBuffer)]) touch(cb, a);
            else if ([a conformsToProtocol:@protocol(MTLHeap)]) [heaps addObject:a];
            else if ([a conformsToProtocol:@protocol(MTLTexture)]) {
                id tb = texture_buffer((id<MTLTexture>)a);
                if (tb) touch(cb, tb);
            }
        }
    }
    if (heaps.count) touch_heap_buffers(cb, heaps);
}

MTLREC_INTERNAL void record_dispatch_state_post_touch(RecCB *cb, RecEnc *e, NSArray *bound, long seq) {
    if (!cb) return;
    for (NSArray *a in bound) {
        touch(cb, a[1]);
        if (g_after_on && [a[0] integerValue] >= 0) {
            LOCK; [cb->afters addObject:@[@(seq), a[0], wbox(a[1]), a[2], [NSNull null]]]; UNLOCK;
        }
    }
    touch_indirect_writes(cb, e);
}

MTLREC_INTERNAL void hook_device_class(Class c) {
    CLAIM_GUARD(@"device", c);
    hook_device_dylib(c);

    HOOK(c, "newLibraryWithSource:options:error:", ^void *(id self, NSString *src, MTLCompileOptions *o, void *err) {
        ENTER(_n); CALLER;
        NSString *srcCopy = outer ? ([src copy] ?: @"") : nil;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_ooe)_o)(self, _s, src, o, ep);
        if (outer) {
            if (r) lib_created((__bridge id)r, @{@"library_kind": @"source", @"source": srcCopy,
                                                 @"compile_options": compile_options_dict(o)}, _img);
            else record_build_failure(@"library", @"newLibraryWithSource:options:error:", nil, nil, _img,
                                      err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithSource:options:completionHandler:", ^void(id self, NSString *src, MTLCompileOptions *o, MTLNewLibraryCompletionHandler h) {
        ENTER(_n); CALLER;
        NSDictionary *p = outer ? @{@"library_kind": @"source", @"source": [src copy] ?: @"", @"compile_options": compile_options_dict(o)} : nil;
        MTLNewLibraryCompletionHandler w = ^(id<MTLLibrary> lib, NSError *e) {
            t_depth++;
            if (lib) lib_created(lib, p, _img);
            else record_build_failure(@"library", @"newLibraryWithSource:options:completionHandler:", nil, nil, _img, e);
            t_depth--;
            AS_PROGRAM(h(lib, e));
        };
        ((void (*)(id, SEL, id, id, id))_o)(self, _s, src, o, outer ? w : h);
        LEAVE;
    });
    HOOK(c, "newLibraryWithURL:error:", ^void *(id self, NSURL *url, void *err) {
        ENTER(_n); CALLER;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_oe)_o)(self, _s, url, ep);
        if (outer) {
            NSString *lp = url.path ?: url.absoluteString;
            if (r) lib_created((__bridge id)r, @{@"library_kind": @"metallib", @"library_path": lp}, _img);
            else record_build_failure(@"library", @"newLibraryWithURL:error:", nil, lp, _img,
                                      err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithFile:error:", ^void *(id self, NSString *path, void *err) {
        ENTER(_n); CALLER;
        NSString *pathCopy = outer ? ([path copy] ?: @"") : nil;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_oe)_o)(self, _s, path, ep);
        if (outer) {
            if (r) lib_created((__bridge id)r, @{@"library_kind": @"metallib", @"library_path": pathCopy}, _img);
            else record_build_failure(@"library", @"newLibraryWithFile:error:", nil, pathCopy, _img,
                                      err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithData:error:", ^void *(id self, id data, void *err) {
        ENTER(_n); CALLER;
        NSString *loader = outer ? loader_image(__builtin_return_address(0)) : nil;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_oe)_o)(self, _s, data, ep);
        if (outer) {
            if (r) {
                NSString *p = nil;
                if ([data isKindOfClass:[NSData class]]) p = save_lib_data((NSData *)data);
                NSMutableDictionary *prov = [@{@"library_kind": @"metallib", @"library_path": p ?: [NSNull null],
                                               @"library_origin": @"newLibraryWithData"} mutableCopy];
                if (loader) prov[@"loader_image"] = loader;
                lib_created((__bridge id)r, prov, _img);
            } else {
                record_build_failure(@"library", @"newLibraryWithData:error:", nil, nil, loader ?: _img,
                                     err ? err_from_out(err) : local_err);
            }
        }
        LEAVE; return r;
    });
    HOOK(c, "newDefaultLibrary", ^void *(id self) {
        ENTER(_n); CALLER;
        void *r = ((IMP_o)_o)(self, _s);
        if (outer && r) {
            NSString *p = [[NSBundle mainBundle] pathForResource:@"default" ofType:@"metallib"];
            lib_created((__bridge id)r, @{@"library_kind": @"metallib", @"library_path": p ?: [NSNull null]}, _img);
        }
        LEAVE; return r;
    });
    HOOK(c, "newDefaultLibraryWithBundle:error:", ^void *(id self, NSBundle *bundle, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, bundle, err);
        if (outer && r) {
            NSString *p = [bundle pathForResource:@"default" ofType:@"metallib"];
            lib_created((__bridge id)r, @{@"library_kind": @"metallib", @"library_path": p ?: [NSNull null]}, _img);
        }
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithStitchedDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) lib_created((__bridge id)r, stitched_prov(desc), _img);
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithDAG:functions:error:", ^void *(id self, id dag, NSArray *fns, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_ooe)_o)(self, _s, dag, fns, err);
        if (outer && r) lib_created((__bridge id)r, dag_prov(dag, fns), _img);
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithStitchedDescriptor:completionHandler:", ^void(id self, id desc, MTLNewLibraryCompletionHandler h) {
        ENTER(_n); CALLER;
        NSDictionary *p = outer ? stitched_prov(desc) : nil;
        MTLNewLibraryCompletionHandler w = ^(id<MTLLibrary> lib, NSError *e) {
            t_depth++;
            if (lib) lib_created(lib, p, _img);
            t_depth--;
            AS_PROGRAM(h(lib, e));
        };
        ((void (*)(id, SEL, id, id))_o)(self, _s, desc, outer ? w : h);
        LEAVE;
    });

    // ---- compute pipelines
    HOOK(c, "newComputePipelineStateWithFunction:error:", ^void *(id self, id fn, void *err) {
        ENTER(_n); CALLER;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_oe)_o)(self, _s, fn, ep);
        if (outer) {
            if (r) pso_created((__bridge id)r, fn, _img);
            else pso_failed(@"newComputePipelineStateWithFunction:error:", fn, _img,
                            err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithFunction:options:reflection:error:", ^void *(id self, id fn, NSUInteger opt, void *refl, void *err) {
        ENTER(_n); CALLER;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((void *(*)(id, SEL, id, NSUInteger, void *, void *))_o)(self, _s, fn, opt, refl, ep);
        if (outer) {
            if (r) {
                id p = (__bridge id)r;
                pso_created(p, fn, _img);
                if (refl && (opt & (MTLPipelineOptionBindingInfo | MTLPipelineOptionBufferTypeInfo))) {
                    id rf = *(__unsafe_unretained id *)refl;
                    if ([rf isKindOfClass:[MTLComputePipelineReflection class]])
                        pso_capture_res_slots(p, fn, nil, (MTLComputePipelineReflection *)rf);
                }
            }
            else pso_failed(@"newComputePipelineStateWithFunction:options:reflection:error:", fn, _img,
                            err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:options:reflection:error:", ^void *(id self, MTLComputePipelineDescriptor *desc, NSUInteger opt, void *refl, void *err) {
        ENTER(_n); CALLER;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((void *(*)(id, SEL, id, NSUInteger, void *, void *))_o)(self, _s, desc, opt, refl, ep);
        if (outer) {
            if (r) {
                id p = (__bridge id)r;
                pso_desc_created(p, desc, _img);
                if (refl && (opt & (MTLPipelineOptionBindingInfo | MTLPipelineOptionBufferTypeInfo))) {
                    id rf = *(__unsafe_unretained id *)refl;
                    if ([rf isKindOfClass:[MTLComputePipelineReflection class]])
                        pso_capture_res_slots(p, desc.computeFunction, desc, (MTLComputePipelineReflection *)rf);
                }
            }
            else pso_failed(@"newComputePipelineStateWithDescriptor:options:reflection:error:", desc.computeFunction, _img,
                            err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithFunction:completionHandler:", ^void(id self, id fn, MTLNewComputePipelineStateCompletionHandler h) {
        ENTER(_n); CALLER;
        MTLNewComputePipelineStateCompletionHandler w = ^(id<MTLComputePipelineState> p, NSError *e) {
            t_depth++;
            if (p) pso_created(p, fn, _img);
            else pso_failed(@"newComputePipelineStateWithFunction:completionHandler:", fn, _img, e);
            t_depth--;
            AS_PROGRAM(h(p, e));
        };
        ((void (*)(id, SEL, id, id))_o)(self, _s, fn, outer ? w : h);
        LEAVE;
    });
    HOOK(c, "newComputePipelineStateWithFunction:options:completionHandler:", ^void(id self, id fn, NSUInteger opt, MTLNewComputePipelineStateWithReflectionCompletionHandler h) {
        ENTER(_n); CALLER;
        MTLNewComputePipelineStateWithReflectionCompletionHandler w = ^(id<MTLComputePipelineState> p, MTLComputePipelineReflection *rf, NSError *e) {
            t_depth++;
            if (p) {
                pso_created(p, fn, _img);
                if ((opt & (MTLPipelineOptionBindingInfo | MTLPipelineOptionBufferTypeInfo)) &&
                    [rf isKindOfClass:[MTLComputePipelineReflection class]])
                    pso_capture_res_slots(p, fn, nil, rf);
            }
            else pso_failed(@"newComputePipelineStateWithFunction:options:completionHandler:", fn, _img, e);
            t_depth--;
            AS_PROGRAM(h(p, rf, e));
        };
        ((void (*)(id, SEL, id, NSUInteger, id))_o)(self, _s, fn, opt, outer ? w : h);
        LEAVE;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:options:completionHandler:", ^void(id self, MTLComputePipelineDescriptor *desc, NSUInteger opt, MTLNewComputePipelineStateWithReflectionCompletionHandler h) {
        ENTER(_n); CALLER;
        MTLComputePipelineDescriptor *dc = outer ? [desc copy] : nil;  // the program may change desc before h runs
        MTLNewComputePipelineStateWithReflectionCompletionHandler w = ^(id<MTLComputePipelineState> p, MTLComputePipelineReflection *rf, NSError *e) {
            t_depth++;
            if (p) {
                pso_desc_created(p, dc, _img);
                if ((opt & (MTLPipelineOptionBindingInfo | MTLPipelineOptionBufferTypeInfo)) &&
                    [rf isKindOfClass:[MTLComputePipelineReflection class]])
                    pso_capture_res_slots(p, dc.computeFunction, dc, rf);
            }
            else pso_failed(@"newComputePipelineStateWithDescriptor:options:completionHandler:", dc.computeFunction, _img, e);
            t_depth--;
            AS_PROGRAM(h(p, rf, e));
        };
        ((void (*)(id, SEL, id, NSUInteger, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE;
    });

    // ---- render, mesh & tile pipelines
    HOOK(c, "newRenderPipelineStateWithDescriptor:error:", ^void *(id self, MTLRenderPipelineDescriptor *desc, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) {
            id p = (__bridge id)r;
            render_pso_created(p, desc, _img);
            render_pso_capture_res_slots_desc(p, desc, 0, nil);
        }
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:options:reflection:error:", ^void *(id self, MTLRenderPipelineDescriptor *desc, NSUInteger opt, void *refl, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, NSUInteger, void *, void *))_o)(self, _s, desc, opt, refl, err);
        if (outer && r) {
            id p = (__bridge id)r;
            render_pso_created(p, desc, _img);
            id validRf = nil;
            if (refl && (opt & (MTLPipelineOptionBindingInfo | MTLPipelineOptionBufferTypeInfo))) {
                id rf = *(__unsafe_unretained id *)refl;
                if ([rf isKindOfClass:[MTLRenderPipelineReflection class]]) validRf = rf;
            }
            render_pso_capture_res_slots_desc(p, desc, 0, validRf);
        }
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:completionHandler:", ^void(id self, MTLRenderPipelineDescriptor *desc, MTLNewRenderPipelineStateCompletionHandler h) {
        ENTER(_n); CALLER;
        MTLRenderPipelineDescriptor *dc = outer ? [desc copy] : nil;
        MTLNewRenderPipelineStateCompletionHandler w = ^(id<MTLRenderPipelineState> p, NSError *e) {
            t_depth++;
            if (p) {
                render_pso_created(p, dc, _img);
                render_pso_capture_res_slots_desc(p, dc, 0, nil);
            }
            t_depth--;
            AS_PROGRAM(h(p, e));
        };
        ((void (*)(id, SEL, id, id))_o)(self, _s, desc, outer ? w : h);
        LEAVE;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:options:completionHandler:", ^void(id self, MTLRenderPipelineDescriptor *desc, NSUInteger opt, MTLNewRenderPipelineStateWithReflectionCompletionHandler h) {
        ENTER(_n); CALLER;
        MTLRenderPipelineDescriptor *dc = outer ? [desc copy] : nil;
        MTLNewRenderPipelineStateWithReflectionCompletionHandler w = ^(id<MTLRenderPipelineState> p, MTLRenderPipelineReflection *rf, NSError *e) {
            t_depth++;
            if (p) {
                render_pso_created(p, dc, _img);
                id validRf = ((opt & (MTLPipelineOptionBindingInfo | MTLPipelineOptionBufferTypeInfo)) &&
                              [rf isKindOfClass:[MTLRenderPipelineReflection class]]) ? rf : nil;
                render_pso_capture_res_slots_desc(p, dc, 0, validRf);
            }
            t_depth--;
            AS_PROGRAM(h(p, rf, e));
        };
        ((void (*)(id, SEL, id, NSUInteger, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE;
    });
    HOOK(c, "newRenderPipelineStateWithMeshDescriptor:options:reflection:error:", ^void *(id self, id desc, NSUInteger opt, void *refl, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, NSUInteger, void *, void *))_o)(self, _s, desc, opt, refl, err);
        if (outer && r) {
            id p = (__bridge id)r;
            mesh_pso_created(p, desc, _img);
            id validRf = nil;
            if (refl && (opt & (MTLPipelineOptionBindingInfo | MTLPipelineOptionBufferTypeInfo))) {
                id rf = *(__unsafe_unretained id *)refl;
                if ([rf isKindOfClass:[MTLRenderPipelineReflection class]]) validRf = rf;
            }
            render_pso_capture_res_slots_desc(p, desc, 1, validRf);
        }
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithMeshDescriptor:options:completionHandler:", ^void(id self, id desc, NSUInteger opt, MTLNewRenderPipelineStateWithReflectionCompletionHandler h) {
        ENTER(_n); CALLER;
        id dc = outer ? [desc copy] : nil;
        MTLNewRenderPipelineStateWithReflectionCompletionHandler w = ^(id<MTLRenderPipelineState> p, MTLRenderPipelineReflection *rf, NSError *e) {
            t_depth++;
            if (p) {
                mesh_pso_created(p, dc, _img);
                id validRf = ((opt & (MTLPipelineOptionBindingInfo | MTLPipelineOptionBufferTypeInfo)) &&
                              [rf isKindOfClass:[MTLRenderPipelineReflection class]]) ? rf : nil;
                render_pso_capture_res_slots_desc(p, dc, 1, validRf);
            }
            t_depth--;
            AS_PROGRAM(h(p, rf, e));
        };
        ((void (*)(id, SEL, id, NSUInteger, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE;
    });
    HOOK(c, "newRenderPipelineStateWithTileDescriptor:options:reflection:error:", ^void *(id self, id desc, NSUInteger opt, void *refl, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, NSUInteger, void *, void *))_o)(self, _s, desc, opt, refl, err);
        if (outer && r) {
            id p = (__bridge id)r;
            tile_pso_created(p, desc, _img);
            id validRf = nil;
            if (refl && (opt & (MTLPipelineOptionBindingInfo | MTLPipelineOptionBufferTypeInfo))) {
                id rf = *(__unsafe_unretained id *)refl;
                if ([rf isKindOfClass:[MTLRenderPipelineReflection class]]) validRf = rf;
            }
            render_pso_capture_res_slots_desc(p, desc, 2, validRf);
        }
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithTileDescriptor:options:completionHandler:", ^void(id self, id desc, NSUInteger opt, MTLNewRenderPipelineStateWithReflectionCompletionHandler h) {
        ENTER(_n); CALLER;
        id dc = outer ? [desc copy] : nil;
        MTLNewRenderPipelineStateWithReflectionCompletionHandler w = ^(id<MTLRenderPipelineState> p, MTLRenderPipelineReflection *rf, NSError *e) {
            t_depth++;
            if (p) {
                tile_pso_created(p, dc, _img);
                id validRf = ((opt & (MTLPipelineOptionBindingInfo | MTLPipelineOptionBufferTypeInfo)) &&
                              [rf isKindOfClass:[MTLRenderPipelineReflection class]]) ? rf : nil;
                render_pso_capture_res_slots_desc(p, dc, 2, validRf);
            }
            t_depth--;
            AS_PROGRAM(h(p, rf, e));
        };
        ((void (*)(id, SEL, id, NSUInteger, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE;
    });

    // ---- buffers (registry for GPU-pointer resolution) and heaps
    HOOK(c, "newBufferWithLength:options:", ^void *(id self, NSUInteger len, NSUInteger opt) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, len, opt);
        if (outer && r) register_buffer((__bridge id)r);
        LEAVE; return r;
    });
    HOOK(c, "newBufferWithBytes:length:options:", ^void *(id self, const void *p, NSUInteger len, NSUInteger opt) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, opt);
        if (outer && r) register_buffer((__bridge id)r);
        LEAVE; return r;
    });
    HOOK(c, "newBufferWithBytesNoCopy:length:options:deallocator:", ^void *(id self, void *p, NSUInteger len, NSUInteger opt, id dealloc) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, void *, NSUInteger, NSUInteger, id))_o)(self, _s, p, len, opt, dealloc);
        if (outer && r) register_buffer_ex((__bridge id)r, YES);
        LEAVE; return r;
    });
    HOOK(c, "newIndirectCommandBufferWithDescriptor:maxCommandCount:options:", ^void *(id self, id desc, NSUInteger n, NSUInteger opt) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, desc, n, opt);
        if (outer && r) icb_created((__bridge id)r, desc, n, opt);
        LEAVE; return r;
    });
    HOOK(c, "newArgumentEncoderWithArguments:", ^void *(id self, id args) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, args);
        if (r) hook_argenc_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newArgumentEncoderWithBufferBinding:", ^void *(id self, id binding) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, binding);
        if (r) hook_argenc_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newHeapWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (r) hook_heap_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newTextureWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newTextureWithDescriptor:iosurface:plane:", ^void *(id self, id desc, void *surf, NSUInteger plane) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, void *, NSUInteger))_o)(self, _s, desc, surf, plane);
        if (outer && r) {
            id tex = (__bridge id)r;
            register_rid_kind(tex, RID_TEX);
            if (surf) {
                iosurf_resolve_plane_fns();
                IOSurfaceRef sref = (IOSurfaceRef)surf;
                size_t pw = g_iosurf_plane_w ? g_iosurf_plane_w(sref, plane) : 0;
                size_t ph = g_iosurf_plane_h ? g_iosurf_plane_h(sref, plane) : 0;
                size_t pbpr = g_iosurf_plane_bpr ? g_iosurf_plane_bpr(sref, plane) : 0;
                NSDictionary *ioMeta = @{
                    @"iosurface_plane": @(plane),
                    @"plane_width": @(pw),
                    @"plane_height": @(ph),
                    @"plane_bytes_per_row": @(pbpr),
                };
                LOCK;
                objc_setAssociatedObject(tex, kTexIOSurfaceMeta, ioMeta, OBJC_ASSOCIATION_RETAIN);
                UNLOCK;
            }
        }
        LEAVE; return r;
    });
    HOOK(c, "newSharedTextureWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newSharedTextureWithHandle:", ^void *(id self, id h) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, h);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newSamplerStateWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_SMP);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithSize:", ^void *(id self, NSUInteger sz) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, sz);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "newResidencySetWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (r) {
            id rs = (__bridge id)r;
            hook_residency_set_class(object_getClass(rs));
            if (outer) (void)rset_state(rs);
        }
        LEAVE; return r;
    });

    // ---- queues
    HOOK(c, "newCommandQueue", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (r) hook_queue_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newCommandQueueWithMaxCommandBufferCount:", ^void *(id self, NSUInteger n) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, n);
        if (r) hook_queue_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newCommandQueueWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (r) hook_queue_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });

    // ---- IO command queues: their loads write memory outside the command buffers above
    HOOK(c, "newIOCommandQueueWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (r) {
            id q = (__bridge id)r;
            BOOL serial = NO;
            @try { serial = ([(MTLIOCommandQueueDescriptor *)desc type] == MTLIOCommandQueueTypeSerial); }
            @catch (NSException *ex) {}
            objc_setAssociatedObject(q, kIOQueueSerial, @(serial), OBJC_ASSOCIATION_RETAIN);
            hook_ioqueue_class(object_getClass(q));
        }
        LEAVE; return r;
    });

    hook_device_mtl4(c);
}

// --------------------------------------------------------------------------- library hooks
MTLREC_INTERNAL NSDictionary *fcv_snapshot(id cv) {
    if (!cv) return nil;
    LOCK;
    NSDictionary *d = objc_getAssociatedObject(cv, kConst);
    NSDictionary *snap = d ? [d copy] : nil;
    UNLOCK;
    return snap;
}
MTLREC_INTERNAL void hook_library_class(Class c) {
    CLAIM_GUARD(@"library", c);
    HOOK(c, "newFunctionWithName:", ^void *(id self, NSString *name) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, name);
        if (outer) {
            if (r) fn_created((__bridge id)r, self, name, nil);
            else fn_failed(@"newFunctionWithName:", self, name, nil);
        }
        LEAVE; return r;
    });
    HOOK(c, "newFunctionWithName:constantValues:error:", ^void *(id self, NSString *name, id cv, void *err) {
        ENTER(_n);
        NSDictionary *consts = outer ? fcv_snapshot(cv) : nil;
        NSError * __autoreleasing local_err = nil;
        void *ep = (outer && !err) ? (void *)&local_err : err;
        void *r = ((IMP_ooe)_o)(self, _s, name, cv, ep);
        if (outer) {
            if (r) fn_created((__bridge id)r, self, name, consts);
            else fn_failed(@"newFunctionWithName:constantValues:error:", self, name,
                           err ? err_from_out(err) : local_err);
        }
        LEAVE; return r;
    });
    HOOK(c, "newFunctionWithName:constantValues:completionHandler:", ^void(id self, NSString *name, id cv, void (^h)(id<MTLFunction>, NSError *)) {
        ENTER(_n);
        NSDictionary *consts = outer ? fcv_snapshot(cv) : nil;
        id lib = self;
        void (^w)(id<MTLFunction>, NSError *) = ^(id<MTLFunction> f, NSError *e) {
            if (f) fn_created(f, lib, name, consts);
            else fn_failed(@"newFunctionWithName:constantValues:completionHandler:", lib, name, e);
            AS_PROGRAM(h(f, e));
        };
        ((void (*)(id, SEL, id, id, id))_o)(self, _s, name, cv, outer ? w : h);
        LEAVE;
    });
    static const char *const descErrSels[] = {"newFunctionWithDescriptor:error:", "newIntersectionFunctionWithDescriptor:error:"};
    for (size_t i = 0; i < 2; i++) {
        HOOK(c, descErrSels[i], ^void *(id self, MTLFunctionDescriptor *desc, void *err) {
            ENTER(_n);
            NSDictionary *consts = outer ? fcv_snapshot(desc.constantValues) : nil;
            NSError * __autoreleasing local_err = nil;
            void *ep = (outer && !err) ? (void *)&local_err : err;
            void *r = ((IMP_oe)_o)(self, _s, desc, ep);
            if (outer) {
                if (r) fn_created((__bridge id)r, self, desc.name, consts);
                else fn_failed(@(_n), self, desc.name, err ? err_from_out(err) : local_err);
            }
            LEAVE; return r;
        });
    }
    static const char *const descCompSels[] = {"newFunctionWithDescriptor:completionHandler:", "newIntersectionFunctionWithDescriptor:completionHandler:"};
    for (size_t i = 0; i < 2; i++) {
        HOOK(c, descCompSels[i], ^void(id self, MTLFunctionDescriptor *desc, void (^h)(id<MTLFunction>, NSError *)) {
            ENTER(_n);
            NSDictionary *consts = outer ? fcv_snapshot(desc.constantValues) : nil;
            NSString *name = desc.name, *api = @(_n);
            id lib = self;
            void (^w)(id<MTLFunction>, NSError *) = ^(id<MTLFunction> f, NSError *e) {
                t_depth++;
                if (f) fn_created(f, lib, name, consts); else fn_failed(api, lib, name, e);
                t_depth--;
                AS_PROGRAM(h(f, e));
            };
            ((void (*)(id, SEL, id, id))_o)(self, _s, desc, outer ? w : h);
            LEAVE;
        });
    }
}

// --------------------------------------------------------------------------- function constants
static void fcv_put(id cv, NSString *key, NSDictionary *entry) {
    LOCK;
    NSMutableDictionary *d = objc_getAssociatedObject(cv, kConst);
    if (!d) { d = [NSMutableDictionary dictionary]; objc_setAssociatedObject(cv, kConst, d, OBJC_ASSOCIATION_RETAIN); }
    d[key] = entry;
    UNLOCK;
}
MTLREC_INTERNAL void hook_fcv_class(Class c) {
    CLAIM_GUARD(@"fcv", c);
    // MTLFunctionDescriptor.constantValues is a copy property: carry the recorded values over.
    HOOK(c, "copyWithZone:", ^void *(id self, void *zone) {
        void *r = ((void *(*)(id, SEL, void *))_o)(self, _s, zone);
        LOCK;
        NSDictionary *d = objc_getAssociatedObject(self, kConst);
        if (r && d) objc_setAssociatedObject((__bridge id)r, kConst, [d mutableCopy], OBJC_ASSOCIATION_RETAIN);
        UNLOCK;
        return r;
    });
    HOOK(c, "reset", ^void(id self) {
        ENTER(_n);
        if (outer) {
            LOCK;
            NSMutableDictionary *d = objc_getAssociatedObject(self, kConst);
            [d removeAllObjects];
            UNLOCK;
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "setConstantValue:type:atIndex:", ^void(id self, const void *v, NSUInteger dt, NSUInteger idx) {
        ENTER(_n);
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, v, dt, idx);
        if (outer && v && idx < 65536) fcv_put(self, [NSString stringWithFormat:@"%lu", (unsigned long)idx], const_entry(v, dt, nil));
        LEAVE;
    });
    HOOK(c, "setConstantValue:type:withName:", ^void(id self, const void *v, NSUInteger dt, NSString *name) {
        ENTER(_n);
        ((void (*)(id, SEL, const void *, NSUInteger, id))_o)(self, _s, v, dt, name);
        if (outer && v && name) fcv_put(self, [@"name:" stringByAppendingString:name], const_entry(v, dt, name));
        LEAVE;
    });
    HOOK(c, "setConstantValues:type:withRange:", ^void(id self, const void *v, NSUInteger dt, NSRange rg) {
        ENTER(_n);
        ((void (*)(id, SEL, const void *, NSUInteger, NSRange))_o)(self, _s, v, dt, rg);
        if (outer && v && rg.location < 65536 && rg.length <= 65536 - rg.location) {
            size_t sz = dt_size(dtinfo(dt));
            for (NSUInteger i = 0; i < rg.length && sz; i++)
                fcv_put(self, [NSString stringWithFormat:@"%lu", (unsigned long)(rg.location + i)],
                        const_entry((const uint8_t *)v + i * sz, dt, nil));
        }
        LEAVE;
    });
}

// --------------------------------------------------------------------------- heaps
MTLREC_INTERNAL void hook_buffer_class(Class c) {
    CLAIM_GUARD(@"buffer", c);
    HOOK(c, "setPurgeableState:", ^NSUInteger(id self, NSUInteger st) {
        ENTER(_n);
        if (outer && (st == MTLPurgeableStateVolatile || st == MTLPurgeableStateEmpty)) {
            RecBufTag *t = objc_getAssociatedObject(self, kTag);
            if (t) buffer_released(t->uid, t->ptr, st == MTLPurgeableStateEmpty ? @"empty" : @"volatile");
        }
        NSUInteger r = ((NSUInteger (*)(id, SEL, NSUInteger))_o)(self, _s, st);
        if (outer && g_events_on) {
            RecBufTag *t = objc_getAssociatedObject(self, kTag);
            if (!t) {
                register_buffer(self);
                t = objc_getAssociatedObject(self, kTag);
            }
            if (t) emit(@{@"ev": @"purgeable", @"uid": @(t->uid), @"state": @(st), @"purgeable_prev": @(r)});
        }
        LEAVE;
        return r;
    });
    HOOK(c, "makeAliasable", ^void(id self) {
        ENTER(_n);
        if (outer && g_events_on) {
            register_buffer(self);
            RecBufTag *t = objc_getAssociatedObject(self, kTag);
            if (t) {
                id<MTLHeap> h = nil;
                @try { h = [(id<MTLBuffer>)self heap]; } @catch (NSException *ex) {}
                emit(@{@"ev": @"aliasable", @"uid": @(t->uid), @"heap_uid": @(h ? obj_uid(h) : 0)});
                buffer_released(t->uid, t->ptr, @"aliasable");
            }
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "newTextureWithDescriptor:offset:bytesPerRow:",
         ^void *(id self, id desc, NSUInteger off, NSUInteger bpr) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, desc, off, bpr);
        if (outer && r) {
            register_buffer(self);
            register_rid_kind((__bridge id)r, RID_TEX);
        }
        LEAVE; return r;
    });
    HOOK(c, "newTensorWithDescriptor:offset:error:", ^void *(id self, id desc, NSUInteger off, void *err) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger, void *))_o)(self, _s, desc, off, err);
        if (outer && r) {
            register_buffer(self);
            register_rid_kind((__bridge id)r, RID_OTHER);
        }
        LEAVE; return r;
    });
}

MTLREC_INTERNAL void hook_texture_class(Class c) {
    CLAIM_GUARD(@"texture", c);
    HOOK(c, "newTextureViewWithPixelFormat:", ^void *(id self, MTLPixelFormat pf) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, MTLPixelFormat))_o)(self, _s, pf);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newTextureViewWithPixelFormat:textureType:levels:slices:",
         ^void *(id self, MTLPixelFormat pf, MTLTextureType tt, NSRange lv, NSRange sl) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, MTLPixelFormat, MTLTextureType, NSRange, NSRange))_o)(
            self, _s, pf, tt, lv, sl);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newTextureViewWithPixelFormat:textureType:levels:slices:swizzle:",
         ^void *(id self, MTLPixelFormat pf, MTLTextureType tt, NSRange lv, NSRange sl, MTLTextureSwizzleChannels sw) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, MTLPixelFormat, MTLTextureType, NSRange, NSRange, MTLTextureSwizzleChannels))_o)(
            self, _s, pf, tt, lv, sl, sw);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newTextureViewWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
}

static void heap_track_buffer(id heap, id buf) {
    if (!heap || !buf) return;
    LOCK;
    NSHashTable *hb = objc_getAssociatedObject(heap, kHeapBufs);
    if (!hb) {
        hb = [NSHashTable weakObjectsHashTable];
        objc_setAssociatedObject(heap, kHeapBufs, hb, OBJC_ASSOCIATION_RETAIN);
    }
    [hb addObject:buf];
    UNLOCK;
}

MTLREC_INTERNAL void hook_heap_class(Class c) {
    CLAIM_GUARD(@"heap", c);
    HOOK(c, "newBufferWithLength:options:", ^void *(id self, NSUInteger len, NSUInteger opt) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, len, opt);
        if (outer && r) {
            id b = (__bridge id)r;
            heap_track_buffer(self, b);
            register_buffer(b);
        }
        LEAVE; return r;
    });
    HOOK(c, "newBufferWithLength:options:offset:", ^void *(id self, NSUInteger len, NSUInteger opt, NSUInteger off) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, len, opt, off);
        if (outer && r) {
            id b = (__bridge id)r;
            heap_track_buffer(self, b);
            register_buffer(b);
        }
        LEAVE; return r;
    });
    HOOK(c, "newTextureWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newTextureWithDescriptor:offset:", ^void *(id self, id desc, NSUInteger off) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger))_o)(self, _s, desc, off);
        if (outer && r) register_rid_kind((__bridge id)r, RID_TEX);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithSize:", ^void *(id self, NSUInteger sz) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, sz);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithSize:offset:", ^void *(id self, NSUInteger sz, NSUInteger off) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, sz, off);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "newAccelerationStructureWithDescriptor:offset:", ^void *(id self, id desc, NSUInteger off) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger))_o)(self, _s, desc, off);
        if (outer && r) register_rid_kind((__bridge id)r, RID_ACCEL);
        LEAVE; return r;
    });
    HOOK(c, "setPurgeableState:", ^NSUInteger(id self, NSUInteger st) {
        ENTER(_n);
        if (outer && (st == MTLPurgeableStateVolatile || st == MTLPurgeableStateEmpty)) {
            NSString *how = (st == MTLPurgeableStateEmpty) ? @"empty" : @"volatile";
            NSMutableArray *bufs = [NSMutableArray array];
            NSMutableArray *allBufs = [NSMutableArray array];
            LOCK;
            NSHashTable *hb = objc_getAssociatedObject(self, kHeapBufs);
            if (hb) [bufs addObjectsFromArray:hb.allObjects];
            for (size_t i = 0; i < g_bufreg_n; i++) {
                RecBufRef *ref = (__bridge RecBufRef *)g_bufreg[i].ref;
                if (!ref || ref->dead) continue;
                id<MTLBuffer> b = ref->buf;
                if (b) [allBufs addObject:b];
            }
            UNLOCK;
            for (id<MTLBuffer> b in allBufs) {
                id<MTLHeap> h = nil;
                @try { h = b.heap; } @catch (NSException *ex) {}
                if (h == self && [bufs indexOfObjectIdenticalTo:b] == NSNotFound)
                    [bufs addObject:b];
            }
            for (id<MTLBuffer> b in bufs) {
                RecBufTag *t = objc_getAssociatedObject(b, kTag);
                if (t) buffer_released(t->uid, t->ptr, how);
            }
        }
        NSUInteger r = ((NSUInteger (*)(id, SEL, NSUInteger))_o)(self, _s, st);
        if (outer && g_events_on) {
            emit(@{@"ev": @"purgeable", @"heap_uid": @(obj_uid(self)), @"state": @(st), @"purgeable_prev": @(r)});
        }
        LEAVE;
        return r;
    });
}

// MTLResidencySet: track exact add/remove/removeAll/commit and requestResidency/endResidency
MTLREC_INTERNAL void hook_residency_set_class(Class c) {
    CLAIM_GUARD(@"residency-set", c);
    HOOK(c, "addAllocation:", ^void(id self, id a) {
        ENTER(_n);
        if (outer && a) {
            if ([a conformsToProtocol:@protocol(MTLBuffer)]) register_buffer(a);
            else register_resource_obj(a);
            RecRSet *s = rset_state(self);
            LOCK;
            [s->pendingAdd addObject:a];
            [s->pendingRemove removeObject:a];
            UNLOCK;
        }
        ((void (*)(id, SEL, id))_o)(self, _s, a);
        LEAVE;
    });
    HOOK(c, "addAllocations:count:", ^void(id self, const __unsafe_unretained id *as, NSUInteger n) {
        ENTER(_n);
        if (outer && as && n) {
            for (NSUInteger i = 0; i < n; i++) {
                if (!as[i]) continue;
                if ([as[i] conformsToProtocol:@protocol(MTLBuffer)]) register_buffer(as[i]);
                else register_resource_obj(as[i]);
            }
            RecRSet *s = rset_state(self);
            LOCK;
            for (NSUInteger i = 0; i < n; i++)
                if (as[i]) { [s->pendingAdd addObject:as[i]]; [s->pendingRemove removeObject:as[i]]; }
            UNLOCK;
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, as, n);
        LEAVE;
    });
    HOOK(c, "removeAllocation:", ^void(id self, id a) {
        ENTER(_n);
        if (outer && a) {
            RecRSet *s = rset_state(self);
            LOCK;
            [s->pendingRemove addObject:a];
            [s->pendingAdd removeObject:a];
            UNLOCK;
        }
        ((void (*)(id, SEL, id))_o)(self, _s, a);
        LEAVE;
    });
    HOOK(c, "removeAllocations:count:", ^void(id self, const __unsafe_unretained id *as, NSUInteger n) {
        ENTER(_n);
        if (outer && as && n) {
            RecRSet *s = rset_state(self);
            LOCK;
            for (NSUInteger i = 0; i < n; i++)
                if (as[i]) { [s->pendingRemove addObject:as[i]]; [s->pendingAdd removeObject:as[i]]; }
            UNLOCK;
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, as, n);
        LEAVE;
    });
    HOOK(c, "removeAllAllocations", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecRSet *s = rset_state(self);
            LOCK;
            s->pendingRemoveAll = YES;
            [s->pendingAdd removeAllObjects];
            [s->pendingRemove removeAllObjects];
            UNLOCK;
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "commit", ^void(id self) {
        ENTER(_n);
        NSHashTable *toRemove = nil;
        uint64_t myGen = 0;
        if (outer) {
            RecRSet *s = rset_state(self);
            BOOL added = NO;
            LOCK;
            myGen = ++s->commitGen;
            BOOL doRemoveAll = s->pendingRemoveAll;
            s->pendingRemoveAll = NO;
            NSArray *removes = s->pendingRemove.allObjects;
            [s->pendingRemove removeAllObjects];
            NSArray *adds = s->pendingAdd.allObjects;
            [s->pendingAdd removeAllObjects];
            if (doRemoveAll || removes.count) {
                toRemove = [NSHashTable weakObjectsHashTable];
                if (doRemoveAll) {
                    for (id x in s->committed.allObjects) [toRemove addObject:x];
                }
                for (id x in removes) [toRemove addObject:x];
                for (id x in adds) [toRemove removeObject:x];
            }
            if (adds.count) {
                added = YES;
                g_rset_gen++;
                NSNumber *genNum = @(myGen);
                for (id x in adds) {
                    [s->committed addObject:x];
                    [s->lastAddGen setObject:genNum forKey:x];
                }
            }
            UNLOCK;
            if (added) global_residency_late();
        }
        ((void (*)(id, SEL))_o)(self, _s);
        if (outer && toRemove.count) {
            RecRSet *s = rset_state(self);
            LOCK;
            for (id x in toRemove.allObjects) {
                NSNumber *ag = [s->lastAddGen objectForKey:x];
                if (![s->pendingAdd containsObject:x] && (!ag || ag.unsignedLongLongValue < myGen))
                    [s->committed removeObject:x];
            }
            UNLOCK;
        }
        LEAVE;
    });
    HOOK(c, "requestResidency", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecRSet *s = rset_state(self);
            LOCK; s->requested = YES; g_rset_gen++; UNLOCK;
            global_residency_late();
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "endResidency", ^void(id self) {
        ENTER(_n);
        ((void (*)(id, SEL))_o)(self, _s);
        if (outer) {
            RecRSet *s = rset_state(self);
            LOCK; s->requested = NO; UNLOCK;
        }
        LEAVE;
    });
}

// --------------------------------------------------------------------------- queue / command buffer
MTLREC_INTERNAL void hook_queue_class(Class c) {
    CLAIM_GUARD(@"queue", c);
    HOOK(c, "commandBuffer", ^void *(id self) {
        ENTER(_n);
        void *r = NULL;
        if (outer && g_encoder_status && [self respondsToSelector:@selector(commandBufferWithDescriptor:)]) {
            MTLCommandBufferDescriptor *desc = [MTLCommandBufferDescriptor new];
            desc.retainedReferences = YES;
            desc.errorOptions = MTLCommandBufferErrorOptionEncoderExecutionStatus;
            t_depth++;
            __autoreleasing id cb = [(id<MTLCommandQueue>)self commandBufferWithDescriptor:desc];
            t_depth--;
            if (cb) r = (__bridge void *)cb;
        }
        if (!r) r = ((IMP_o)_o)(self, _s);
        if (r) hook_cb_class(object_getClass((__bridge id)r));
        if (r && outer) cb_state_q((__bridge id)r, self, obj_uid(self), 0);
        LEAVE; return r;
    });
    HOOK(c, "commandBufferWithUnretainedReferences", ^void *(id self) {
        ENTER(_n);
        void *r = NULL;
        if (outer && g_encoder_status && [self respondsToSelector:@selector(commandBufferWithDescriptor:)]) {
            MTLCommandBufferDescriptor *desc = [MTLCommandBufferDescriptor new];
            desc.retainedReferences = NO;
            desc.errorOptions = MTLCommandBufferErrorOptionEncoderExecutionStatus;
            t_depth++;
            __autoreleasing id cb = [(id<MTLCommandQueue>)self commandBufferWithDescriptor:desc];
            t_depth--;
            if (cb) r = (__bridge void *)cb;
        }
        if (!r) r = ((IMP_o)_o)(self, _s);
        if (r) hook_cb_class(object_getClass((__bridge id)r));
        if (r && outer) cb_state_q((__bridge id)r, self, obj_uid(self), 1);
        LEAVE; return r;
    });
    HOOK(c, "commandBufferWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        id use_desc = desc;
        if (outer && g_encoder_status && [desc isKindOfClass:[MTLCommandBufferDescriptor class]]) {
            MTLCommandBufferDescriptor *cp = [(MTLCommandBufferDescriptor *)desc copy];
            cp.errorOptions |= MTLCommandBufferErrorOptionEncoderExecutionStatus;
            use_desc = cp;
        }
        void *r = ((IMP_oo)_o)(self, _s, use_desc);
        if (r) hook_cb_class(object_getClass((__bridge id)r));
        if (r && outer) {
            int unret = 0;
            @try { unret = ![(MTLCommandBufferDescriptor *)use_desc retainedReferences]; } @catch (NSException *e) {}
            cb_state_q((__bridge id)r, self, obj_uid(self), unret);
        }
        LEAVE; return r;
    });
    HOOK(c, "addResidencySet:", ^void(id self, id rs) {
        ENTER(_n);
        if (outer && rs) queue_add_rset(self, rs);
        ((void (*)(id, SEL, id))_o)(self, _s, rs);
        LEAVE;
    });
    HOOK(c, "addResidencySets:count:", ^void(id self, const __unsafe_unretained id *rss, NSUInteger n) {
        ENTER(_n);
        if (outer && rss) for (NSUInteger i = 0; i < n; i++) if (rss[i]) queue_add_rset(self, rss[i]);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rss, n);
        LEAVE;
    });
    HOOK(c, "removeResidencySet:", ^void(id self, id rs) {
        ENTER(_n);
        ((void (*)(id, SEL, id))_o)(self, _s, rs);
        if (outer && rs) queue_remove_rset(self, rs);
        LEAVE;
    });
    HOOK(c, "removeResidencySets:count:", ^void(id self, const __unsafe_unretained id *rss, NSUInteger n) {
        ENTER(_n);
        NSMutableArray *rsets = nil;
        if (outer && rss && n) {
            rsets = [NSMutableArray arrayWithCapacity:n];
            for (NSUInteger i = 0; i < n; i++) if (rss[i]) [rsets addObject:rss[i]];
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rss, n);
        for (id rs in rsets) queue_remove_rset(self, rs);
        LEAVE;
    });
    HOOK(c, "updateBufferMappings:heap:operations:count:", ^void(id self, id buf, id heap, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && buf) {
            register_buffer(buf);
            if (g_events_on)
                emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"buffer",
                       @"buf": bref(buf), @"heap_uid": @(heap ? obj_uid(heap) : 0), @"count": @(n)});
        }
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, buf, heap, ops, n);
        LEAVE;
    });
    HOOK(c, "copyBufferMappingsFromBuffer:toBuffer:operations:count:", ^void(id self, id src, id dst, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && (src || dst)) {
            if (src) register_buffer(src);
            if (dst) register_buffer(dst);
            if (g_events_on)
                emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"buffer_copy",
                       @"src": bref(src), @"dst": bref(dst), @"count": @(n)});
        }
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, src, dst, ops, n);
        LEAVE;
    });
    HOOK(c, "updateTextureMappings:heap:operations:count:", ^void(id self, id tex, id heap, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && tex && g_events_on)
            emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"texture",
                   @"tex": tex_ref(tex), @"heap_uid": @(heap ? obj_uid(heap) : 0), @"count": @(n)});
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, tex, heap, ops, n);
        LEAVE;
    });
    HOOK(c, "copyTextureMappingsFromTexture:toTexture:operations:count:", ^void(id self, id src, id dst, const void *ops, NSUInteger n) {
        ENTER(_n);
        if (outer && (src || dst) && g_events_on)
            emit(@{@"ev": @"sparse_map", @"q": @(obj_uid(self)), @"kind": @"texture_copy",
                   @"src": tex_ref(src), @"dst": tex_ref(dst), @"count": @(n)});
        ((void (*)(id, SEL, id, id, const void *, NSUInteger))_o)(self, _s, src, dst, ops, n);
        LEAVE;
    });
}

// The program may still write a shared buffer after encoding a dispatch and before committing
// its command buffer; the GPU reads the bytes of commit time. And a command buffer encoded after
// the dispatch may be committed (or enqueued) before it, or run on another queue: GPU work that
// runs first and writes the buffer. A valid CPU snapshot whose bytes changed by commit, or whose
// memory such a command buffer touched (pending, or any with an opaque_encoder), gets a meta line
// {"phase": "invalid", "seq", "buffer", "why"} (the dispatch line is already written;
// lean/AIRLean/Rec/Recording.lean applies it).
static BOOL pending_in(NSData *ps, id<MTLBuffer> b) {
    uint64_t r[4];
    mem_ranges(b, r);
    uint64_t key = buf_pend_key_existing(b);
    const Pending *e = ps.bytes;
    for (size_t i = 0; i < ps.length / sizeof *e; i++)
        if ((key != 0 && e[i].key == key) || overlaps(e[i].r, r) || overlaps(e[i].r + 2, r + 2)) return YES;
    return NO;
}
MTLREC_INTERNAL void recheck_snapshots(RecCB *s) {
    NSMutableArray *first = [NSMutableArray array];   // command buffers that may run before s
    NSMutableData *ahead = [NSMutableData data];      // the Pending entries they touched
    LOCK;
    if (!s->pos) s->pos = ++g_enqn;
    NSArray *cs = [s->checks copy];
    [s->checks removeAllObjects];
    NSArray *ics = [s->icbChecks copy];
    [s->icbChecks removeAllObjects];
    BOOL all = g_pend_lost;
    BOOL uncomm = NO;
    for (RecCB *o in (cs.count || ics.count) ? g_live_cbs.allObjects : @[])
        if (o != s && !o->released && o->pos && (o->qid != s->qid || !o->qid || o->pos < s->pos)) {
            [first addObject:o];
            if (!atomic_load(&o->committed)) uncomm = YES;
            all |= o->opaque || uncomm;
        }
    for (size_t i = 0; i < g_npend && first.count && !all; i++) {
        PendingKey pk = {g_pend[i].key, {g_pend[i].r[0], g_pend[i].r[1], g_pend[i].r[2], g_pend[i].r[3]}};
        NSData *dk = [NSData dataWithBytes:&pk length:sizeof pk];
        for (RecCB *o in first)
            if ([o->touched containsObject:dk]) {
                [ahead appendBytes:&g_pend[i] length:sizeof g_pend[i]];
                break;
            }
    }
    UNLOCK;
    BOOL waitPend = (cs.count || ics.count) ? waits_pending() : NO;
    for (NSArray *c in cs) @autoreleasepool {
        id<MTLBuffer> b = ((RecWeakBox *)c[1])->obj;
        NSUInteger start = [c[2] unsignedLongValue], len = [c[3] unsignedLongValue];
        NSString *why = nil;
        NSString *bname = c.count >= 6 ? c[5] : (b ? buf_id(b) : @"");
        if (all) {
            why = @"GPU work committed before";
        } else if (waitPend) {
            why = @"unsatisfied event wait before commit";
        } else if (!b) {
            why = @"freed before commit";
        } else if (pending_in(ahead, b)) {
            why = @"GPU work committed before";
        } else if (c[4] != (id)[NSNull null]) {
            uint64_t want = [c[4] unsignedLongLongValue];
            if (cpu_visible(b)) {
                int gsup = guard_suppress_push();
                const uint8_t *p = b.contents;
                NSUInteger blen = b.length;
                BOOL mismatch = (!p || start > blen || len > blen - start || snap_hash(p + start, len) != want);
                guard_suppress_pop(gsup);
                if (mismatch) why = @"changed before commit";
            } else if (b.storageMode == MTLStorageModePrivate && g_snap_private) {
                NSUInteger blen = b.length;
                NSData *now = (start <= blen && len <= blen - start) ? private_snapshot(b, start, len) : nil;
                if (!now || now.length != len || snap_hash(now.bytes, len) != want)
                    why = @"changed before commit";
            }
        }
        if (why) write_line(&g_meta, @{@"phase": @"invalid", @"seq": c[0], @"buffer": bname, @"why": why});
    }
    for (NSArray *ic in ics) @autoreleasepool {
        id icb = ic[0];
        uint64_t wantGen = [ic[1] unsignedLongLongValue];
        NSArray *seqs = ic[2];
        if (uncomm || waitPend || icb_current_gen(icb) != wantGen) {
            for (NSNumber *sq in seqs)
                write_line(&g_meta, @{@"phase": @"invalid", @"seq": sq, @"buffer": @"*icb*",
                                      @"why": @"ICB mutated before commit"});
        }
    }
    write_line(&g_meta, @{@"phase": @"cb-checked", @"cb": @(s->cbid)});
}

