// render_io.m — Render command encoder and IO command queue hooks
#import "internal.h"

// --------------------------------------------------------------------------- render command encoder

@implementation RecRenderEnc
@end

static const void *kRenderEnc = &kRenderEnc;

static RecRenderEnc *render_enc_state(id enc) {
    return enc ? objc_getAssociatedObject(enc, kRenderEnc) : nil;
}

static NSDictionary *render_pass_info(MTLRenderPassDescriptor *desc) {
    NSMutableDictionary *info = [NSMutableDictionary dictionary];
    NSMutableArray *colors = [NSMutableArray array];
    NSUInteger w = 0, h = 0;
    @try {
        if ([desc respondsToSelector:@selector(renderTargetWidth)]) w = desc.renderTargetWidth;
        if ([desc respondsToSelector:@selector(renderTargetHeight)]) h = desc.renderTargetHeight;
        for (NSUInteger i = 0; i < 8; i++) {
            MTLRenderPassColorAttachmentDescriptor *ca = desc.colorAttachments[i];
            id<MTLTexture> tex = ca ? ca.texture : nil;
            if (!tex) continue;
            if (!w) w = tex.width;
            if (!h) h = tex.height;
            [colors addObject:@{
                @"index": @(i),
                @"pixel_format": @((NSUInteger)tex.pixelFormat),
                @"width": @(tex.width),
                @"height": @(tex.height),
                @"sample_count": @(tex.sampleCount ?: 1),
            }];
        }
        id<MTLTexture> dtex = desc.depthAttachment ? desc.depthAttachment.texture : nil;
        if (dtex) {
            if (!w) w = dtex.width;
            if (!h) h = dtex.height;
            info[@"depth_attachment"] = @{
                @"pixel_format": @((NSUInteger)dtex.pixelFormat),
                @"width": @(dtex.width),
                @"height": @(dtex.height),
                @"sample_count": @(dtex.sampleCount ?: 1),
            };
        }
        id<MTLTexture> stex = desc.stencilAttachment ? desc.stencilAttachment.texture : nil;
        if (stex) {
            if (!w) w = stex.width;
            if (!h) h = stex.height;
            info[@"stencil_attachment"] = @{
                @"pixel_format": @((NSUInteger)stex.pixelFormat),
                @"width": @(stex.width),
                @"height": @(stex.height),
                @"sample_count": @(stex.sampleCount ?: 1),
            };
        }
    } @catch (NSException *ex) {}
    info[@"color_attachments"] = colors;
    info[@"width"] = @(w ?: 64);
    info[@"height"] = @(h ?: 64);
    return info;
}

static NSDictionary *render_fn_for_json(NSDictionary *fn) {
    if (!fn) return nil;
    NSMutableDictionary *out = [NSMutableDictionary dictionary];
    for (NSString *k in @[@"kernel", @"library_kind", @"library_path", @"compile_options",
                          @"function_constants", @"caller_image", @"loader_image"])
        if (fn[k]) out[k] = fn[k];
    if ([fn[@"source"] isKindOfClass:[NSString class]]) put_source(out, fn[@"source"]);
    return out;
}

static void render_snapshot_stage(id __strong *bufs, const NSUInteger *offs, const NSUInteger *strides,
                                  NSData *__strong *bytes, const BOOL *nils,
                                  RecCB *cb, long seq,
                                  NSMutableArray *outBufs, NSMutableArray *outBytes,
                                  NSMutableArray *outNils, NSMutableArray *touchedBufs) {
    for (int i = 0; i < MAXB; i++) {
        if (bytes[i]) {
            NSMutableDictionary *bd = [@{
                @"index": @(i),
                @"data": [bytes[i] base64EncodedStringWithOptions:0],
            } mutableCopy];
            if (strides && strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(strides[i]);
            [outBytes addObject:bd];
            continue;
        }
        if (nils[i]) {
            if (outNils) [outNils addObject:@(i)];
            continue;
        }
        id<MTLBuffer> b = bufs[i];
        if (!b) continue;
        NSMutableDictionary *bd = binding_dict(b, i, offs[i], NULL, cb, seq);
        if (strides && strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(strides[i]);
        [outBufs addObject:bd];
        [touchedBufs addObject:b];
    }
}

static void record_render_draw(id enc, NSString *drawKind, NSUInteger primType,
                               NSUInteger vStart, NSUInteger vCount, NSUInteger instCount,
                               NSInteger baseVertex, NSUInteger baseInstance,
                               NSUInteger indexCount, NSUInteger indexType,
                               id<MTLBuffer> indexBuffer, NSUInteger indexOffset,
                               MTLSize meshGrid, MTLSize objectTpt, MTLSize meshTpt) {
    RecRenderEnc *e = render_enc_state(enc);
    if (!e) return;
    @autoreleasepool {
        id pso = nil;
        RecCB *cb = nil;
        NSDictionary *passInfo = nil;
        BOOL hasViewport = NO, hasCullMode = NO, hasWinding = NO, hasTextures = NO, firstDraw = NO;
        MTLViewport viewport = {0};
        NSUInteger cullMode = 0, frontFacingWinding = 0;
        id vbufs[MAXB] = {0}, fbufs[MAXB] = {0}, obufs[MAXB] = {0}, mbufs[MAXB] = {0};
        NSUInteger voffs[MAXB] = {0}, vstrides[MAXB], foffs[MAXB] = {0}, ooffs[MAXB] = {0}, moffs[MAXB] = {0};
        NSData *vbytes[MAXB] = {0}, *fbytes[MAXB] = {0}, *obytes[MAXB] = {0}, *mbytes[MAXB] = {0};
        BOOL vnil[MAXB] = {0}, fnil[MAXB] = {0}, onil[MAXB] = {0}, mnil[MAXB] = {0};

        os_unfair_lock_lock(&e->lock);
        pso = e->pso;
        NSDictionary *prov = get_prov(pso);
        if (!prov) {
            e->drawCount++;
            os_unfair_lock_unlock(&e->lock);
            return;
        }
        cb = e->cb;
        firstDraw = (e->drawCount == 0 && e->firstDrawClean);
        e->drawCount++;
        passInfo = e->passInfo;
        hasViewport = e->hasViewport;
        viewport = e->viewport;
        hasCullMode = e->hasCullMode;
        cullMode = e->cullMode;
        hasWinding = e->hasWinding;
        frontFacingWinding = e->frontFacingWinding;
        hasTextures = e->hasTextures;
        for (int i = 0; i < MAXB; i++) {
            vbufs[i] = e->vbufs[i]; voffs[i] = e->voffs[i]; vstrides[i] = e->vstrides[i];
            vbytes[i] = e->vbytes[i]; vnil[i] = e->vnil[i];
            fbufs[i] = e->fbufs[i]; foffs[i] = e->foffs[i]; fbytes[i] = e->fbytes[i]; fnil[i] = e->fnil[i];
            obufs[i] = e->obufs[i]; ooffs[i] = e->ooffs[i]; obytes[i] = e->obytes[i]; onil[i] = e->onil[i];
            mbufs[i] = e->mbufs[i]; moffs[i] = e->moffs[i]; mbytes[i] = e->mbytes[i]; mnil[i] = e->mnil[i];
        }
        os_unfair_lock_unlock(&e->lock);

        cb_active(cb);
        long seq = atomic_fetch_add_explicit(&g_seq, 1, memory_order_acq_rel);

        t_nosnap = NO;
        t_waitpend = g_snapshot && (waits_pending() || enqueued_ahead(cb));
        t_enc = nil;
        t_copies = nil;
        BOOL prev_ignore_opaque = t_ignore_self_opaque;
        if (firstDraw && cb && cb->opaque) t_ignore_self_opaque = YES;

        NSMutableArray *vBufs = [NSMutableArray array], *vByts = [NSMutableArray array], *vNils = [NSMutableArray array];
        NSMutableArray *fBufs = [NSMutableArray array], *fByts = [NSMutableArray array];
        NSMutableArray *oBufs = [NSMutableArray array], *oByts = [NSMutableArray array];
        NSMutableArray *mBufs = [NSMutableArray array], *mByts = [NSMutableArray array], *mNils = [NSMutableArray array];
        NSMutableArray *touched = [NSMutableArray array];

        render_snapshot_stage(vbufs, voffs, vstrides, vbytes, vnil, cb, seq, vBufs, vByts, vNils, touched);
        render_snapshot_stage(fbufs, foffs, NULL, fbytes, fnil, cb, seq, fBufs, fByts, nil, touched);
        render_snapshot_stage(obufs, ooffs, NULL, obytes, onil, cb, seq, oBufs, oByts, nil, touched);
        render_snapshot_stage(mbufs, moffs, NULL, mbytes, mnil, cb, seq, mBufs, mByts, mNils, touched);

        NSMutableDictionary *idxBufDict = nil;
        if (indexBuffer) {
            idxBufDict = binding_dict(indexBuffer, -1, indexOffset, NULL, cb, seq);
            [touched addObject:indexBuffer];
        }
        t_ignore_self_opaque = prev_ignore_opaque;

        BOOL isMesh = [drawKind isEqualToString:@"mesh_threadgroups"] || [drawKind isEqualToString:@"mesh_threads"];
        NSMutableDictionary *render = [NSMutableDictionary dictionary];
        render[@"draw_kind"] = drawKind;
        render[@"primitive_type"] = @(primType);
        render[@"vertex_start"] = @(vStart);
        render[@"vertex_count"] = @(vCount);
        render[@"instance_count"] = @(instCount);
        render[@"base_vertex"] = @(baseVertex);
        render[@"base_instance"] = @(baseInstance);
        if ([drawKind isEqualToString:@"indexed"]) {
            render[@"index_count"] = @(indexCount);
            render[@"index_type"] = @(indexType);
            if (idxBufDict) render[@"index_buffer"] = idxBufDict;
        }
        if (isMesh) {
            render[@"mesh_grid"] = size3(meshGrid);
            render[@"object_tpt"] = size3(objectTpt);
            render[@"mesh_tpt"] = size3(meshTpt);
        }
        NSDictionary *vf = render_fn_for_json(prov[@"vertex_function"]);
        NSDictionary *ff = render_fn_for_json(prov[@"fragment_function"]);
        NSDictionary *of = render_fn_for_json(prov[@"object_function"]);
        NSDictionary *mf = render_fn_for_json(prov[@"mesh_function"]);
        if (vf) render[@"vertex_function"] = vf;
        if (ff) render[@"fragment_function"] = ff;
        if (of) render[@"object_function"] = of;
        if (mf) render[@"mesh_function"] = mf;
        if (prov[@"vertex_descriptor"]) render[@"vertex_descriptor"] = prov[@"vertex_descriptor"];
        if (prov[@"pipeline"]) render[@"pipeline"] = prov[@"pipeline"];
        if (passInfo) render[@"pass"] = passInfo;
        if (hasViewport &&
            isfinite(viewport.originX) && isfinite(viewport.originY) &&
            isfinite(viewport.width) && isfinite(viewport.height) &&
            isfinite(viewport.znear) && isfinite(viewport.zfar)) {
            render[@"viewport"] = @{
                @"originX": @(viewport.originX), @"originY": @(viewport.originY),
                @"width": @(viewport.width), @"height": @(viewport.height),
                @"znear": @(viewport.znear), @"zfar": @(viewport.zfar),
            };
        }
        if (hasCullMode) render[@"cull_mode"] = @(cullMode);
        if (hasWinding) render[@"front_facing_winding"] = @(frontFacingWinding);
        if (hasTextures) render[@"has_textures"] = @YES;
        render[@"vertex_buffers"] = vBufs;
        render[@"vertex_bytes"] = vByts;
        render[@"fragment_buffers"] = fBufs;
        render[@"fragment_bytes"] = fByts;
        render[@"object_buffers"] = oBufs;
        render[@"object_bytes"] = oByts;
        render[@"mesh_buffers"] = mBufs;
        render[@"mesh_bytes"] = mByts;

        NSMutableDictionary *d = [NSMutableDictionary dictionary];
        d[@"stage"] = @"render";
        d[@"kernel"] = prov[@"kernel"] ?: @"<unknown>";
        d[@"library_kind"] = prov[@"library_kind"] ?: @"unknown";
        d[@"library_path"] = prov[@"library_path"] ?: [NSNull null];
        put_source(d, prov[@"source"]);
        d[@"compile_options"] = prov[@"compile_options"] ?: @{};
        d[@"function_constants"] = prov[@"function_constants"] ?: @{};
        if (prov[@"caller_image"]) d[@"caller_image"] = prov[@"caller_image"];
        if (prov[@"loader_image"]) d[@"loader_image"] = prov[@"loader_image"];
        d[@"dispatch_kind"] = @"render";
        if (isMesh) {
            d[@"grid"] = size3(meshGrid);
            d[@"threads_per_threadgroup"] = size3(meshTpt);
        } else {
            d[@"grid"] = @[@([drawKind isEqualToString:@"indexed"] ? indexCount : vCount), @(instCount), @1];
            d[@"threads_per_threadgroup"] = @[@1, @1, @1];
        }
        d[@"threadgroup_memory"] = @{};
        d[@"buffers"] = isMesh ? mBufs : vBufs;
        d[@"bytes_args"] = isMesh ? mByts : vByts;
        NSMutableArray *primNils = isMesh ? mNils : vNils;
        if (primNils.count) d[@"nil_buffers"] = primNils;
        d[@"resources"] = @[];
        d[@"pointer_fixups"] = @[];
        d[@"origin"] = [NSString stringWithFormat:@"rec:pid=%d render",
                        atomic_load_explicit(&g_pid, memory_order_relaxed)];
        d[@"render"] = render;
        d[@"seq"] = @(seq);
        d[@"command_buffer"] = @(cb ? cb->cbid : 0);
        d[@"fmt"] = @(atoi(MTLREC_FORMAT_VERSION));

        write_line(&g_out, d);
        if (cb) {
            for (id<MTLBuffer> b in touched) touch(cb, b);
        }
    }
}

static void render_bump_draw(id self) {
    RecRenderEnc *e = render_enc_state(self);
    if (e) { os_unfair_lock_lock(&e->lock); e->drawCount++; os_unfair_lock_unlock(&e->lock); }
}
static void hook_render_encoder_class(Class c) {
    CLAIM_GUARD(@"renderencoder", c);
    HOOK(c, "setRenderPipelineState:", ^void(id self, id pso) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) { os_unfair_lock_lock(&e->lock); e->pso = pso; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        LEAVE;
    });
    // ---- vertex buffers / bytes
    HOOK(c, "setVertexBuffer:offset:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->vbufs[idx] = buf; e->voffs[idx] = off; e->vstrides[idx] = NOSTRIDE;
                e->vbytes[idx] = nil; e->vnil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        LEAVE;
    });
    HOOK(c, "setVertexBuffer:offset:attributeStride:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger st, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->vbufs[idx] = buf; e->voffs[idx] = off; e->vstrides[idx] = st;
                e->vbytes[idx] = nil; e->vnil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, buf, off, st, idx);
        LEAVE;
    });
    HOOK(c, "setVertexBufferOffset:atIndex:", ^void(id self, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) { os_unfair_lock_lock(&e->lock); e->voffs[idx] = off; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, off, idx);
        LEAVE;
    });
    HOOK(c, "setVertexBufferOffset:attributeStride:atIndex:", ^void(id self, NSUInteger off, NSUInteger st, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->voffs[idx] = off; e->vstrides[idx] = st;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, off, st, idx);
        LEAVE;
    });
    HOOK(c, "setVertexBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *os, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && rg.location < MAXB) {
                NSUInteger lim = MIN(rg.length, MAXB - rg.location);
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    e->vbufs[idx] = b; e->voffs[idx] = os ? os[i] : 0; e->vstrides[idx] = NOSTRIDE;
                    e->vbytes[idx] = nil; e->vnil[idx] = (b == nil);
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, os, rg);
        LEAVE;
    });
    HOOK(c, "setVertexBuffers:offsets:attributeStrides:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *os, const NSUInteger *ss, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && rg.location < MAXB) {
                NSUInteger lim = MIN(rg.length, MAXB - rg.location);
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    e->vbufs[idx] = b; e->voffs[idx] = os ? os[i] : 0; e->vstrides[idx] = ss ? ss[i] : NOSTRIDE;
                    e->vbytes[idx] = nil; e->vnil[idx] = (b == nil);
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, const NSUInteger *, NSRange))_o)(self, _s, bs, os, ss, rg);
        LEAVE;
    });
    HOOK(c, "setVertexBytes:length:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                NSData *data = (p && len) ? [NSData dataWithBytes:p length:len] : [NSData data];
                os_unfair_lock_lock(&e->lock);
                e->vbufs[idx] = nil; e->voffs[idx] = 0; e->vstrides[idx] = NOSTRIDE;
                e->vbytes[idx] = data; e->vnil[idx] = NO;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
        LEAVE;
    });
    HOOK(c, "setVertexBytes:length:attributeStride:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger st, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                NSData *data = (p && len) ? [NSData dataWithBytes:p length:len] : [NSData data];
                os_unfair_lock_lock(&e->lock);
                e->vbufs[idx] = nil; e->voffs[idx] = 0; e->vstrides[idx] = st;
                e->vbytes[idx] = data; e->vnil[idx] = NO;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, p, len, st, idx);
        LEAVE;
    });
    // ---- fragment buffers / bytes
    HOOK(c, "setFragmentBuffer:offset:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->fbufs[idx] = buf; e->foffs[idx] = off;
                e->fbytes[idx] = nil; e->fnil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        LEAVE;
    });
    HOOK(c, "setFragmentBufferOffset:atIndex:", ^void(id self, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) { os_unfair_lock_lock(&e->lock); e->foffs[idx] = off; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, off, idx);
        LEAVE;
    });
    HOOK(c, "setFragmentBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *os, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && rg.location < MAXB) {
                NSUInteger lim = MIN(rg.length, MAXB - rg.location);
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    e->fbufs[idx] = b; e->foffs[idx] = os ? os[i] : 0;
                    e->fbytes[idx] = nil; e->fnil[idx] = (b == nil);
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, os, rg);
        LEAVE;
    });
    HOOK(c, "setFragmentBytes:length:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                NSData *data = (p && len) ? [NSData dataWithBytes:p length:len] : [NSData data];
                os_unfair_lock_lock(&e->lock);
                e->fbufs[idx] = nil; e->foffs[idx] = 0;
                e->fbytes[idx] = data; e->fnil[idx] = NO;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
        LEAVE;
    });
    // ---- object buffers / bytes
    HOOK(c, "setObjectBuffer:offset:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->obufs[idx] = buf; e->ooffs[idx] = off;
                e->obytes[idx] = nil; e->onil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        LEAVE;
    });
    HOOK(c, "setObjectBufferOffset:atIndex:", ^void(id self, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) { os_unfair_lock_lock(&e->lock); e->ooffs[idx] = off; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, off, idx);
        LEAVE;
    });
    HOOK(c, "setObjectBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *os, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && rg.location < MAXB) {
                NSUInteger lim = MIN(rg.length, MAXB - rg.location);
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    e->obufs[idx] = b; e->ooffs[idx] = os ? os[i] : 0;
                    e->obytes[idx] = nil; e->onil[idx] = (b == nil);
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, os, rg);
        LEAVE;
    });
    HOOK(c, "setObjectBytes:length:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                NSData *data = (p && len) ? [NSData dataWithBytes:p length:len] : [NSData data];
                os_unfair_lock_lock(&e->lock);
                e->obufs[idx] = nil; e->ooffs[idx] = 0;
                e->obytes[idx] = data; e->onil[idx] = NO;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
        LEAVE;
    });
    // ---- mesh buffers / bytes
    HOOK(c, "setMeshBuffer:offset:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->mbufs[idx] = buf; e->moffs[idx] = off;
                e->mbytes[idx] = nil; e->mnil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        LEAVE;
    });
    HOOK(c, "setMeshBufferOffset:atIndex:", ^void(id self, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) { os_unfair_lock_lock(&e->lock); e->moffs[idx] = off; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, off, idx);
        LEAVE;
    });
    HOOK(c, "setMeshBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *os, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && rg.location < MAXB) {
                NSUInteger lim = MIN(rg.length, MAXB - rg.location);
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    e->mbufs[idx] = b; e->moffs[idx] = os ? os[i] : 0;
                    e->mbytes[idx] = nil; e->mnil[idx] = (b == nil);
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, os, rg);
        LEAVE;
    });
    HOOK(c, "setMeshBytes:length:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                NSData *data = (p && len) ? [NSData dataWithBytes:p length:len] : [NSData data];
                os_unfair_lock_lock(&e->lock);
                e->mbufs[idx] = nil; e->moffs[idx] = 0;
                e->mbytes[idx] = data; e->mnil[idx] = NO;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
        LEAVE;
    });
    // ---- textures (marks render draw inexact if unrecorded textures are bound)
    static const char *const texSels[] = {
        "setVertexTexture:atIndex:", "setFragmentTexture:atIndex:",
        "setObjectTexture:atIndex:", "setMeshTexture:atIndex:",
    };
    for (size_t i = 0; i < 4; i++) {
        HOOK(c, texSels[i], ^void(id self, id tex, NSUInteger idx) {
            ENTER(_n);
            if (outer && tex) {
                RecRenderEnc *e = render_enc_state(self);
                if (e) { os_unfair_lock_lock(&e->lock); e->hasTextures = YES; os_unfair_lock_unlock(&e->lock); }
            }
            ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, tex, idx);
            LEAVE;
        });
    }
    static const char *const texRangeSels[] = {
        "setVertexTextures:withRange:", "setFragmentTextures:withRange:",
        "setObjectTextures:withRange:", "setMeshTextures:withRange:",
    };
    for (size_t i = 0; i < 4; i++) {
        HOOK(c, texRangeSels[i], ^void(id self, const __unsafe_unretained id *ts, NSRange rg) {
            ENTER(_n);
            if (outer && ts && rg.length > 0) {
                NSUInteger lim = MIN(rg.length, (NSUInteger)256);
                for (NSUInteger k = 0; k < lim; k++)
                    if (ts[k]) { RecRenderEnc *e = render_enc_state(self); if (e) { os_unfair_lock_lock(&e->lock); e->hasTextures = YES; os_unfair_lock_unlock(&e->lock); } break; }
            }
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, ts, rg);
            LEAVE;
        });
    }
    // ---- viewport & raster state
    HOOK(c, "setViewport:", ^void(id self, MTLViewport vp) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                os_unfair_lock_lock(&e->lock);
                e->viewport = vp; e->hasViewport = YES;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, MTLViewport))_o)(self, _s, vp);
        LEAVE;
    });
    HOOK(c, "setViewports:count:", ^void(id self, const MTLViewport *vps, NSUInteger n) {
        ENTER(_n);
        if (outer && vps && n > 0) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) { os_unfair_lock_lock(&e->lock); e->viewport = vps[0]; e->hasViewport = YES; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, const MTLViewport *, NSUInteger))_o)(self, _s, vps, n);
        LEAVE;
    });
    HOOK(c, "setCullMode:", ^void(id self, NSUInteger mode) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                os_unfair_lock_lock(&e->lock);
                e->cullMode = mode; e->hasCullMode = YES;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, NSUInteger))_o)(self, _s, mode);
        LEAVE;
    });
    HOOK(c, "setFrontFacingWinding:", ^void(id self, NSUInteger winding) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                os_unfair_lock_lock(&e->lock);
                e->frontFacingWinding = winding; e->hasWinding = YES;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, NSUInteger))_o)(self, _s, winding);
        LEAVE;
    });
    // ---- draw calls
    HOOK(c, "drawPrimitives:vertexStart:vertexCount:", ^void(id self, NSUInteger ptype, NSUInteger vstart, NSUInteger vcount) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"primitives", ptype, vstart, vcount, 1, 0, 0, 0, 0, nil, 0,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, ptype, vstart, vcount);
        LEAVE;
    });
    HOOK(c, "drawPrimitives:vertexStart:vertexCount:instanceCount:", ^void(id self, NSUInteger ptype, NSUInteger vstart, NSUInteger vcount, NSUInteger icount) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"primitives", ptype, vstart, vcount, icount, 0, 0, 0, 0, nil, 0,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, ptype, vstart, vcount, icount);
        LEAVE;
    });
    HOOK(c, "drawPrimitives:vertexStart:vertexCount:instanceCount:baseInstance:", ^void(id self, NSUInteger ptype, NSUInteger vstart, NSUInteger vcount, NSUInteger icount, NSUInteger binst) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"primitives", ptype, vstart, vcount, icount, 0, binst, 0, 0, nil, 0,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, ptype, vstart, vcount, icount, binst);
        LEAVE;
    });
    HOOK(c, "drawIndexedPrimitives:indexCount:indexType:indexBuffer:indexBufferOffset:", ^void(id self, NSUInteger ptype, NSUInteger icount, NSUInteger itype, id<MTLBuffer> ibuf, NSUInteger ioff) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"indexed", ptype, 0, 0, 1, 0, 0, icount, itype, ibuf, ioff,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger))_o)(self, _s, ptype, icount, itype, ibuf, ioff);
        LEAVE;
    });
    HOOK(c, "drawIndexedPrimitives:indexCount:indexType:indexBuffer:indexBufferOffset:instanceCount:", ^void(id self, NSUInteger ptype, NSUInteger icount, NSUInteger itype, id<MTLBuffer> ibuf, NSUInteger ioff, NSUInteger inst) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"indexed", ptype, 0, 0, inst, 0, 0, icount, itype, ibuf, ioff,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger, NSUInteger))_o)(self, _s, ptype, icount, itype, ibuf, ioff, inst);
        LEAVE;
    });
    HOOK(c, "drawIndexedPrimitives:indexCount:indexType:indexBuffer:indexBufferOffset:instanceCount:baseVertex:baseInstance:", ^void(id self, NSUInteger ptype, NSUInteger icount, NSUInteger itype, id<MTLBuffer> ibuf, NSUInteger ioff, NSUInteger inst, NSInteger bvert, NSUInteger binst) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"indexed", ptype, 0, 0, inst, bvert, binst, icount, itype, ibuf, ioff,
                                      MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0));
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger, NSUInteger, NSInteger, NSUInteger))_o)(self, _s, ptype, icount, itype, ibuf, ioff, inst, bvert, binst);
        LEAVE;
    });
    HOOK(c, "drawMeshThreadgroups:threadsPerObjectThreadgroup:threadsPerMeshThreadgroup:", ^void(id self, MTLSize g, MTLSize ot, MTLSize mt) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"mesh_threadgroups", 0, 0, 0, 1, 0, 0, 0, 0, nil, 0, g, ot, mt);
        ((void (*)(id, SEL, MTLSize, MTLSize, MTLSize))_o)(self, _s, g, ot, mt);
        LEAVE;
    });
    HOOK(c, "drawMeshThreads:threadsPerObjectThreadgroup:threadsPerMeshThreadgroup:", ^void(id self, MTLSize g, MTLSize ot, MTLSize mt) {
        ENTER(_n);
        if (outer) record_render_draw(self, @"mesh_threads", 0, 0, 0, 1, 0, 0, 0, 0, nil, 0, g, ot, mt);
        ((void (*)(id, SEL, MTLSize, MTLSize, MTLSize))_o)(self, _s, g, ot, mt);
        LEAVE;
    });
    // Indirect/tile/patch/ICB render commands may write buffers: bump drawCount so firstDrawClean clears.
#define HOOK_RENDER_BUMP(SELSTR, SIG, ARGS, CALL) \
    HOOK(c, SELSTR, ^void ARGS { ENTER(_n); if (outer) render_bump_draw(self); ((void (*)SIG)_o) CALL; LEAVE; })
    HOOK_RENDER_BUMP("drawPrimitives:indirectBuffer:indirectBufferOffset:",
        (id, SEL, NSUInteger, id, NSUInteger), (id self, NSUInteger pt, id ib, NSUInteger off), (self, _s, pt, ib, off));
    HOOK_RENDER_BUMP("drawIndexedPrimitives:indexType:indexBuffer:indexBufferOffset:indirectBuffer:indirectBufferOffset:",
        (id, SEL, NSUInteger, NSUInteger, id, NSUInteger, id, NSUInteger),
        (id self, NSUInteger pt, NSUInteger it, id ibuf, NSUInteger ioff, id ind, NSUInteger indOff),
        (self, _s, pt, it, ibuf, ioff, ind, indOff));
    HOOK_RENDER_BUMP("drawMeshThreadgroupsWithIndirectBuffer:indirectBufferOffset:threadsPerObjectThreadgroup:threadsPerMeshThreadgroup:",
        (id, SEL, id, NSUInteger, MTLSize, MTLSize), (id self, id ind, NSUInteger indOff, MTLSize ot, MTLSize mt), (self, _s, ind, indOff, ot, mt));
    HOOK_RENDER_BUMP("dispatchThreadsPerTile:", (id, SEL, MTLSize), (id self, MTLSize sz), (self, _s, sz));
    HOOK_RENDER_BUMP("executeCommandsInBuffer:withRange:", (id, SEL, id, NSRange), (id self, id icb, NSRange rg), (self, _s, icb, rg));
    HOOK_RENDER_BUMP("executeCommandsInBuffer:indirectBuffer:indirectBufferOffset:",
        (id, SEL, id, id, NSUInteger), (id self, id icb, id ib, NSUInteger off), (self, _s, icb, ib, off));
    HOOK_RENDER_BUMP("drawPatches:patchStart:patchCount:patchIndexBuffer:patchIndexBufferOffset:instanceCount:baseInstance:",
        (id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger, NSUInteger, NSUInteger),
        (id self, NSUInteger ncp, NSUInteger ps, NSUInteger pc, id pib, NSUInteger pio, NSUInteger ic, NSUInteger bi),
        (self, _s, ncp, ps, pc, pib, pio, ic, bi));
    HOOK_RENDER_BUMP("drawIndexedPatches:patchStart:patchCount:patchIndexBuffer:patchIndexBufferOffset:controlPointIndexBuffer:controlPointIndexBufferOffset:instanceCount:baseInstance:",
        (id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger, id, NSUInteger, NSUInteger, NSUInteger),
        (id self, NSUInteger ncp, NSUInteger ps, NSUInteger pc, id pib, NSUInteger pio, id cib, NSUInteger cio, NSUInteger ic, NSUInteger bi),
        (self, _s, ncp, ps, pc, pib, pio, cib, cio, ic, bi));
#undef HOOK_RENDER_BUMP
    HOOK(c, "endEncoding", ^void(id self) {
        ENTER(_n);
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
}

static void render_encoder_created(id enc, id cb, id desc) {
    if (!enc) return;
    RecRenderEnc *e = [RecRenderEnc new];
    e->cb = cb_state(cb);
    e->cbObj = cb;
    LOCK;
    e->eid = ++g_objid;
    e->firstDrawClean = (e->cb != nil && !e->cb->opaque);
    UNLOCK;
    e->lock = OS_UNFAIR_LOCK_INIT;
    for (int i = 0; i < MAXB; i++) e->vstrides[i] = NOSTRIDE;
    if ([desc isKindOfClass:[MTLRenderPassDescriptor class]]) {
        MTLRenderPassDescriptor *rpd = (MTLRenderPassDescriptor *)desc;
        e->passInfo = render_pass_info(rpd);
        @try {
            for (NSUInteger i = 0; i < 8; i++) {
                id<MTLTexture> tex = rpd.colorAttachments[i] ? rpd.colorAttachments[i].texture : nil;
                id tb = tex ? texture_buffer(tex) : nil;
                if (tb && e->cb) touch(e->cb, tb);
            }
            id<MTLTexture> dtex = rpd.depthAttachment ? rpd.depthAttachment.texture : nil;
            id dtb = dtex ? texture_buffer(dtex) : nil;
            if (dtb && e->cb) touch(e->cb, dtb);
            id<MTLTexture> stex = rpd.stencilAttachment ? rpd.stencilAttachment.texture : nil;
            id stb = stex ? texture_buffer(stex) : nil;
            if (stb && e->cb) touch(e->cb, stb);
        } @catch (NSException *ex) {}
    }
    objc_setAssociatedObject(enc, kRenderEnc, e, OBJC_ASSOCIATION_RETAIN);
    hook_render_encoder_class(object_getClass(enc));
    if (cb) opaque_encoder(cb, @"render");
}

// An encoder whose work the recorder does not follow (parallel render, acceleration structures,
// resource state, ML) writes memory it cannot name: all memory is pending (is_dirty) until its
// command buffer completes, and an opaque_pass event is emitted into the ordering trace.
MTLREC_INTERNAL void opaque_encoder(id cb, NSString *kind) {
    RecCB *s = cb_state(cb);
    uint64_t cbid = s ? s->cbid : 0;
    LOCK;
    if (s && !s->opaque && !s->released) { s->opaque = YES; g_opaque++; }
    UNLOCK;
    emit(@{@"ev": @"opaque_pass", @"cb": @(cbid), @"kind": kind ?: @"unknown"});
}

MTLREC_INTERNAL void hook_cb_class(Class c) {
    CLAIM_GUARD(@"commandbuffer", c);
    static const char *const opaque0[] = {"accelerationStructureCommandEncoder", "resourceStateCommandEncoder"};
    static const char *const opaque0k[] = {"accel", "resource_state"};
    static const char *const opaque1[] = {
        "parallelRenderCommandEncoderWithDescriptor:", "accelerationStructureCommandEncoderWithDescriptor:",
        "resourceStateCommandEncoderWithDescriptor:"};
    static const char *const opaque1k[] = {"parallel_render", "accel", "resource_state"};
    HOOK(c, "renderCommandEncoderWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) render_encoder_created((__bridge id)r, self, desc);
        LEAVE; return r;
    });
    for (size_t i = 0; i < 2; i++) {
        NSString *kind = [NSString stringWithUTF8String:opaque0k[i]];
        HOOK(c, opaque0[i], ^void *(id self) {
            ENTER(_n);
            void *r = ((IMP_o)_o)(self, _s);
            if (outer && r) {
                opaque_encoder(self, kind);
                if ([kind isEqualToString:@"accel"]) hook_accel_encoder_class(object_getClass((__bridge id)r));
            }
            LEAVE; return r;
        });
    }
    for (size_t i = 0; i < 3; i++) {
        NSString *kind = [NSString stringWithUTF8String:opaque1k[i]];
        HOOK(c, opaque1[i], ^void *(id self, id desc) {
            ENTER(_n);
            void *r = ((IMP_oo)_o)(self, _s, desc);
            if (outer && r) {
                opaque_encoder(self, kind);
                if ([kind isEqualToString:@"accel"]) hook_accel_encoder_class(object_getClass((__bridge id)r));
            }
            LEAVE; return r;
        });
    }
    HOOK(c, "encodeWaitForEvent:value:", ^void(id self, id ev, uint64_t value) {
        ENTER(_n);
        if (outer && ev) {
            RecCB *st = cb_state(self);
            LOCK; [g_waits addObject:make_wait(ev, value, st)]; UNLOCK;
            emit(@{@"ev": @"wait", @"cb": @(st ? st->cbid : 0), @"event": @(obj_uid(ev)), @"value": @(value)});
        }
        ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, value);
        LEAVE;
    });
    HOOK(c, "encodeSignalEvent:value:", ^void(id self, id ev, uint64_t value) {
        ENTER(_n);
        if (outer && ev) {
            RecCB *st = cb_state(self);
            emit(@{@"ev": @"signal", @"cb": @(st ? st->cbid : 0), @"event": @(obj_uid(ev)), @"value": @(value)});
        }
        ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, value);
        LEAVE;
    });
    HOOK(c, "computeCommandEncoder", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (outer && r) encoder_created((__bridge id)r, self, YES, MTLDispatchTypeSerial);
        LEAVE; return r;
    });
    HOOK(c, "computeCommandEncoderWithDispatchType:", ^void *(id self, NSUInteger t) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, t);
        if (outer && r) encoder_created((__bridge id)r, self, YES, (NSInteger)t);
        LEAVE; return r;
    });
    HOOK(c, "computeCommandEncoderWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        NSInteger t = MTLDispatchTypeSerial;
        @try { t = (NSInteger)[(MTLComputePassDescriptor *)desc dispatchType]; } @catch (NSException *e) {}
        if (outer && r) encoder_created((__bridge id)r, self, YES, t);
        LEAVE; return r;
    });
    HOOK(c, "blitCommandEncoder", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (outer && r) encoder_created((__bridge id)r, self, NO, -1);
        LEAVE; return r;
    });
    HOOK(c, "blitCommandEncoderWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) encoder_created((__bridge id)r, self, NO, -1);
        LEAVE; return r;
    });
    HOOK(c, "waitUntilCompleted", ^void(id self) {
        ENTER(_n);
        if (outer) emit_wait_enter(self, @"completed");
        ((void (*)(id, SEL))_o)(self, _s);
        if (outer) host_saw(self);
        LEAVE;
    });
    HOOK(c, "waitUntilScheduled", ^void(id self) {
        ENTER(_n);
        if (outer) emit_wait_enter(self, @"scheduled");
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    void (^emitPresent)(id) = ^(id cb) {
        unsigned long long ep = atomic_fetch_add_explicit(&g_present_epoch, 1, memory_order_acq_rel) + 1;
        RecCB *s = cb_state(cb);
        emit(@{@"ev": @"present", @"cb": @(s ? s->cbid : 0), @"present_epoch": @(ep)});
    };
    HOOK(c, "presentDrawable:", ^void(id self, id drawable) {
        ENTER(_n);
        if (outer) emitPresent(self);
        ((void (*)(id, SEL, id))_o)(self, _s, drawable);
        LEAVE;
    });
    static const char *const presentTimeSels[] = {"presentDrawable:atTime:", "presentDrawable:afterMinimumDuration:"};
    for (size_t i = 0; i < 2; i++) {
        HOOK(c, presentTimeSels[i], ^void(id self, id drawable, CFTimeInterval t) {
            ENTER(_n);
            if (outer) emitPresent(self);
            ((void (*)(id, SEL, id, CFTimeInterval))_o)(self, _s, drawable, t);
            LEAVE;
        });
    }
    HOOK(c, "status", ^NSInteger(id self) {
        ENTER(_n);
        NSInteger r = ((NSInteger (*)(id, SEL))_o)(self, _s);
        if (outer && r >= (NSInteger)MTLCommandBufferStatusCompleted) host_saw(self);
        LEAVE; return r;
    });
    HOOK(c, "addCompletedHandler:", ^void(id self, MTLCommandBufferHandler block) {
        ENTER(_n);
        MTLCommandBufferHandler pass = block;
        if (outer && !t_ours && block) {
            (void)cb_state(self);
            MTLCommandBufferHandler copy = [block copy];
            pass = ^(id<MTLCommandBuffer> done) {
                atomic_fetch_add(&g_handlers, 1);
                t_depth++;
                host_saw_via(done, @"completed_handler");
                t_depth--;
                atomic_fetch_sub(&g_handlers, 1);
                AS_PROGRAM(copy(done));
            };
        }
        ((void (*)(id, SEL, MTLCommandBufferHandler))_o)(self, _s, pass);
        LEAVE;
    });
    HOOK(c, "useResidencySet:", ^void(id self, id rs) {
        ENTER(_n);
        if (outer && rs) cb_use_rset(self, rs);
        ((void (*)(id, SEL, id))_o)(self, _s, rs);
        LEAVE;
    });
    HOOK(c, "useResidencySets:count:", ^void(id self, const __unsafe_unretained id *rss, NSUInteger n) {
        ENTER(_n);
        if (outer && rss)
            for (NSUInteger i = 0; i < n; i++) if (rss[i]) cb_use_rset(self, rss[i]);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rss, n);
        LEAVE;
    });
    HOOK(c, "enqueue", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecCB *s = cb_state(self);
            pthread_mutex_lock(&g_commit_lock);
            LOCK;
            if (s && !s->enq && !atomic_load(&s->committed)) { s->enq = s->pos = ++g_enqn; [g_enq addObject:s]; }
            UNLOCK;
            emit(@{@"ev": @"enqueue", @"cb": @(s ? s->cbid : 0)});
            ((void (*)(id, SEL))_o)(self, _s);
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL))_o)(self, _s);
        }
        LEAVE;
    });
    HOOK(c, "commit", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecCB *s = cb_state(self);
            if (s) {
                BOOL alreadyCommitted = atomic_load(&s->committed);
                if (!alreadyCommitted) cb_active(s);
                NSMutableArray *priv = [NSMutableArray array];
                if (!alreadyCommitted && g_after_on && g_snap_private) {
                    LOCK;
                    for (NSUInteger i = 0; i < s->afters.count; i++) {
                        if (s->afters[i][4] != [NSNull null]) continue;
                        id<MTLBuffer> b = ((RecWeakBox *)s->afters[i][2])->obj;
                        NSUInteger off = [s->afters[i][3] unsignedLongValue];
                        if (b && b.storageMode == MTLStorageModePrivate && b.length > off &&
                            b.length - off <= g_snap_max)
                            [priv addObject:@[@(i), s->afters[i]]];
                    }
                    UNLOCK;
                }
                if (priv.count) {
                    // Append a read-only blit that copies the private buffers into staging
                    // buffers, so the completion handler can read their final contents.
                    BOOL prev_ours = t_ours;
                    t_ours = YES;
                    id<MTLBlitCommandEncoder> be = [(id<MTLCommandBuffer>)self blitCommandEncoder];
                    if (be) {
                        for (NSArray *ent in priv) {
                            NSUInteger i = [ent[0] unsignedLongValue];
                            NSArray *a = ent[1];
                            id<MTLBuffer> b = ((RecWeakBox *)a[2])->obj;
                            if (!b) continue;
                            NSUInteger off = [a[3] unsignedLongValue];
                            if (b.length <= off) continue;
                            id<MTLBuffer> sb = [b.device newBufferWithLength:b.length - off options:MTLResourceStorageModeShared];
                            if (!sb) continue;          // no memory: this after-snapshot stays null
                            [be copyFromBuffer:b sourceOffset:off toBuffer:sb destinationOffset:0 size:b.length - off];
                            LOCK;
                            if (i < s->afters.count && s->afters[i] == a)
                                s->afters[i] = @[a[0], a[1], a[2], a[3], sb];
                            UNLOCK;
                        }
                        [be endEncoding];
                    }
                    t_ours = prev_ours;
                }
            }
            // Serialize recheck_snapshots (pos assignment & snapshot validation), committed state,
            // commit event, and the real [cb commit] so concurrent threads cannot invert pos or
            // trace order relative to Metal's queue commit order.
            pthread_mutex_lock(&g_commit_lock);
            if (s) {
                recheck_snapshots(s);
                LOCK;
                atomic_store(&s->committed, YES);
                [g_enq removeObject:s];
                UNLOCK;
                if (g_guard) guard_protect_cb(s);
            }
            int gsup = guard_suppress_push();
            emit(@{@"ev": @"commit", @"cb": @(s ? s->cbid : 0)});
            ((void (*)(id, SEL))_o)(self, _s);
            guard_suppress_pop(gsup);
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            int gsup = guard_suppress_push();
            ((void (*)(id, SEL))_o)(self, _s);
            guard_suppress_pop(gsup);
        }
        LEAVE;
    });
}


// --------------------------------------------------------------------------- IO command queues
// An IO command buffer (MTLIOCommandQueue) loads file data into buffers, textures, or raw host
// memory when the system gets to it: destinations stay pending memory (touch / opaque) until
// completion, and the CB is tracked in g_live_cbs with its events (cb/enc/blit/wait/signal/
// enqueue/commit/complete/host_wait) so hazard ordering and buffer lifetime (UAF) see IO work.
static NSInteger io_to_cb_status(NSInteger ios) {
    if (ios == MTLIOStatusError) return (NSInteger)MTLCommandBufferStatusError;
    if (ios == MTLIOStatusComplete || ios == MTLIOStatusCancelled) return (NSInteger)MTLCommandBufferStatusCompleted;
    return (NSInteger)MTLCommandBufferStatusCommitted;
}
static RecCB *io_state_q(id cb, long qid, int unretained) {
    if (!cb) return nil;
    pthread_mutex_lock(&g_cb_init_lock);
    RecCB *s = objc_getAssociatedObject(cb, kState);
    if (s) {
        while (!s->ready) pthread_cond_wait(&g_cb_init_cond, &g_cb_init_lock);
        pthread_mutex_unlock(&g_cb_init_lock);
        return s;
    }
    s = new_cb_state(cb);
    s->qid = qid;
    s->obj = cb;
    s->isIO = YES;
    s->ready = NO;
    LOCK;
    objc_setAssociatedObject(cb, kState, s, OBJC_ASSOCIATION_RETAIN);
    if (g_live_cbs) [g_live_cbs addObject:s];
    UNLOCK;
    pthread_mutex_unlock(&g_cb_init_lock);
    emit(@{@"ev": @"cb", @"cb": @(s->cbid), @"q": @(qid), @"unretained": @(unretained), @"io": @1});
    RecCB *strong = s;
    BOOL prev_ours = t_ours;
    t_ours = YES;
    [(id<MTLIOCommandBuffer>)cb addCompletedHandler:^(id<MTLIOCommandBuffer> done) {
        RecCB *st = strong;
        atomic_fetch_add(&g_handlers, 1);
        t_depth++;
        if (g_guard) guard_unprotect_cb(st->cbid, (int)io_to_cb_status((NSInteger)done.status));
        if (g_events_on) {
            NSMutableDictionary *ev = [NSMutableDictionary dictionaryWithDictionary:error_info(done.error)];
            ev[@"ev"] = @"complete";
            ev[@"cb"] = @(st->cbid);
            ev[@"status"] = @(io_to_cb_status((NSInteger)done.status));
            emit(ev);
        }
        LOCK;
        [st->guardBufs removeAllObjects];
        UNLOCK;
        release_touched(st);
        cb_done(st);
        t_depth--;
        atomic_fetch_sub(&g_handlers, 1);
    }];
    t_ours = prev_ours;
    cb_mark_ready(s);
    return s;
}
static RecCB *io_state(id cb) { return io_state_q(cb, 0, -1); }
static long io_enc_id(RecCB *s) {
    if (!s) return 0;
    LOCK;
    long eid = s->ioEncId;
    if (!eid) {
        eid = ++g_objid;
        s->ioEncId = eid;
        UNLOCK;
        emit(@{@"ev": @"enc", @"enc": @(eid), @"cb": @(s->cbid), @"kind": @"blit", @"concurrent": @NO});
        return eid;
    }
    UNLOCK;
    return eid;
}
static void io_close_enc(RecCB *s) {
    if (!s) return;
    LOCK;
    long eid = s->ioEncId;
    BOOL closeEnc = (eid != 0 && !s->ioEncEnded);
    if (closeEnc) { s->ioEncId = 0; s->ioEncEnded = NO; }
    UNLOCK;
    if (closeEnc) emit(@{@"ev": @"end", @"enc": @(eid)});
}
static void io_host_saw(id cb, NSString *via) {
    RecCB *s = objc_getAssociatedObject(cb, kState);
    if (!s || atomic_load_explicit(&s->hostSaw, memory_order_acquire)) return;
    NSInteger ios = (NSInteger)[(id<MTLIOCommandBuffer>)cb status];
    if (ios != MTLIOStatusComplete && ios != MTLIOStatusCancelled && ios != MTLIOStatusError) return;
    emit_host_wait_once(s, io_to_cb_status(ios), error_info([(id<MTLIOCommandBuffer>)cb error]), via);
}
static void hook_iocb_class(Class c) {
    CLAIM_GUARD(@"io_commandbuffer", c);
    HOOK(c, "loadBuffer:offset:size:sourceHandle:sourceHandleOffset:", ^void(id self, id buf, NSUInteger off, NSUInteger size, id h, NSUInteger hoff) {
        ENTER(_n);
        if (outer && buf) {
            RecCB *st = io_state(self);
            register_buffer(buf);
            touch(st, buf);
            if (g_events_on) {
                long eid = io_enc_id(st);
                emit(@{@"ev": @"blit", @"enc": @(eid), @"cb": @(st->cbid), @"op": @"fill",
                       @"dst": bref(buf), @"dst_off": @(off), @"size": @(size), @"io": @YES});
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, id, NSUInteger))_o)(self, _s, buf, off, size, h, hoff);
        LEAVE;
    });
    HOOK(c, "loadBytes:size:sourceHandle:sourceHandleOffset:", ^void(id self, void *p, NSUInteger size, id h, NSUInteger hoff) {
        ENTER(_n);
        if (outer && p) {
            uintptr_t base = (uintptr_t)p;
            uint64_t end = size <= UINTPTR_MAX - base ? (uint64_t)(base + size) : (uint64_t)UINTPTR_MAX;
            uint64_t r[4] = {0, 0, base, end};
            touch_mem(io_state(self), PEND_RAW_BIT | (uint64_t)base, r);
        }
        ((void (*)(id, SEL, void *, NSUInteger, id, NSUInteger))_o)(self, _s, p, size, h, hoff);
        LEAVE;
    });
    HOOK(c, "loadTexture:slice:level:size:sourceBytesPerRow:sourceBytesPerImage:destinationOrigin:sourceHandle:sourceHandleOffset:",
         ^void(id self, id tex, NSUInteger slice, NSUInteger level, MTLSize size,
               NSUInteger bytesPerRow, NSUInteger bytesPerImage, MTLOrigin origin, id h, NSUInteger hoff) {
        ENTER(_n);
        if (outer && tex) {
            RecCB *st = io_state(self);
            id<MTLTexture> owner = texture_buffer_owner((id<MTLTexture>)tex);
            id<MTLBuffer> bb = nil;
            NSUInteger boff = 0, dstBpr = 0;
            @try {
                if (owner) {
                    bb = owner.buffer;
                    boff = bb ? owner.bufferOffset : 0;
                    dstBpr = bb ? owner.bufferBytesPerRow : 0;
                }
            } @catch (NSException *ex) {}
            if (bb) {
                register_buffer(bb);
                touch(st, bb);
                if (g_events_on) {
                    NSUInteger blen = bb.length;
                    NSUInteger dstOff = boff;
                    NSUInteger nbytes = (blen > boff) ? (blen - boff) : 0;
                    if (dstBpr > 0 && slice == 0 && level == 0 && origin.z == 0) {
                        NSUInteger rows = size.height ?: 1;
                        if (origin.y <= NSUIntegerMax / dstBpr &&
                            boff <= NSUIntegerMax - origin.y * dstBpr &&
                            rows <= NSUIntegerMax / dstBpr) {
                            NSUInteger yoff = boff + origin.y * dstBpr;
                            if (yoff <= blen) {
                                dstOff = yoff;
                                nbytes = MIN(rows * dstBpr, blen - dstOff);
                            }
                        }
                    }
                    long eid = io_enc_id(st);
                    emit(@{@"ev": @"blit", @"enc": @(eid), @"cb": @(st->cbid), @"op": @"fill",
                           @"dst": bref(bb), @"dst_off": @(dstOff), @"size": @(nbytes), @"io": @YES});
                }
            } else {
                LOCK;
                if (st && !st->opaque && !st->released) { st->opaque = YES; g_opaque++; }
                UNLOCK;
                emit(@{@"ev": @"opaque_pass", @"cb": @(st ? st->cbid : 0), @"kind": @"io_texture"});
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, MTLSize, NSUInteger, NSUInteger, MTLOrigin, id, NSUInteger))_o)(
            self, _s, tex, slice, level, size, bytesPerRow, bytesPerImage, origin, h, hoff);
        LEAVE;
    });
    HOOK(c, "copyStatusToBuffer:offset:", ^void(id self, id buf, NSUInteger off) {
        ENTER(_n);
        if (outer && buf) {
            RecCB *st = io_state(self);
            register_buffer(buf);
            touch(st, buf);
            if (g_events_on) {
                long eid = io_enc_id(st);
                emit(@{@"ev": @"blit", @"enc": @(eid), @"cb": @(st->cbid), @"op": @"fill",
                       @"dst": bref(buf), @"dst_off": @(off), @"size": @(sizeof(MTLIOStatus)), @"io": @YES});
            }
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, buf, off);
        LEAVE;
    });
    HOOK(c, "waitForEvent:value:", ^void(id self, id ev, uint64_t value) {
        ENTER(_n);
        if (outer && ev) {
            hook_event_class(object_getClass(ev));
            RecCB *st = io_state(self);
            io_close_enc(st);
            LOCK; [g_waits addObject:make_wait(ev, value, st)]; UNLOCK;
            emit(@{@"ev": @"wait", @"cb": @(st ? st->cbid : 0), @"event": @(obj_uid(ev)), @"value": @(value)});
        }
        ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, value);
        LEAVE;
    });
    HOOK(c, "signalEvent:value:", ^void(id self, id ev, uint64_t value) {
        ENTER(_n);
        if (outer && ev) {
            hook_event_class(object_getClass(ev));
            RecCB *st = io_state(self);
            io_close_enc(st);
            emit(@{@"ev": @"signal", @"cb": @(st ? st->cbid : 0), @"event": @(obj_uid(ev)), @"value": @(value)});
        }
        ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, value);
        LEAVE;
    });
    HOOK(c, "addBarrier", ^void(id self) {
        ENTER(_n);
        if (outer && g_events_on) {
            RecCB *st = objc_getAssociatedObject(self, kState);
            long eid = 0, cbid = 0;
            if (st) {
                LOCK;
                eid = st->ioEncId;
                cbid = st->cbid;
                UNLOCK;
            }
            if (eid) {
                emit(@{@"ev": @"barrier", @"enc": @(eid), @"cb": @(cbid),
                       @"scope": @((NSUInteger)(MTLBarrierScopeBuffers | MTLBarrierScopeTextures))});
            }
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "enqueue", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecCB *st = io_state(self);
            pthread_mutex_lock(&g_commit_lock);
            LOCK;
            if (st && !st->enq && !atomic_load(&st->committed)) { st->enq = st->pos = ++g_enqn; [g_enq addObject:st]; }
            UNLOCK;
            emit(@{@"ev": @"enqueue", @"cb": @(st ? st->cbid : 0)});
            ((void (*)(id, SEL))_o)(self, _s);
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL))_o)(self, _s);
        }
        LEAVE;
    });
    HOOK(c, "commit", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecCB *st = io_state(self);
            if (st && !atomic_load(&st->committed)) cb_active(st);
            pthread_mutex_lock(&g_commit_lock);
            if (st) {
                io_close_enc(st);
                recheck_snapshots(st);
                LOCK;
                atomic_store(&st->committed, YES);
                [g_enq removeObject:st];
                [st->guardBufs removeAllObjects];
                UNLOCK;
                emit(@{@"ev": @"commit", @"cb": @(st->cbid)});
            }
            ((void (*)(id, SEL))_o)(self, _s);
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL))_o)(self, _s);
        }
        LEAVE;
    });
    HOOK(c, "waitUntilCompleted", ^void(id self) {
        ENTER(_n);
        if (outer) emit_wait_enter(self, @"completed");
        ((void (*)(id, SEL))_o)(self, _s);
        if (outer) io_host_saw(self, nil);
        LEAVE;
    });
    HOOK(c, "status", ^NSInteger(id self) {
        ENTER(_n);
        NSInteger r = ((NSInteger (*)(id, SEL))_o)(self, _s);
        if (outer && (r == MTLIOStatusComplete || r == MTLIOStatusCancelled || r == MTLIOStatusError))
            io_host_saw(self, nil);
        LEAVE; return r;
    });
    HOOK(c, "addCompletedHandler:", ^void(id self, MTLIOCommandBufferHandler block) {
        ENTER(_n);
        MTLIOCommandBufferHandler pass = block;
        if (outer && !t_ours && block) {
            (void)io_state(self);
            MTLIOCommandBufferHandler copy = [block copy];
            pass = ^(id<MTLIOCommandBuffer> done) {
                atomic_fetch_add(&g_handlers, 1);
                t_depth++;
                io_host_saw(done, @"completed_handler");
                t_depth--;
                atomic_fetch_sub(&g_handlers, 1);
                AS_PROGRAM(copy(done));
            };
        }
        ((void (*)(id, SEL, MTLIOCommandBufferHandler))_o)(self, _s, pass);
        LEAVE;
    });
}
static long io_queue_id(id q) {
    (void)q;
    // Serial MTLIOCommandQueue has implicit inter-CB barriers not yet modeled in CmdOrder.lean;
    // emit q=0 so cross-CB serial IO ordering stays conservative (never DEFINITE false positives).
    return 0;
}
MTLREC_INTERNAL void hook_ioqueue_class(Class c) {
    CLAIM_GUARD(@"io_queue", c);
    HOOK(c, "commandBuffer", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (r) hook_iocb_class(object_getClass((__bridge id)r));
        if (r && outer) io_state_q((__bridge id)r, io_queue_id(self), 0);
        LEAVE; return r;
    });
    HOOK(c, "commandBufferWithUnretainedReferences", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (r) hook_iocb_class(object_getClass((__bridge id)r));
        if (r && outer) io_state_q((__bridge id)r, io_queue_id(self), 1);
        LEAVE; return r;
    });
}

