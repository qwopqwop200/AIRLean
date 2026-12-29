// snapshots.m — Encode-time state, buffer registry, and GPU-side snapshots
#import "internal.h"

// --------------------------------------------------------------------------- encode-time state
MTLREC_INTERNAL NSDictionary *error_info(NSError *err) {
    if (!err) return @{};
    NSMutableDictionary *d = [NSMutableDictionary dictionary];
    d[@"domain"] = err.domain ?: @"";
    d[@"code"] = @(err.code);
    d[@"error"] = err.localizedDescription ?: @"";
    NSArray *infos = err.userInfo[MTLCommandBufferEncoderInfoErrorKey];
    if ([infos isKindOfClass:[NSArray class]] && infos.count) {
        NSMutableArray *arr = [NSMutableArray arrayWithCapacity:infos.count];
        for (id<MTLCommandBufferEncoderInfo> info in infos) {
            NSMutableDictionary *ent = [NSMutableDictionary dictionary];
            ent[@"label"] = info.label ?: @"";
            ent[@"state"] = @((NSInteger)info.errorState);
            if (info.debugSignposts.count) ent[@"signposts"] = [info.debugSignposts copy];
            [arr addObject:ent];
        }
        d[@"encoder_info"] = arr;
    }
    return d;
}
MTLREC_INTERNAL void write_after_snaps(RecCB *st, MTLCommandBufferStatus status) {
    if (!st) return;
    LOCK;
    NSArray *afters = [st->afters copy];
    [st->afters removeAllObjects];
    UNLOCK;
    if (!g_after_on) return;
    for (NSArray *a in afters) {
        id<MTLBuffer> b = ((RecWeakBox *)a[2])->obj;
        NSUInteger off = [a[3] unsignedLongValue];
        const void *ptr = NULL;
        size_t len = 0;
        size_t align_off = off;
        int gsup = -1;
        if (a[4] != [NSNull null]) {          // private buffer, copied by our trailing blit
            id<MTLBuffer> sb = a[4];
            if (status == MTLCommandBufferStatusCompleted && sb.contents) {
                ptr = sb.contents;
                len = sb.length;
            }
        } else if (b && cpu_visible(b) && b.length >= off && b.length - off <= g_snap_max && b.contents) {
            gsup = guard_suppress_push();
            ptr = (const uint8_t *)b.contents + off;
            len = b.length - off;
        }
        if (ptr && g_blobs_on) {
            NSString *blob = store_blob_aligned(ptr, len, align_off);
            guard_suppress_pop(gsup);
            write_line(&g_after, @{@"seq": a[0], @"index": a[1], @"blob": blob ?: [NSNull null],
                                   @"status": @((NSInteger)status)});
        } else {
            id data = ptr ? [[NSData dataWithBytes:ptr length:len] base64EncodedStringWithOptions:0] : [NSNull null];
            guard_suppress_pop(gsup);
            write_line(&g_after, @{@"seq": a[0], @"index": a[1], @"data": data,
                                   @"status": @((NSInteger)status)});
        }
    }
}
MTLREC_INTERNAL atomic_int g_handlers;
// A new recorded command buffer (a Metal 3 one, or one begun on a Metal 4 command buffer).
MTLREC_INTERNAL RecCB *new_cb_state(id cb) {
    (void)cb;
    RecCB *s = [RecCB new];
    s->cbid = atomic_fetch_add_explicit(&g_cbid, 1, memory_order_relaxed) + 1;
    s->touched = [NSMutableSet set];
    s->touchedUids = [NSMutableSet set];
    s->afters = [NSMutableArray array];
    s->checks = [NSMutableArray array];
    s->icbChecks = [NSMutableArray array];
    s->guardBufs = [NSMutableArray array];
    s->gsnaps = [NSMutableArray array];
    s->rsets = [NSHashTable weakObjectsHashTable];
    s->noneSeqs = [NSMutableArray array];
    return s;
}
MTLREC_INTERNAL void cb_mark_ready(RecCB *s) {
    pthread_mutex_lock(&g_cb_init_lock);
    s->ready = YES;
    pthread_cond_broadcast(&g_cb_init_cond);
    pthread_mutex_unlock(&g_cb_init_lock);
}
MTLREC_INTERNAL void emit_host_wait_once(RecCB *s, NSInteger st, NSDictionary *errInfo, NSString *via) {
    LOCK;
    if (!atomic_load_explicit(&s->hostSaw, memory_order_acquire)) {
        NSMutableDictionary *ev = [NSMutableDictionary dictionaryWithDictionary:errInfo ?: @{}];
        ev[@"ev"] = @"host_wait"; ev[@"cb"] = @(s->cbid); ev[@"status"] = @(st);
        if (via) ev[@"via"] = via;
        emit(ev);
        atomic_store_explicit(&s->hostSaw, YES, memory_order_release);
    }
    UNLOCK;
}
MTLREC_INTERNAL RecCB *cb_state_q(id cb, id qobj, long qid, int unretained) {
    if (!cb) return nil;
    pthread_mutex_lock(&g_cb_init_lock);
    RecCB *s = objc_getAssociatedObject(cb, kState);
    if (s) {
        while (!s->ready) pthread_cond_wait(&g_cb_init_cond, &g_cb_init_lock);
        pthread_mutex_unlock(&g_cb_init_lock);
        return s;
    }
    s = new_cb_state(cb);
    s->qid = qid; s->queueObj = qobj; s->obj = cb; s->ready = NO;
    LOCK; objc_setAssociatedObject(cb, kState, s, OBJC_ASSOCIATION_RETAIN); [g_live_cbs addObject:s]; UNLOCK;
    pthread_mutex_unlock(&g_cb_init_lock);
    emit(@{@"ev": @"cb", @"cb": @(s->cbid), @"q": @(qid), @"unretained": @(unretained)});
    // Registered as early as possible so it runs before the app's own handlers (which may
    // recycle buffers).
    RecCB *strong = s;
    if (g_guard) {
        [(id<MTLCommandBuffer>)cb addScheduledHandler:^(id<MTLCommandBuffer> sched) {
            (void)sched;
            guard_set_cb_status(strong->cbid, (int)MTLCommandBufferStatusScheduled);
        }];
    }
    [(id<MTLCommandBuffer>)cb addCompletedHandler:^(id<MTLCommandBuffer> done) {
        RecCB *st = strong;
        atomic_fetch_add(&g_handlers, 1);
        t_depth++;     // our own status / error reads are not the program's
        if (g_guard) guard_unprotect_cb(st->cbid, (int)done.status);
        if (g_events_on) {
            LOCK; long cbid = st->cbid; UNLOCK;
            NSMutableDictionary *ev = [NSMutableDictionary dictionaryWithDictionary:error_info(done.error)];
            ev[@"ev"] = @"complete"; ev[@"cb"] = @(cbid); ev[@"status"] = @((NSInteger)done.status);
            emit(ev);
        }
        release_touched(st);
        write_gpu_snaps(st, done.status);
        write_after_snaps(st, done.status);
        cb_done(st);
        t_depth--;
        atomic_fetch_sub(&g_handlers, 1);
    }];
    cb_mark_ready(s);
    return s;
}
MTLREC_INTERNAL RecCB *cb_state(id cb) { return cb_state_q(cb, nil, 0, -1); }
// The program learnt that a command buffer finished (waitUntilCompleted returned, it read a
// final status, or its completion handler ran): GPU work it encodes from now on is ordered
// after that command buffer.
MTLREC_INTERNAL void host_saw_via(id cb, NSString *via) {
    RecCB *s = objc_getAssociatedObject(cb, kState);
    if (!s || atomic_load_explicit(&s->hostSaw, memory_order_acquire)) return;
    NSInteger st = (NSInteger)[(id<MTLCommandBuffer>)cb status];
    if (st < (NSInteger)MTLCommandBufferStatusCompleted) return;
    if (g_guard) guard_unprotect_cb(s->cbid, (int)st);
    emit_host_wait_once(s, st, error_info([(id<MTLCommandBuffer>)cb error]), via);
}
MTLREC_INTERNAL void host_saw(id cb) { host_saw_via(cb, nil); }

// Pre-wait tracing: emit wait_enter right before blocking in waitUntilCompleted / waitUntilScheduled.
MTLREC_INTERNAL void emit_wait_enter(id cb, NSString *kind) {
    if (!g_events_on) return;
    RecCB *s = objc_getAssociatedObject(cb, kState);
    long cbid = 0;
    BOOL enq = NO, comm = NO;
    if (s) {
        LOCK;
        cbid = s->cbid;
        enq = (s->enq != 0);
        comm = atomic_load(&s->committed);
        UNLOCK;
    }
    uint64_t tid = 0;
    if (pthread_threadid_np(NULL, &tid) != 0) tid = (uint64_t)(uintptr_t)pthread_self();
    emit(@{@"ev": @"wait_enter", @"cb": @(cbid), @"tid": @(tid), @"kind": kind,
           @"enqueued": @(enq), @"committed": @(comm)});
}

MTLREC_INTERNAL RecEnc *enc_state(id enc) { return enc ? objc_getAssociatedObject(enc, kState) : nil; }

// The state of a new encoder of the recorded command buffer `cb` (a Metal 3 or Metal 4 one).
MTLREC_INTERNAL RecEnc *new_enc_state(id enc, RecCB *cb, BOOL concurrent) {
    RecEnc *e = [RecEnc new];
    e->cb = cb;
    e->used = [NSHashTable hashTableWithOptions:NSPointerFunctionsWeakMemory | NSPointerFunctionsObjectPointerPersonality];
    e->usedUsage = [NSMutableDictionary dictionary];
    e->usedHeaps = [NSHashTable hashTableWithOptions:NSPointerFunctionsWeakMemory | NSPointerFunctionsObjectPointerPersonality];
    e->everBound = [NSHashTable weakObjectsHashTable];
    e->noneSeqs = [NSMutableArray array];
    e->concurrent = concurrent;
    for (int i = 0; i < MAXB; i++) e->strides[i] = NOSTRIDE;
    LOCK; e->eid = ++g_objid; UNLOCK;
    objc_setAssociatedObject(enc, kState, e, OBJC_ASSOCIATION_RETAIN);
    return e;
}
// dispatchType: 0 serial, 1 concurrent, -1 not a compute encoder
MTLREC_INTERNAL void encoder_created(id enc, id cb, BOOL compute, NSInteger dispatchType) {
    if (!enc) return;
    RecEnc *e = new_enc_state(enc, cb_state(cb), dispatchType == MTLDispatchTypeConcurrent);
    if (e->concurrent) e->group = [NSMutableArray array];
    emit(@{@"ev": @"enc", @"enc": @(e->eid), @"cb": @(e->cb ? e->cb->cbid : 0),
           @"kind": compute ? @"compute" : @"blit",
           @"concurrent": @(dispatchType == MTLDispatchTypeConcurrent)});
    if (compute) {
        if (g_encoder_status) {
            @try {
                if (![(id<MTLCommandEncoder>)enc label].length) {
                    [(id<MTLCommandEncoder>)enc setLabel:[NSString stringWithFormat:@"airlean:enc:%ld", e->eid]];
                }
            } @catch (NSException *ex) {}
        }
        hook_compute_encoder_class(object_getClass(enc));
    } else hook_blit_encoder_class(object_getClass(enc));
}
MTLREC_INTERNAL RecEnc *enc_busy_in(id enc, const char *sel) {
    RecEnc *e = enc_state(enc);
    if (!e) return nil;
    uint64_t me = 0;
    if (pthread_threadid_np(NULL, &me) != 0 || me == 0) me = (uint64_t)(uintptr_t)pthread_self();
    if (!me) me = 1;
    if (!os_unfair_lock_trylock(&e->busy_lock)) {
        // another thread holds it; it names itself in `busy` right after taking it
        uint64_t other = atomic_load_explicit(&e->busy, memory_order_acquire);
        for (int k = 0; k < 100000 && (other == 0 || other == me); k++)
            other = atomic_load_explicit(&e->busy, memory_order_acquire);
        if (other == me) other = 0;
        const char *osel = atomic_load_explicit(&e->busy_sel, memory_order_acquire);
        LOCK;
        BOOL first = !e->raced;
        e->raced = YES;
        UNLOCK;
        if (first)
            emit(@{@"ev": @"concurrent", @"enc": @(e->eid), @"cb": @(e->cb ? e->cb->cbid : 0),
                   @"sel": @(sel), @"other_sel": @(osel ?: "?"), @"tid": @(me), @"other_tid": @(other)});
        os_unfair_lock_lock(&e->busy_lock);
    }
    atomic_store_explicit(&e->busy_sel, sel, memory_order_release);
    atomic_store_explicit(&e->busy, me, memory_order_release);
    return e;
}
MTLREC_INTERNAL void enc_event(id enc, NSString *ev, NSDictionary *extra) {
    RecEnc *e = enc_state(enc);
    if (!e) return;
    NSMutableDictionary *d = [NSMutableDictionary dictionaryWithDictionary:extra ?: @{}];
    d[@"ev"] = ev;
    d[@"enc"] = @(e->eid);
    d[@"cb"] = @(e->cb ? e->cb->cbid : 0);
    emit(d);
}

MTLREC_INTERNAL void set_buf(id enc, id buf, NSUInteger off, NSUInteger stride, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e || idx >= MAXB) return;
    e->bufs[idx] = buf; e->offs[idx] = off; e->strides[idx] = stride; e->bytes[idx] = nil;
    e->nilset[idx] = buf == nil;
    vft_unbind(e, idx);
    [e->rtSlots removeIndex:idx];
    [e->rtIftSlots removeIndex:idx];
    [e->rtIftObjs removeObjectForKey:@(idx)];
    e->rtIft = (e->rtIftSlots.count > 0);
    [e->rtAccels removeObjectForKey:@(idx)];
    LOCK;
    e->accelUids[idx] = 0;
    e->accelUntracked[idx] = NO;
    UNLOCK;
    if (buf) {
        register_buffer(buf);
        e->buf_uids[idx] = buf_pend_key_existing(buf);
        [e->everBound addObject:buf];
    } else {
        e->buf_uids[idx] = 0;
    }
}
MTLREC_INTERNAL void set_bytes(id enc, const void *p, NSUInteger len, NSUInteger stride, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e || idx >= MAXB) return;
    e->bufs[idx] = nil; e->buf_uids[idx] = 0; e->strides[idx] = stride;
    e->bytes[idx] = (p && len && len <= g_snap_max) ? [NSData dataWithBytes:p length:len] : [NSData data];
    e->nilset[idx] = NO;
    vft_unbind(e, idx);
    [e->rtSlots removeIndex:idx];
    [e->rtIftSlots removeIndex:idx];
    [e->rtIftObjs removeObjectForKey:@(idx)];
    e->rtIft = (e->rtIftSlots.count > 0);
    [e->rtAccels removeObjectForKey:@(idx)];
    LOCK;
    e->accelUids[idx] = 0;
    e->accelUntracked[idx] = NO;
    UNLOCK;
}
MTLREC_INTERNAL const void *kAccelDesc = &kAccelDesc;

static NSString *snap_rt_buf_b64(id<MTLBuffer> buf, NSUInteger off, NSUInteger maxLen) {
    if (!buf || buf.storageMode == MTLStorageModePrivate) return nil;
    NSUInteger blen = buf.length;
    if (off > blen) return nil;
    NSUInteger avail = blen - off;
    NSUInteger n = (maxLen > 0 && maxLen < avail) ? maxLen : avail;
    if (n == 0 || n > (16u * 1024u * 1024u)) return nil;
    int gsup = guard_suppress_push();
    const void *p = buf.contents;
    NSData *data = p ? [NSData dataWithBytes:(const uint8_t *)p + off length:n] : nil;
    guard_suppress_pop(gsup);
    if (!data) return nil;
    return [data base64EncodedStringWithOptions:0];
}

static NSUInteger rt_attr_format_size(MTLAttributeFormat fmt) {
    switch (fmt) {
        case MTLAttributeFormatFloat:  return 4;
        case MTLAttributeFormatFloat2: return 8;
        case MTLAttributeFormatFloat3: return 12;
        case MTLAttributeFormatFloat4: return 16;
        case MTLAttributeFormatHalf:   return 2;
        case MTLAttributeFormatHalf2:  return 4;
        case MTLAttributeFormatHalf3:  return 6;
        case MTLAttributeFormatHalf4:  return 8;
        default: return 0;
    }
}

static NSDictionary *capture_triangle_geom(
    id<MTLBuffer> vbuf, NSUInteger voff, NSUInteger triCount,
    MTLAttributeFormat vfmt, NSUInteger rawStride,
    id<MTLBuffer> ibuf, NSUInteger ioff, MTLIndexType itype,
    id<MTLBuffer> xbuf, NSUInteger xoff, NSInteger xlayout,
    BOOL opaque, NSString *geomType, BOOL isMotion, NSUInteger kfCount)
{
    NSUInteger vfmtSize = rt_attr_format_size(vfmt);
    NSUInteger stride = rawStride ? rawStride : vfmtSize;
    if (stride == 0 || vfmtSize == 0) return @{@"kind": @"unsupported_geom"};
    NSString *ib64 = nil;
    NSUInteger vBytes = 0;
    if (ibuf) {
        NSUInteger idxElem = (itype == MTLIndexTypeUInt16) ? 2 : 4;
        if (triCount > (16u * 1024u * 1024u) / (3u * idxElem)) return @{@"kind": @"private_buf"};
        NSUInteger iBytes = triCount * 3 * idxElem;
        ib64 = triCount > 0 ? snap_rt_buf_b64(ibuf, ioff, iBytes) : @"";
        if (!ib64 && triCount > 0) return @{@"kind": @"private_buf"};
        // Snapshot remaining vertex buffer from voff (bounded to 16 MiB)
        vBytes = 0;
    } else {
        if (triCount > 0 && (stride > (16u * 1024u * 1024u) / 3u || triCount > (16u * 1024u * 1024u) / (3u * stride)))
            return @{@"kind": @"private_buf"};
        vBytes = triCount * 3 * stride;
    }
    NSString *vb64 = triCount > 0 ? snap_rt_buf_b64(vbuf, voff, vBytes) : @"";
    if (!vb64 && triCount > 0) return @{@"kind": @"private_buf"};
    NSMutableDictionary *g = [@{
        @"geom_type": geomType,
        @"triangle_count": @(triCount),
        @"vertex_stride": @(stride),
        @"vertex_format": @((NSUInteger)vfmt),
        @"vertex_b64": vb64 ?: @"",
        @"opaque": @(opaque),
    } mutableCopy];
    if (ibuf) {
        g[@"index_type"] = @((NSUInteger)itype);
        g[@"index_b64"] = ib64 ?: @"";
    }
    if (xbuf) {
        NSString *xb64 = snap_rt_buf_b64(xbuf, xoff, 48);
        if (!xb64) return @{@"kind": @"private_buf"};
        g[@"transform_b64"] = xb64;
        if (xlayout != 0) g[@"transform_layout"] = @(xlayout);
    }
    if (isMotion) {
        g[@"motion"] = @YES;
        g[@"keyframe_count"] = @(kfCount);
        g[@"captured_keyframe"] = @(0);
    }
    return g;
}

static NSDictionary *capture_bbox_geom(
    id<MTLBuffer> bbuf, NSUInteger boff, NSUInteger bbCount, NSUInteger rawStride,
    BOOL opaque, NSString *geomType, BOOL isMotion, NSUInteger kfCount)
{
    NSUInteger stride = rawStride ? rawStride : 24;
    if (stride < 24) return @{@"kind": @"unsupported_geom"};
    if (bbCount > (16u * 1024u * 1024u) / stride) return @{@"kind": @"private_buf"};
    NSUInteger nBytes = bbCount * stride;
    NSString *bbb64 = bbCount > 0 ? snap_rt_buf_b64(bbuf, boff, nBytes) : @"";
    if (!bbb64 && bbCount > 0) return @{@"kind": @"private_buf"};
    NSMutableDictionary *g = [@{
        @"geom_type": geomType,
        @"bounding_box_count": @(bbCount),
        @"bounding_box_stride": @(stride),
        @"bounding_box_b64": bbb64 ?: @"",
        @"opaque": @(opaque),
    } mutableCopy];
    if (isMotion) {
        g[@"motion"] = @YES;
        g[@"keyframe_count"] = @(kfCount);
        g[@"captured_keyframe"] = @(0);
    }
    return g;
}

static NSDictionary *capture_curve_geom(
    id<MTLBuffer> cpBuf, NSUInteger cpOff, NSUInteger cpCount, MTLAttributeFormat cpFmt, NSUInteger rawCpStride,
    id<MTLBuffer> radBuf, NSUInteger radOff, MTLAttributeFormat radFmt, NSUInteger rawRadStride,
    id<MTLBuffer> idxBuf, NSUInteger idxOff, MTLIndexType idxType,
    NSUInteger segCount, NSUInteger segCpCount,
    NSInteger curveType, NSInteger curveBasis, NSInteger curveEndCaps,
    BOOL opaque, NSString *geomType, BOOL isMotion, NSUInteger kfCount)
{
    NSUInteger cpFmtSize = rt_attr_format_size(cpFmt);
    NSUInteger cpStride = rawCpStride ? rawCpStride : cpFmtSize;
    NSUInteger radFmtSize = rt_attr_format_size(radFmt);
    NSUInteger radStride = rawRadStride ? rawRadStride : radFmtSize;
    NSUInteger idxElem = (idxType == MTLIndexTypeUInt16) ? 2 : 4;
    NSMutableDictionary *g = [@{
        @"geom_type": geomType,
        @"control_point_count": @(cpCount),
        @"control_point_stride": @(cpStride),
        @"control_point_format": @((NSUInteger)cpFmt),
        @"control_point_buffer_length": @(cpBuf ? cpBuf.length : 0),
        @"radius_format": @((NSUInteger)radFmt),
        @"radius_stride": @(radStride),
        @"radius_buffer_length": @(radBuf ? radBuf.length : 0),
        @"index_type": @((NSUInteger)idxType),
        @"segment_count": @(segCount),
        @"segment_control_point_count": @(segCpCount),
        @"curve_type": @(curveType),
        @"curve_basis": @(curveBasis),
        @"curve_end_caps": @(curveEndCaps),
        @"opaque": @(opaque),
    } mutableCopy];
    BOOL anyPrivate = NO;
    if (cpCount > 0 && cpStride > 0 && cpCount <= (16u * 1024u * 1024u) / cpStride) {
        NSString *cpb64 = snap_rt_buf_b64(cpBuf, cpOff, cpCount * cpStride);
        if (cpb64) g[@"control_point_b64"] = cpb64;
        else anyPrivate = YES;
    } else if (cpCount == 0) {
        g[@"control_point_b64"] = @"";
    }
    if (cpCount > 0 && radStride > 0 && cpCount <= (16u * 1024u * 1024u) / radStride) {
        NSString *rb64 = snap_rt_buf_b64(radBuf, radOff, cpCount * radStride);
        if (rb64) g[@"radius_b64"] = rb64;
        else anyPrivate = YES;
    } else if (cpCount == 0) {
        g[@"radius_b64"] = @"";
    }
    if (segCount > 0 && segCount <= (16u * 1024u * 1024u) / idxElem) {
        NSString *ib64 = snap_rt_buf_b64(idxBuf, idxOff, segCount * idxElem);
        if (ib64) g[@"index_b64"] = ib64;
        else anyPrivate = YES;
    } else if (segCount == 0) {
        g[@"index_b64"] = @"";
    }
    if (anyPrivate) g[@"private_buf"] = @YES;
    if (isMotion) {
        g[@"motion"] = @YES;
        g[@"keyframe_count"] = @(kfCount);
        g[@"captured_keyframe"] = @(0);
    }
    return g;
}

static NSDictionary *capture_accel_desc(id desc) {
    if (!desc) return nil;
    if ([desc isKindOfClass:[MTLPrimitiveAccelerationStructureDescriptor class]]) {
        MTLPrimitiveAccelerationStructureDescriptor *pd = (MTLPrimitiveAccelerationStructureDescriptor *)desc;
        NSMutableArray *geoms = [NSMutableArray array];
        BOOL hasMotion = NO;
        if (@available(macOS 12.0, *)) {
            if (pd.motionKeyframeCount > 1) hasMotion = YES;
        }
        for (MTLAccelerationStructureGeometryDescriptor *gd in pd.geometryDescriptors) {
            NSDictionary *g = nil;
            if ([gd isKindOfClass:[MTLAccelerationStructureTriangleGeometryDescriptor class]]) {
                MTLAccelerationStructureTriangleGeometryDescriptor *tg =
                    (MTLAccelerationStructureTriangleGeometryDescriptor *)gd;
                id<MTLBuffer> xbuf = nil;
                NSUInteger xoff = 0;
                NSInteger xlayout = 0;
                if (@available(macOS 13.0, *)) {
                    xbuf = tg.transformationMatrixBuffer;
                    xoff = tg.transformationMatrixBufferOffset;
                }
                if (@available(macOS 15.0, *)) {
                    xlayout = (NSInteger)tg.transformationMatrixLayout;
                }
                g = capture_triangle_geom(
                    tg.vertexBuffer, tg.vertexBufferOffset, tg.triangleCount,
                    tg.vertexFormat, tg.vertexStride,
                    tg.indexBuffer, tg.indexBufferOffset, tg.indexType,
                    xbuf, xoff, xlayout, tg.opaque, @"triangle", NO, 1);
            } else if ([gd isKindOfClass:[MTLAccelerationStructureBoundingBoxGeometryDescriptor class]]) {
                MTLAccelerationStructureBoundingBoxGeometryDescriptor *bg =
                    (MTLAccelerationStructureBoundingBoxGeometryDescriptor *)gd;
                g = capture_bbox_geom(
                    bg.boundingBoxBuffer, bg.boundingBoxBufferOffset,
                    bg.boundingBoxCount, bg.boundingBoxStride,
                    bg.opaque, @"bounding_box", NO, 1);
            } else {
                if (@available(macOS 12.0, *)) {
                    if ([gd isKindOfClass:[MTLAccelerationStructureMotionTriangleGeometryDescriptor class]]) {
                        hasMotion = YES;
                        MTLAccelerationStructureMotionTriangleGeometryDescriptor *mtg =
                            (MTLAccelerationStructureMotionTriangleGeometryDescriptor *)gd;
                        NSArray<MTLMotionKeyframeData *> *kfs = mtg.vertexBuffers;
                        MTLMotionKeyframeData *kf0 = kfs.count > 0 ? kfs[0] : nil;
                        if (!kf0 && mtg.triangleCount > 0) return @{@"kind": @"unsupported_geom"};
                        id<MTLBuffer> xbuf = nil;
                        NSUInteger xoff = 0;
                        NSInteger xlayout = 0;
                        MTLAttributeFormat vfmt = MTLAttributeFormatFloat3;
                        if (@available(macOS 13.0, *)) {
                            vfmt = mtg.vertexFormat;
                            xbuf = mtg.transformationMatrixBuffer;
                            xoff = mtg.transformationMatrixBufferOffset;
                        }
                        if (@available(macOS 15.0, *)) {
                            xlayout = (NSInteger)mtg.transformationMatrixLayout;
                        }
                        g = capture_triangle_geom(
                            kf0 ? kf0.buffer : nil, kf0 ? kf0.offset : 0, mtg.triangleCount,
                            vfmt, mtg.vertexStride,
                            mtg.indexBuffer, mtg.indexBufferOffset, mtg.indexType,
                            xbuf, xoff, xlayout, mtg.opaque, @"motion_triangle", YES, kfs.count);
                    } else if ([gd isKindOfClass:[MTLAccelerationStructureMotionBoundingBoxGeometryDescriptor class]]) {
                        hasMotion = YES;
                        MTLAccelerationStructureMotionBoundingBoxGeometryDescriptor *mbg =
                            (MTLAccelerationStructureMotionBoundingBoxGeometryDescriptor *)gd;
                        NSArray<MTLMotionKeyframeData *> *kfs = mbg.boundingBoxBuffers;
                        MTLMotionKeyframeData *kf0 = kfs.count > 0 ? kfs[0] : nil;
                        if (!kf0 && mbg.boundingBoxCount > 0) return @{@"kind": @"unsupported_geom"};
                        g = capture_bbox_geom(
                            kf0 ? kf0.buffer : nil, kf0 ? kf0.offset : 0,
                            mbg.boundingBoxCount, mbg.boundingBoxStride,
                            mbg.opaque, @"motion_bounding_box", YES, kfs.count);
                    }
                }
                if (!g) {
                    if (@available(macOS 14.0, *)) {
                        if ([gd isKindOfClass:[MTLAccelerationStructureCurveGeometryDescriptor class]]) {
                            MTLAccelerationStructureCurveGeometryDescriptor *cg =
                                (MTLAccelerationStructureCurveGeometryDescriptor *)gd;
                            g = capture_curve_geom(
                                cg.controlPointBuffer, cg.controlPointBufferOffset,
                                cg.controlPointCount, cg.controlPointFormat, cg.controlPointStride,
                                cg.radiusBuffer, cg.radiusBufferOffset, cg.radiusFormat, cg.radiusStride,
                                cg.indexBuffer, cg.indexBufferOffset, cg.indexType,
                                cg.segmentCount, cg.segmentControlPointCount,
                                (NSInteger)cg.curveType, (NSInteger)cg.curveBasis, (NSInteger)cg.curveEndCaps,
                                cg.opaque, @"curve", NO, 1);
                        } else if ([gd isKindOfClass:[MTLAccelerationStructureMotionCurveGeometryDescriptor class]]) {
                            hasMotion = YES;
                            MTLAccelerationStructureMotionCurveGeometryDescriptor *mcg =
                                (MTLAccelerationStructureMotionCurveGeometryDescriptor *)gd;
                            NSArray<MTLMotionKeyframeData *> *cpKfs = mcg.controlPointBuffers;
                            NSArray<MTLMotionKeyframeData *> *radKfs = mcg.radiusBuffers;
                            MTLMotionKeyframeData *cp0 = cpKfs.count > 0 ? cpKfs[0] : nil;
                            MTLMotionKeyframeData *rad0 = radKfs.count > 0 ? radKfs[0] : nil;
                            g = capture_curve_geom(
                                cp0 ? cp0.buffer : nil, cp0 ? cp0.offset : 0,
                                mcg.controlPointCount, mcg.controlPointFormat, mcg.controlPointStride,
                                rad0 ? rad0.buffer : nil, rad0 ? rad0.offset : 0, mcg.radiusFormat, mcg.radiusStride,
                                mcg.indexBuffer, mcg.indexBufferOffset, mcg.indexType,
                                mcg.segmentCount, mcg.segmentControlPointCount,
                                (NSInteger)mcg.curveType, (NSInteger)mcg.curveBasis, (NSInteger)mcg.curveEndCaps,
                                mcg.opaque, @"motion_curve", YES, cpKfs.count);
                        }
                    }
                }
            }
            if (!g) return @{@"kind": @"unsupported_geom"};
            if (g[@"kind"]) return g; // propagate @"private_buf" or @"unsupported_geom" error sentinel
            [geoms addObject:g];
        }
        NSMutableDictionary *prim = [@{@"kind": @"primitive", @"geometries": geoms} mutableCopy];
        if (hasMotion) {
            prim[@"motion"] = @YES;
            if (@available(macOS 12.0, *)) {
                prim[@"motion_keyframe_count"] = @(pd.motionKeyframeCount);
                prim[@"motion_start_time"] = float_value(pd.motionStartTime);
                prim[@"motion_end_time"] = float_value(pd.motionEndTime);
                prim[@"motion_start_border_mode"] = @((NSUInteger)pd.motionStartBorderMode);
                prim[@"motion_end_border_mode"] = @((NSUInteger)pd.motionEndBorderMode);
            }
        }
        return prim;
    }
    if ([desc isKindOfClass:[MTLInstanceAccelerationStructureDescriptor class]]) {
        MTLInstanceAccelerationStructureDescriptor *idsc = (MTLInstanceAccelerationStructureDescriptor *)desc;
        NSUInteger ic = idsc.instanceCount;
        NSUInteger itype = 0;
        if (@available(macOS 12.0, *)) itype = (NSUInteger)idsc.instanceDescriptorType;
        NSUInteger defStride = 0;
        if (itype == 0) defStride = sizeof(MTLAccelerationStructureInstanceDescriptor);
        else if (itype == 1) defStride = 68; // sizeof(MTLAccelerationStructureUserIDInstanceDescriptor)
        else if (itype == 2) defStride = 44; // sizeof(MTLAccelerationStructureMotionInstanceDescriptor)
        else return @{@"kind": @"unsupported_instance_type"};
        NSUInteger stride = idsc.instanceDescriptorStride ? idsc.instanceDescriptorStride : defStride;
        if (stride < defStride) return @{@"kind": @"unsupported_instance_type"};
        if (ic > (16u * 1024u * 1024u) / stride) return @{@"kind": @"private_buf"};
        NSString *instb64 = ic > 0 ? snap_rt_buf_b64(idsc.instanceDescriptorBuffer,
                                                     idsc.instanceDescriptorBufferOffset, ic * stride) : @"";
        if (!instb64 && ic > 0) return @{@"kind": @"private_buf"};
        NSMutableArray *blases = [NSMutableArray array];
        LOCK;
        for (id child in idsc.instancedAccelerationStructures) {
            NSDictionary *cd = objc_getAssociatedObject(child, kAccelDesc);
            [blases addObject:cd ?: @{@"kind": @"unknown"}];
        }
        UNLOCK;
        NSMutableDictionary *out = [@{
            @"kind": @"instance",
            @"instance_count": @(ic),
            @"instance_stride": @(stride),
            @"instance_type": @(itype),
            @"instances_b64": instb64 ?: @"",
            @"blases": blases,
        } mutableCopy];
        if (@available(macOS 15.0, *)) {
            if (idsc.instanceTransformationMatrixLayout != MTLMatrixLayoutColumnMajor) {
                out[@"matrix_layout"] = @((NSInteger)idsc.instanceTransformationMatrixLayout);
            }
        }
        if (itype == 2) {
            out[@"motion"] = @YES;
            if (@available(macOS 12.0, *)) {
                NSUInteger mtCount = idsc.motionTransformCount;
                NSUInteger mtType = 0;
                NSUInteger mtStride = sizeof(MTLPackedFloat4x3);
                if (@available(macOS 15.0, *)) {
                    mtType = (NSUInteger)idsc.motionTransformType;
                    NSUInteger elemSz = (mtType == MTLTransformTypeComponent)
                        ? sizeof(MTLComponentTransform) : sizeof(MTLPackedFloat4x3);
                    mtStride = idsc.motionTransformStride ? idsc.motionTransformStride : elemSz;
                }
                if (mtCount > 0 && (mtStride == 0 || mtCount > (16u * 1024u * 1024u) / mtStride)) {
                    return @{@"kind": @"private_buf"};
                }
                NSString *mtb64 = mtCount > 0 ? snap_rt_buf_b64(
                    idsc.motionTransformBuffer, idsc.motionTransformBufferOffset, mtCount * mtStride) : @"";
                if (!mtb64 && mtCount > 0) return @{@"kind": @"private_buf"};
                out[@"motion_transform_count"] = @(mtCount);
                out[@"motion_transform_stride"] = @(mtStride);
                out[@"motion_transform_type"] = @(mtType);
                out[@"motion_transforms_b64"] = mtb64 ?: @"";
            }
        }
        return out;
    }
#if defined(__MAC_26_0) && !defined(AIRLEAN_DISABLE_MTL4)
    if (@available(macOS 26.0, *)) {
        if ([desc isKindOfClass:[MTL4PrimitiveAccelerationStructureDescriptor class]]) {
            MTL4PrimitiveAccelerationStructureDescriptor *pd = (MTL4PrimitiveAccelerationStructureDescriptor *)desc;
            NSMutableArray *geoms = [NSMutableArray array];
            for (MTL4AccelerationStructureGeometryDescriptor *gd in pd.geometryDescriptors) {
                if (![gd isKindOfClass:[MTL4AccelerationStructureTriangleGeometryDescriptor class]]) {
                    return @{@"kind": @"unsupported_geom"};
                }
                MTL4AccelerationStructureTriangleGeometryDescriptor *tg =
                    (MTL4AccelerationStructureTriangleGeometryDescriptor *)gd;
                NSUInteger triCount = tg.triangleCount;
                MTLAttributeFormat vfmt = tg.vertexFormat;
                NSUInteger vfmtSize = rt_attr_format_size(vfmt);
                NSUInteger stride = tg.vertexStride ? tg.vertexStride : vfmtSize;
                if (stride == 0 || vfmtSize == 0) return @{@"kind": @"unsupported_geom"};
                MTL4BufferRange vr = tg.vertexBuffer;
                MTL4BufferRange ir = tg.indexBuffer;
                MTL4BufferRange xr = tg.transformationMatrixBuffer;
                uint64_t vbase = 0, ibase = 0, xbase = 0;
                id<MTLBuffer> vbuf = vr.bufferAddress ? lookup_gpu_address(vr.bufferAddress, &vbase) : nil;
                id<MTLBuffer> ibuf = ir.bufferAddress ? lookup_gpu_address(ir.bufferAddress, &ibase) : nil;
                NSString *ib64 = nil;
                NSUInteger vBytes = 0;
                if (ir.bufferAddress) {
                    if (!ibuf) return @{@"kind": @"private_buf"};
                    NSUInteger idxElem = (tg.indexType == MTLIndexTypeUInt16) ? 2 : 4;
                    if (triCount > (16u * 1024u * 1024u) / (3u * idxElem)) return @{@"kind": @"private_buf"};
                    NSUInteger iBytes = triCount * 3 * idxElem;
                    ib64 = triCount > 0 ? snap_rt_buf_b64(ibuf, (NSUInteger)(ir.bufferAddress - ibase), iBytes) : @"";
                    if (!ib64 && triCount > 0) return @{@"kind": @"private_buf"};
                    vBytes = (vr.length != UINT64_MAX && vr.length > 0) ? (NSUInteger)vr.length : 0;
                } else {
                    if (stride > (16u * 1024u * 1024u) / 3u || triCount > (16u * 1024u * 1024u) / (3u * stride))
                        return @{@"kind": @"private_buf"};
                    vBytes = triCount * 3 * stride;
                }
                NSString *vb64 = triCount > 0
                    ? (vbuf ? snap_rt_buf_b64(vbuf, (NSUInteger)(vr.bufferAddress - vbase), vBytes) : nil)
                    : @"";
                if (!vb64 && triCount > 0) return @{@"kind": @"private_buf"};
                NSMutableDictionary *g = [@{
                    @"triangle_count": @(triCount),
                    @"vertex_stride": @(stride),
                    @"vertex_format": @((NSUInteger)vfmt),
                    @"vertex_b64": vb64 ?: @"",
                    @"opaque": @(tg.opaque),
                } mutableCopy];
                if (ir.bufferAddress) {
                    g[@"index_type"] = @((NSUInteger)tg.indexType);
                    g[@"index_b64"] = ib64 ?: @"";
                }
                if (xr.bufferAddress) {
                    if (tg.transformationMatrixLayout != MTLMatrixLayoutColumnMajor) {
                        return @{@"kind": @"unsupported_geom"};
                    }
                    id<MTLBuffer> xbuf = lookup_gpu_address(xr.bufferAddress, &xbase);
                    NSString *xb64 = xbuf ? snap_rt_buf_b64(xbuf, (NSUInteger)(xr.bufferAddress - xbase), 48) : nil;
                    if (!xb64) return @{@"kind": @"private_buf"};
                    g[@"transform_b64"] = xb64;
                }
                [geoms addObject:g];
            }
            return @{@"kind": @"primitive", @"geometries": geoms};
        }
    }
#endif
    return @{@"kind": @"unsupported_desc"};
}

MTLREC_INTERNAL void record_accel_build(id accel, id desc) {
    if (!accel || !desc) return;
    register_rid_kind(accel, RID_ACCEL);
    NSDictionary *d = capture_accel_desc(desc);
    if (!d) return;
    LOCK;
    objc_setAssociatedObject(accel, kAccelDesc, d, OBJC_ASSOCIATION_RETAIN);
    UNLOCK;
}

@implementation RecAccelEnc
@end

static const void *kAccelEnc = &kAccelEnc;

MTLREC_INTERNAL void accel_encoder_created(id enc, id cb) {
    if (!enc) return;
    RecCB *s = cb_state(cb);
    RecAccelEnc *ae = [RecAccelEnc new];
    ae->cbid = s ? s->cbid : 0;
    LOCK;
    ae->eid = ++g_objid;
    UNLOCK;
    objc_setAssociatedObject(enc, kAccelEnc, ae, OBJC_ASSOCIATION_RETAIN);
    hook_accel_encoder_class(object_getClass(enc));
}

MTLREC_INTERNAL BOOL is_res_untracked(id res) {
    if (!res) return NO;
    @try {
        if (![res respondsToSelector:@selector(hazardTrackingMode)]) return NO;
        MTLHazardTrackingMode hz = [(id<MTLResource>)res hazardTrackingMode];
        return (hz == MTLHazardTrackingModeUntracked) ||
               (hz == MTLHazardTrackingModeDefault &&
                [res respondsToSelector:@selector(heap)] &&
                [(id<MTLResource>)res heap] != nil);
    } @catch (NSException *ex) {
        return NO;
    }
}

MTLREC_INTERNAL void emit_accel_op_ex(long cbid, long eid, NSString *op, id dst, id src, id desc,
                                      id scratch, NSUInteger off, NSUInteger explicitScratchLen) {
    if (!g_events_on) return;
    NSMutableArray *refUids = [NSMutableArray array];
    NSUInteger scratchLen = explicitScratchLen;
    @try {
        if (desc && [desc isKindOfClass:[MTLInstanceAccelerationStructureDescriptor class]]) {
            NSArray *insts = ((MTLInstanceAccelerationStructureDescriptor *)desc).instancedAccelerationStructures;
            for (id a in insts) {
                if (a) [refUids addObject:@(obj_uid(a))];
            }
        }
    } @catch (NSException *ex) {}
    if (scratchLen == 0) {
        BOOL prevOurs = t_ours;
        @try {
            id<MTLDevice> dev = (dst && [dst respondsToSelector:@selector(device)])
                ? [(id<MTLResource>)dst device]
                : ((scratch && [scratch respondsToSelector:@selector(device)])
                   ? [(id<MTLResource>)scratch device] : nil);
            if (scratch && dev && desc && [desc isKindOfClass:[MTLAccelerationStructureDescriptor class]] &&
                [dev respondsToSelector:@selector(accelerationStructureSizesWithDescriptor:)]) {
                t_ours = YES;
                MTLAccelerationStructureSizes sz =
                    [dev accelerationStructureSizesWithDescriptor:(MTLAccelerationStructureDescriptor *)desc];
                t_ours = prevOurs;
                if ([op isEqualToString:@"build"]) scratchLen = sz.buildScratchBufferSize;
                else if ([op isEqualToString:@"refit"]) scratchLen = sz.refitScratchBufferSize;
                else scratchLen = 0;
            }
        } @catch (NSException *ex) {
            scratchLen = 0;
        } @finally {
            t_ours = prevOurs;
        }
    }
    if (scratchLen > 0 && scratch && [scratch respondsToSelector:@selector(length)]) {
        NSUInteger slen = [(id<MTLBuffer>)scratch length];
        NSUInteger avail = (slen > off) ? (slen - off) : 0;
        if (scratchLen > avail) scratchLen = avail;
    }
    BOOL accelUntracked = is_res_untracked(dst);
    BOOL scratchUntracked = is_res_untracked(scratch);
    long scratchUid = 0;
    if (scratch) {
        if ([scratch conformsToProtocol:@protocol(MTLBuffer)]) {
            register_buffer((id<MTLBuffer>)scratch);
            RecBufTag *buf_tag = objc_getAssociatedObject(scratch, kTag);
            scratchUid = buf_tag ? buf_tag->uid : obj_uid(scratch);
        } else {
            scratchUid = obj_uid(scratch);
        }
    }
    emit(@{
        @"ev": @"accel_op",
        @"cb": @(cbid),
        @"enc": @(eid),
        @"op": op,
        @"accel_uid": @(dst ? obj_uid(dst) : 0),
        @"src_uid": @(src ? obj_uid(src) : 0),
        @"scratch_uid": @(scratchUid),
        @"scratch_off": @(off),
        @"scratch_len": @(scratchLen),
        @"ref_uids": refUids,
        @"accel_untracked": @(accelUntracked),
        @"scratch_untracked": @(scratchUntracked),
    });
}

static void emit_accel_op(id enc, NSString *op, id dst, id src, id desc, id scratch, NSUInteger off) {
    if (!g_events_on) return;
    RecAccelEnc *ae = enc ? objc_getAssociatedObject(enc, kAccelEnc) : nil;
    emit_accel_op_ex(ae ? ae->cbid : 0, ae ? ae->eid : 0, op, dst, src, desc, scratch, off, 0);
}

MTLREC_INTERNAL void hook_accel_encoder_class(Class c) {
    CLAIM_GUARD(@"accel_enc", c);
    HOOK(c, "buildAccelerationStructure:descriptor:scratchBuffer:scratchBufferOffset:",
         ^void(id self, id accel, id desc, id scratch, NSUInteger off) {
        ENTER(_n);
        if (outer) {
            record_accel_build(accel, desc);
            if (g_events_on) emit_accel_op(self, @"build", accel, nil, desc, scratch, off);
        }
        ((void (*)(id, SEL, id, id, id, NSUInteger))_o)(self, _s, accel, desc, scratch, off);
        LEAVE;
    });
    HOOK(c, "refitAccelerationStructure:descriptor:destination:scratchBuffer:scratchBufferOffset:",
         ^void(id self, id src, id desc, id dst, id scratch, NSUInteger off) {
        ENTER(_n);
        if (outer) {
            record_accel_build(dst ?: src, desc);
            if (g_events_on) emit_accel_op(self, @"refit", dst ?: src, src, desc, scratch, off);
        }
        ((void (*)(id, SEL, id, id, id, id, NSUInteger))_o)(self, _s, src, desc, dst, scratch, off);
        LEAVE;
    });
    HOOK(c, "refitAccelerationStructure:descriptor:destination:scratchBuffer:scratchBufferOffset:options:",
         ^void(id self, id src, id desc, id dst, id scratch, NSUInteger off, NSUInteger opts) {
        ENTER(_n);
        if (outer) {
            record_accel_build(dst ?: src, desc);
            if (g_events_on) emit_accel_op(self, @"refit", dst ?: src, src, desc, scratch, off);
        }
        ((void (*)(id, SEL, id, id, id, id, NSUInteger, NSUInteger))_o)(self, _s, src, desc, dst, scratch, off, opts);
        LEAVE;
    });
    static const char *const copySels[] = {
        "copyAccelerationStructure:toAccelerationStructure:",
        "copyAndCompactAccelerationStructure:toAccelerationStructure:",
    };
    static const char *const copyOps[] = {"copy", "compact"};
    for (size_t i = 0; i < 2; i++) {
        NSString *op = [NSString stringWithUTF8String:copyOps[i]];
        HOOK(c, copySels[i], ^void(id self, id src, id dst) {
            ENTER(_n);
            if (outer) {
                if (src && dst) {
                    register_rid_kind(src, RID_ACCEL);
                    register_rid_kind(dst, RID_ACCEL);
                    LOCK; objc_setAssociatedObject(dst, kAccelDesc, objc_getAssociatedObject(src, kAccelDesc), OBJC_ASSOCIATION_RETAIN); UNLOCK;
                }
                if (g_events_on) emit_accel_op(self, op, dst, src, nil, nil, 0);
            }
            ((void (*)(id, SEL, id, id))_o)(self, _s, src, dst);
            LEAVE;
        });
    }
    HOOK(c, "updateFence:", ^void(id self, id f) {
        ENTER(_n);
        if (outer && g_events_on && f) {
            RecAccelEnc *ae = objc_getAssociatedObject(self, kAccelEnc);
            long cbid = ae ? ae->cbid : 0;
            long eid = ae ? ae->eid : 0;
            emit(@{@"ev": @"fence_update", @"cb": @(cbid), @"enc": @(eid), @"fence": @(obj_uid(f))});
        }
        ((void (*)(id, SEL, id))_o)(self, _s, f);
        LEAVE;
    });
    HOOK(c, "waitForFence:", ^void(id self, id f) {
        ENTER(_n);
        if (outer && g_events_on && f) {
            RecAccelEnc *ae = objc_getAssociatedObject(self, kAccelEnc);
            long cbid = ae ? ae->cbid : 0;
            long eid = ae ? ae->eid : 0;
            emit(@{@"ev": @"fence_wait", @"cb": @(cbid), @"enc": @(eid), @"fence": @(obj_uid(f))});
        }
        ((void (*)(id, SEL, id))_o)(self, _s, f);
        LEAVE;
    });
}

MTLREC_INTERNAL void rt_bind_accel(id enc, id obj, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e || idx >= MAXB) return;
    e->bufs[idx] = nil; e->buf_uids[idx] = 0; e->bytes[idx] = nil; e->nilset[idx] = NO;
    vft_unbind(e, idx);
    [e->rtIftSlots removeIndex:idx];
    [e->rtIftObjs removeObjectForKey:@(idx)];
    e->rtIft = (e->rtIftSlots.count > 0);
    if (obj) {
        uint64_t auid = (uint64_t)obj_uid(obj);
        BOOL auntracked = is_res_untracked(obj);
        if (!e->rtSlots) e->rtSlots = [NSMutableIndexSet indexSet];
        [e->rtSlots addIndex:idx];
        LOCK;
        e->accelUids[idx] = auid;
        e->accelUntracked[idx] = auntracked;
        NSDictionary *cd = objc_getAssociatedObject(obj, kAccelDesc);
        UNLOCK;
        if (cd) {
            if (!e->rtAccels) e->rtAccels = [NSMutableDictionary dictionary];
            e->rtAccels[@(idx)] = cd;
        } else {
            [e->rtAccels removeObjectForKey:@(idx)];
        }
    } else {
        LOCK;
        e->accelUids[idx] = 0;
        e->accelUntracked[idx] = NO;
        UNLOCK;
        [e->rtSlots removeIndex:idx];
        [e->rtAccels removeObjectForKey:@(idx)];
    }
}

MTLREC_INTERNAL void rt_bind(id enc, id obj, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e || idx >= MAXB) return;
    e->bufs[idx] = nil; e->buf_uids[idx] = 0; e->bytes[idx] = nil; e->nilset[idx] = NO;
    vft_unbind(e, idx);
    [e->rtAccels removeObjectForKey:@(idx)];
    LOCK;
    e->accelUids[idx] = 0;
    e->accelUntracked[idx] = NO;
    UNLOCK;
    if (obj) {
        if (!e->rtSlots) e->rtSlots = [NSMutableIndexSet indexSet];
        [e->rtSlots addIndex:idx];
        if (!e->rtIftSlots) e->rtIftSlots = [NSMutableIndexSet indexSet];
        [e->rtIftSlots addIndex:idx];
        if (!e->rtIftObjs) e->rtIftObjs = [NSMapTable strongToWeakObjectsMapTable];
        [e->rtIftObjs setObject:obj forKey:@(idx)];
        e->rtIft = YES;
    } else {
        [e->rtSlots removeIndex:idx];
        [e->rtIftSlots removeIndex:idx];
        [e->rtIftObjs removeObjectForKey:@(idx)];
        e->rtIft = (e->rtIftSlots.count > 0);
    }
}

MTLREC_INTERNAL NSArray *size3(MTLSize s) { return @[@(s.width), @(s.height), @(s.depth)]; }

// --------------------------------------------------------------------------- buffer registry
// gpuAddress -> live MTLBuffer, so that 8-byte GPU pointers passed by value (setBytes blobs,
// small argument buffers) can be mapped back to the buffer they point into.  A tag object
// associated with each buffer removes its entry when the buffer is deallocated. The entry holds
// the buffer weakly: a lookup on another thread never revives a buffer being deallocated.
@implementation RecBufRef
@end
MTLREC_INTERNAL BufRegEntry *g_bufreg = NULL;
MTLREC_INTERNAL size_t g_bufreg_n = 0;
MTLREC_INTERNAL size_t g_bufreg_cap = 0;
MTLREC_INTERNAL size_t g_bufreg_dead = 0;
MTLREC_INTERNAL BOOL g_bufreg_dirty = NO;
MTLREC_INTERNAL _Atomic uint64_t g_va_lo = 0;
MTLREC_INTERNAL _Atomic uint64_t g_va_hi = 0;
MTLREC_INTERNAL NSMutableDictionary *g_extents;
MTLREC_INTERNAL NSMutableDictionary *g_ranges;
MTLREC_INTERNAL _Atomic size_t g_extents_count;
MTLREC_INTERNAL _Atomic size_t g_ranges_count;
static void bufreg_compact_dead(void);
@implementation RecBufTag
- (void)dealloc {
    if (uid > 0) guard_invalidate_uid((uint64_t)uid);
    buffer_released(uid, ptr, @"free");   // inside the buffer's dealloc: the exact moment
    LOCK;
    if (ptr) {
        NSNumber *k = @((uintptr_t)ptr);
        NSArray *ex = g_extents[k];
        if (ex && (ex.count < 3 || [ex[2] longValue] == 0 || [ex[2] longValue] == uid)) {
            [g_extents removeObjectForKey:k];
            atomic_store_explicit(&g_extents_count, g_extents.count, memory_order_release);
        }
        NSMutableArray *rs = g_ranges[k];
        if (rs) {
            for (NSInteger ri = (NSInteger)rs.count - 1; ri >= 0; ri--) {
                NSArray *ent = rs[(NSUInteger)ri];
                if (ent.count < 3 || [ent[2] longValue] == 0 || [ent[2] longValue] == uid) [rs removeObjectAtIndex:(NSUInteger)ri];
            }
            if (!rs.count) [g_ranges removeObjectForKey:k];
            atomic_store_explicit(&g_ranges_count, g_ranges.count, memory_order_release);
        }
    }
    if (ref && !ref->dead) {
        ref->dead = YES;
        g_bufreg_dead++;
        if (g_bufreg_dead * 2 >= g_bufreg_n && g_bufreg_n >= 64) bufreg_compact_dead();
    }
    UNLOCK;
}
@end
// Called under LOCK: look up the live buffer metadata for a raw MTLBuffer pointer without
// dereferencing it, so stale extent/range entries cannot survive buffer address reuse.
MTLREC_INTERNAL long bufreg_live_meta_locked(unsigned long long buf, uint64_t *outAddr, NSUInteger *outLen) {
    const void *p = (const void *)(uintptr_t)buf;
    long bestUid = 0;
    uint64_t bestAddr = 0;
    NSUInteger bestLen = 0;
    for (size_t i = 0; i < g_bufreg_n; i++) {
        BufRegEntry *e = &g_bufreg[i];
        if (e->ptr != p) continue;
        RecBufRef *r = (__bridge RecBufRef *)e->ref;
        if (r && !r->dead && r->buf != nil && e->uid > bestUid) {
            bestUid = e->uid;
            bestAddr = e->addr;
            bestLen = r->len;
        }
    }
    if (outAddr) *outAddr = bestAddr;
    if (outLen) *outLen = bestLen;
    return bestUid;
}
MTLREC_INTERNAL const void *kTag = &kTag;
MTLREC_INTERNAL BOOL extent_matches_buf_locked(id<MTLBuffer> b, NSArray *entry, NSUInteger uidIdx) {
    if (!entry || entry.count < uidIdx + 3) return YES;
    long uid = [entry[uidIdx] longValue];
    if (!uid) return YES;
    RecBufTag *t = objc_getAssociatedObject(b, kTag);
    if (!t || t->uid != uid) return NO;
    uint64_t addr = [entry[uidIdx + 1] unsignedLongLongValue];
    NSUInteger len = (NSUInteger)[entry[uidIdx + 2] unsignedLongLongValue];
    return (!addr || t->addr == addr) && (!len || b.length == len);
}
static int bufreg_cmp(const void *a, const void *b) {
    const BufRegEntry *x = (const BufRegEntry *)a, *y = (const BufRegEntry *)b;
    if (x->addr != y->addr) return x->addr < y->addr ? -1 : 1;
    if (x->end != y->end) return x->end > y->end ? -1 : 1;
    if (x->uid != y->uid) return x->uid > y->uid ? -1 : 1;
    if (x->ptr != y->ptr) return x->ptr < y->ptr ? -1 : 1;
    return 0;
}
static uint64_t bufreg_build_tree(size_t lo, size_t hi) {
    size_t m = lo + (hi - lo) / 2;
    uint64_t mx = g_bufreg[m].end;
    if (m > lo) {
        uint64_t lm = bufreg_build_tree(lo, m - 1);
        if (lm > mx) mx = lm;
    }
    if (m < hi) {
        uint64_t rm = bufreg_build_tree(m + 1, hi);
        if (rm > mx) mx = rm;
    }
    g_bufreg[m].sub_max_end = mx;
    return mx;
}
// Called under LOCK: release dead RecBufRef entries in place and tighten VA bounds.
static void bufreg_compact_dead(void) {
    size_t w = 0;
    uint64_t lo = 0, hi = 0;
    for (size_t i = 0; i < g_bufreg_n; i++) {
        RecBufRef *r = (__bridge RecBufRef *)g_bufreg[i].ref;
        if (!r || r->dead) {
            if (g_bufreg[i].ref) CFRelease(g_bufreg[i].ref);
            continue;
        }
        if (w != i) g_bufreg[w] = g_bufreg[i];
        if (!lo || g_bufreg[w].addr < lo) lo = g_bufreg[w].addr;
        if (g_bufreg[w].end > hi) hi = g_bufreg[w].end;
        w++;
    }
    g_bufreg_n = w;
    g_bufreg_dead = 0;
    g_bufreg_dirty = YES;
    atomic_store_explicit(&g_va_lo, lo, memory_order_release);
    atomic_store_explicit(&g_va_hi, hi, memory_order_release);
}
// Called under LOCK: compact dead entries, sort by addr, and build augmented max-end tree.
static void bufreg_rebuild(void) {
    bufreg_compact_dead();
    if (g_bufreg_n > 1) qsort(g_bufreg, g_bufreg_n, sizeof(BufRegEntry), bufreg_cmp);
    if (g_bufreg_n > 0) bufreg_build_tree(0, g_bufreg_n - 1);
    g_bufreg_dirty = NO;
}
// Called under LOCK: append a live buffer interval and mark the tree dirty.
static void bufreg_add(uint64_t addr, NSUInteger len, long uid, const void *ptr, RecBufRef *r) {
    if (g_bufreg_dead > 0 && (g_bufreg_n == g_bufreg_cap || (g_bufreg_dead * 2 >= g_bufreg_n && g_bufreg_n >= 64))) {
        bufreg_compact_dead();
    }
    if (g_bufreg_n == g_bufreg_cap) {
        size_t ncap = g_bufreg_cap ? g_bufreg_cap * 2 : 64;
        BufRegEntry *nb = (BufRegEntry *)realloc(g_bufreg, ncap * sizeof(BufRegEntry));
        if (!nb) return;
        g_bufreg = nb;
        g_bufreg_cap = ncap;
    }
    uint64_t end = (len <= UINT64_MAX - addr) ? (addr + (uint64_t)len) : UINT64_MAX;
    g_bufreg[g_bufreg_n++] = (BufRegEntry){
        .addr = addr, .end = end, .sub_max_end = end, .uid = uid, .ptr = ptr,
        .ref = (__bridge_retained void *)r,
    };
    g_bufreg_dirty = YES;
    uint64_t lo = atomic_load_explicit(&g_va_lo, memory_order_relaxed);
    uint64_t hi = atomic_load_explicit(&g_va_hi, memory_order_relaxed);
    if (!lo || addr < lo) atomic_store_explicit(&g_va_lo, addr, memory_order_release);
    if (end > hi) atomic_store_explicit(&g_va_hi, end, memory_order_release);
}
static void bufreg_query_rec(size_t lo, size_t hi, uint64_t v,
                             NSMutableArray *outBufs, uint64_t *outBases, long *outUids,
                             size_t *outCount, size_t maxOut) {
    if (*outCount >= maxOut) return;
    size_t m = lo + (hi - lo) / 2;
    if (g_bufreg[m].sub_max_end <= v) return;
    if (m > lo) bufreg_query_rec(lo, m - 1, v, outBufs, outBases, outUids, outCount, maxOut);
    if (*outCount < maxOut && g_bufreg[m].addr <= v && v < g_bufreg[m].end) {
        RecBufRef *r = (__bridge RecBufRef *)g_bufreg[m].ref;
        if (r && !r->dead) {
            id<MTLBuffer> b = r->buf;
            if (b) {
                [outBufs addObject:b];
                if (outBases) outBases[*outCount] = g_bufreg[m].addr;
                if (outUids) outUids[*outCount] = g_bufreg[m].uid;
                (*outCount)++;
            }
        }
    }
    if (*outCount < maxOut && m < hi && g_bufreg[m].addr <= v) {
        bufreg_query_rec(m + 1, hi, v, outBufs, outBases, outUids, outCount, maxOut);
    }
}
MTLREC_INTERNAL BOOL guard_buf_info(id buf, uint64_t *outUid) {
    RecBufTag *tag = objc_getAssociatedObject(buf, kTag);
    if (!tag) return NO;
    uintptr_t p = (uintptr_t)[(id<MTLBuffer>)buf contents];
    size_t len = (size_t)[(id<MTLBuffer>)buf length];
    if (!p || !len) return NO;
    if (atomic_load_explicit(&tag->nocopy, memory_order_acquire) &&
        (((p & (g_pagesize - 1)) != 0) || ((len & (g_pagesize - 1)) != 0))) return NO;
    if (outUid) *outUid = (uint64_t)tag->uid;
    return YES;
}
MTLREC_INTERNAL void register_buffer_ex(id<MTLBuffer> b, BOOL nocopy) {
    if (!b) return;
    long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
    RecBufTag *t = objc_getAssociatedObject(b, kTag);
    if (t && nocopy) atomic_store_explicit(&t->nocopy, YES, memory_order_release);
    if (t && atomic_load_explicit(&t->gen, memory_order_acquire) == gen) return;   // registered, and its "buffer" event is in this file
    if (!t) {
        uint64_t addr = 0;
        @try { addr = b.gpuAddress; } @catch (NSException *e) { return; }
        if (!addr) return;
        NSUInteger len = b.length;
        LOCK;
        t = objc_getAssociatedObject(b, kTag);  // another thread may have registered it meanwhile
        BOOL fresh = !t;
        if (fresh) {
            t = [RecBufTag new];
            t->addr = addr; t->ptr = (__bridge const void *)b; t->uid = ++g_objid;
            atomic_init(&t->gen, -1);
            atomic_init(&t->nocopy, nocopy);
            RecBufRef *r = [RecBufRef new];
            r->buf = b; r->ptr = t->ptr; r->len = len; r->uid = t->uid; r->dead = NO;
            t->ref = r;
            objc_setAssociatedObject(b, kTag, t, OBJC_ASSOCIATION_RETAIN);
            bufreg_add(addr, len, t->uid, t->ptr, r);
        } else if (nocopy) {
            atomic_store_explicit(&t->nocopy, YES, memory_order_release);
        }
        UNLOCK;
        if (fresh) hook_buffer_class(object_getClass(b));
    }
    gen = atomic_load_explicit(&g_gen, memory_order_acquire);
    long cur = atomic_load_explicit(&t->gen, memory_order_acquire);
    while (cur < gen) {
        if (atomic_compare_exchange_weak_explicit(&t->gen, &cur, gen,
                                                  memory_order_acq_rel, memory_order_acquire)) {
            if (g_events_on) {
                // hazardTrackingMode of a heap-allocated buffer is its heap's mode
                NSInteger hz = 0, sm = 0;
                id<MTLHeap> h = nil;
                NSUInteger hoff = 0;
                BOOL alias = NO;
                NSInteger htype = 0;
                @try {
                    hz = (NSInteger)b.hazardTrackingMode;
                    sm = (NSInteger)b.storageMode;
                    h = b.heap;
                    if (h) {
                        hoff = b.heapOffset;
                        alias = b.isAliasable;
                        htype = (NSInteger)h.type;
                    }
                } @catch (NSException *e) {}
                BOOL heap = (h != nil);
                NSMutableDictionary *ev = [@{
                    @"ev": @"buffer", @"buf": buf_id(b), @"uid": @(t->uid), @"len": @(b.length),
                    @"gpu_addr": @(t->addr), @"storage": @(sm), @"heap": @(heap), @"hazard_raw": @(hz),
                    // Default (0) means tracked for a buffer and untracked for a heap's resources
                    @"hazard": (hz == MTLHazardTrackingModeUntracked ||
                                (hz == MTLHazardTrackingModeDefault && heap)) ? @"untracked" : @"tracked"
                } mutableCopy];
                if (h) {
                    ev[@"heap_uid"] = @(obj_uid(h));
                    ev[@"heap_type"] = @(htype);
                    ev[@"heap_offset"] = @(hoff);
                    ev[@"aliasable"] = @(alias);
                }
                emit(ev);
            }
            return;
        }
    }
}
MTLREC_INTERNAL void register_buffer(id<MTLBuffer> b) { register_buffer_ex(b, NO); }
MTLREC_INTERNAL uint64_t buf_pend_key_existing(id buf) {
    if (!buf) return 0;
    RecBufTag *t = objc_getAssociatedObject(buf, kTag);
    if (t && t->uid > 0) return (uint64_t)t->uid;
    NSNumber *n = objc_getAssociatedObject(buf, kObjId);
    if (n && n.longValue > 0) return (uint64_t)n.longValue;
    return 0;
}
MTLREC_INTERNAL uint64_t buf_pend_key(id buf) {
    if (!buf) return 0;
    if ([buf conformsToProtocol:@protocol(MTLBuffer)]) {
        RecBufTag *t = objc_getAssociatedObject(buf, kTag);
        if (!t) {
            register_buffer(buf);
            t = objc_getAssociatedObject(buf, kTag);
        }
        if (t && t->uid > 0) return (uint64_t)t->uid;
    }
    long u = obj_uid(buf);
    return u > 0 ? (uint64_t)u : (PEND_RAW_BIT | (uint64_t)(uintptr_t)(__bridge void *)buf);
}
// Metal API lifetime: a buffer was freed (how "free"), marked aliasable ("aliasable"), or made
// purgeable ("volatile", "empty") while command buffers that use it (bound, blitted, made
// resident) had not completed. Writes a "release" event {uid, how, pending: [[cb, live status,
// committed]]} naming them, with each one's status read now; none when no such command buffer exists.
MTLREC_INTERNAL BOOL mtl4_cb_completed(RecCB *s) {
    if (!s) return NO;
    if (atomic_load(&s->finished) || atomic_load_explicit(&s->hostSaw, memory_order_acquire)) return YES;
    LOCK; id<MTLSharedEvent> ev = s->doneEv; uint64_t val = s->doneVal; UNLOCK;
    if (!ev || !val) return NO;
    BOOL prev_ours = t_ours, done = NO; t_depth++; t_ours = YES;
    @try { done = ([ev signaledValue] >= val); } @catch (NSException *ex) {}
    t_ours = prev_ours; t_depth--;
    return done;
}
MTLREC_INTERNAL void mtl4_unprotect_completed(void) {
    if (!g_guard || !g_live_cbs) return;
    LOCK; NSArray *live = g_live_cbs.allObjects; UNLOCK;
    for (RecCB *s in live)
        if (s->isMtl4 && atomic_load(&s->committed) && mtl4_cb_completed(s))
            guard_unprotect_cb(s->cbid, (int)MTLCommandBufferStatusCompleted);
}
MTLREC_INTERNAL void buffer_released(long uid, const void *ptr, NSString *how) {
    (void)ptr;
    if (!g_events_on || !g_live_cbs) return;
    NSNumber *ukey = @(uid);
    NSMutableArray *pending = [NSMutableArray array];
    t_depth++;                            // our status reads are not the program's
    LOCK;
    NSArray *live = g_live_cbs.allObjects;
    UNLOCK;
    for (RecCB *s in live) {
        LOCK;
        BOOL uses = !s->released && [s->touchedUids containsObject:ukey];
        BOOL committed = s->committed;
        UNLOCK;
        if (!uses) continue;
        NSInteger st;
        if (s->isMtl4) {
            st = mtl4_cb_completed(s) ? (NSInteger)MTLCommandBufferStatusCompleted
                                      : (committed ? (NSInteger)MTLCommandBufferStatusCommitted
                                                   : (NSInteger)MTLCommandBufferStatusNotEnqueued);
        } else if (s->isIO) {
            id cb = s->obj;
            if (atomic_load(&s->finished)) {
                st = (NSInteger)MTLCommandBufferStatusCompleted;
            } else if (cb && [cb respondsToSelector:@selector(status)]) {
                NSInteger ios = (NSInteger)[(id<MTLIOCommandBuffer>)cb status];
                st = (ios == MTLIOStatusComplete || ios == MTLIOStatusCancelled)
                    ? (NSInteger)MTLCommandBufferStatusCompleted
                    : (ios == MTLIOStatusError ? (NSInteger)MTLCommandBufferStatusError
                                               : (committed ? (NSInteger)MTLCommandBufferStatusCommitted
                                                            : (NSInteger)MTLCommandBufferStatusNotEnqueued));
            } else {
                st = -1;
            }
        } else {
            id cb = s->obj;
            st = (cb && [cb respondsToSelector:@selector(status)])
                ? (NSInteger)[(id<MTLCommandBuffer>)cb status] : -1;
        }
        [pending addObject:@[@(s->cbid), @(st), @(committed)]];
    }
    t_depth--;
    if (pending.count) emit(@{@"ev": @"release", @"uid": @(uid), @"how": how, @"pending": pending});
    else if ([how isEqualToString:@"free"]) emit(@{@"ev": @"buffer_free", @"uid": @(uid)});
}

// [buffer_id, uid] of a buffer for the ordering trace (registers it first)
MTLREC_INTERNAL NSArray *bref(id b) {
    if (!b) return @[[NSNull null], @0];
    if (![b conformsToProtocol:@protocol(MTLBuffer)]) return @[buf_id(b), @0];
    register_buffer(b);
    RecBufTag *t = objc_getAssociatedObject(b, kTag);
    return @[buf_id(b), @(t ? t->uid : 0)];
}
// Returns all registered live buffers whose GPU address range contains v (O(log N + K)).
MTLREC_INTERNAL size_t lookup_gpu_addresses(uint64_t v, NSMutableArray *outBufs, uint64_t *outBases,
                                            long *outUids, size_t maxOut) {
    uint64_t lo = atomic_load_explicit(&g_va_lo, memory_order_acquire);
    uint64_t hi = atomic_load_explicit(&g_va_hi, memory_order_acquire);
    if (v < 0x100000000ull || !lo || v < lo || v >= hi) return 0;   // cheap reject (data)
    size_t count = 0;
    LOCK;
    if (g_bufreg_dirty) bufreg_rebuild();
    if (g_bufreg_n > 0) bufreg_query_rec(0, g_bufreg_n - 1, v, outBufs, outBases, outUids, &count, maxOut);
    UNLOCK;
    return count;
}
// Returns the highest-priority registered live buffer containing GPU address v, or nil.
MTLREC_INTERNAL id<MTLBuffer> lookup_gpu_address(uint64_t v, uint64_t *base) {
    NSMutableArray *matches = [NSMutableArray arrayWithCapacity:4];
    uint64_t bases[16];
    long uids[16];
    size_t n = lookup_gpu_addresses(v, matches, bases, uids, 16);
    if (!n) return nil;
    size_t best = 0;
    if (n > 1) {
        int bestScore = -1;
        long bestUid = -1;
        for (size_t i = 0; i < n; i++) {
            id<MTLBuffer> mb = matches[i];
            BOOL aliasable = NO;
            @try { aliasable = mb.isAliasable; } @catch (NSException *ex) {}
            int score = aliasable ? 0 : 1;
            if (score > bestScore || (score == bestScore && uids[i] > bestUid)) {
                best = i; bestScore = score; bestUid = uids[i];
            }
        }
    }
    if (base) *base = bases[best];
    return matches[best];
}

MTLREC_INTERNAL NSString *buf_id(id b) {
    return [NSString stringWithFormat:@"0x%lx", (unsigned long)(uintptr_t)(__bridge void *)b];
}

// 64-bit hash of snapshot bytes, for the re-check at commit (a few GB/s).
MTLREC_INTERNAL uint64_t snap_hash(const uint8_t *p, size_t n) {
    uint64_t h = 0x9e3779b97f4a7c15ull ^ n;
    size_t i = 0;
    for (; i + 8 <= n; i += 8) {
        uint64_t w;
        memcpy(&w, p + i, 8);
        h = (h ^ w) * 0xff51afd7ed558ccdull;
        h ^= h >> 29;
    }
    for (; i < n; i++) h = (h ^ p[i]) * 0x100000001b3ull;
    return h ^ (h >> 32);
}


// --------------------------------------------------------------------------- GPU-side snapshots
// A binding whose bytes are not final when its dispatch is encoded (pending GPU work, an
// unsatisfied event wait, an enqueued command buffer ahead: is_dirty, t_waitpend; or a private
// buffer) is copied on the GPU instead: a copy kernel dispatched into the
// application's own compute encoder right before the application's dispatch is ordered after
// exactly the work that dispatch is ordered after (same encoder, so the same fences, events,
// command buffer order and hazard tracking), and in a serial encoder before it, so it reads the
// bytes the dispatch reads. The copy only reads the application's buffer and writes a staging
// buffer of the recorder; the application's pipeline and the buffer indices the copy uses are
// set back from the tracked encoder state. The staging buffer is written to gpu.jsonl by the
// completion handler and released. The copies count against the snapshot budget like CPU
// snapshots; staging memory in flight is capped (inflight_cap). Also for the commands of an
// indirect command buffer, before their executeCommandsInBuffer (execute_icb); not for textures
// and not for Metal 4 encoders. Also for the 12 argument bytes of an indirect dispatch whose
// arguments are not final at encode time (t_ind, "indirect_args" on the dispatch line).
#define COPY_SRC 28            // the copy kernel's buffer indices: 28 (source), 29, 30
static NSString *const kCopySrc =
    @"#include <metal_stdlib>\n"
     "using namespace metal;\n"
     "kernel void mtlrec_copy(device const uchar *src [[buffer(28)]], device uchar *dst [[buffer(29)]],\n"
     "                        constant uint2 &a [[buffer(30)]], uint i [[thread_position_in_grid]]) {\n"
     "    uint lo = i * 16;\n"                  // a.x: bytes; a.y: src is 16-byte aligned
     "    if (lo >= a.x) return;\n"
     "    uint hi = min(lo + 16, a.x);\n"
     "    if (a.y && hi - lo == 16) { *(device uint4 *)(dst + lo) = *(device const uint4 *)(src + lo); return; }\n"
     "    for (uint k = lo; k < hi; k++) dst[k] = src[k];\n"
     "}\n"
     // Metal 4 (no setBytes): the word count is word 8 of the staging buffer (mtl4_copy)
     "kernel void mtlrec_copy4(device const uint *src [[buffer(0)]], device uint *st [[buffer(1)]],\n"
     "                         uint i [[thread_position_in_grid]]) { if (i < st[8]) st[i] = src[i]; }\n"
     "kernel void mtlrec_copy4_bytes(device const uchar *src [[buffer(0)]], device uchar *dst [[buffer(1)]],\n"
     "                               device const uint2 *meta [[buffer(2)]], uint i [[thread_position_in_grid]]) {\n"
     "    uint lo = i * 16, n = meta->x;\n"
     "    if (lo >= n) return;\n"
     "    uint hi = min(lo + 16, n);\n"
     "    if (meta->y && hi - lo == 16) { *(device uint4 *)(dst + lo) = *(device const uint4 *)(src + lo); return; }\n"
     "    for (uint k = lo; k < hi; k++) dst[k] = src[k];\n"
     "}\n";
MTLREC_INTERNAL NSMutableArray *g_copy_psos;

MTLREC_INTERNAL id<MTLComputePipelineState> copy_pipeline_named(id<MTLDevice> dev, NSString *name) {
    LOCK;
    for (NSArray *a in g_copy_psos)
        if (a[0] == dev && [a[1] isEqual:name]) { id p = a[2]; UNLOCK; return p == [NSNull null] ? nil : p; }
    UNLOCK;
    NSError *err = nil;
    id<MTLLibrary> lib = [dev newLibraryWithSource:kCopySrc options:nil error:&err];
    id<MTLFunction> fn = [lib newFunctionWithName:name];
    id<MTLComputePipelineState> p = fn ? [dev newComputePipelineStateWithFunction:fn error:&err] : nil;
    if (!p) fprintf(stderr, "[mtlrec] GPU snapshots off: the copy kernel did not build (%s)\n",
                    err.localizedDescription.UTF8String ?: "?");
    LOCK; [g_copy_psos addObject:@[dev, name, p ?: (id)[NSNull null]]]; UNLOCK;
    return p;
}
static id<MTLComputePipelineState> copy_pipeline(id<MTLDevice> dev) { return copy_pipeline_named(dev, @"mtlrec_copy"); }

// Staging memory the GPU snapshots may hold at once: an eighth of the device's recommended
// working set, between 1 and 4 GiB (a llama.cpp graph copies its 17 MB tensor buffer before
// each of its 110 dispatches of one command buffer).
MTLREC_INTERNAL unsigned long long inflight_cap(id<MTLDevice> dev) {
    unsigned long long w = 0;
    @try { w = dev.recommendedMaxWorkingSetSize / 8; } @catch (NSException *e) {}
    return MAX(1ull << 30, MIN(4ull << 30, w));
}

static BOOL enc_rt_clobbers_copy(RecEnc *e) {
    if (!e || !e->rtSlots) return NO;
    for (NSUInteger i = COPY_SRC; i < COPY_SRC + 3; i++)
        if ([e->rtSlots containsIndex:i]) return YES;
    return NO;
}

// Plan a GPU snapshot of bytes [start, start + n) of `b` for the dispatch being recorded.
// NO when there is none to plan into (a Metal 4 dispatch, GPU snapshots off) or over the
// staging cap; YES when this copy is planned (once per dispatch).
MTLREC_INTERNAL BOOL plan_gpu_snapshot(id<MTLBuffer> b, NSUInteger start, NSUInteger n) {
    RecEnc *e = enc_state(t_enc);
    if (!g_gpu_on || !t_copies || !e || !e->cb || !b || !n || n > (1ull << 31)) return NO;
    NSUInteger blen = b.length;
    if (n > blen || start > blen - n) return NO;
    if (!e->mtl4 && enc_rt_clobbers_copy(e)) return NO;
    for (NSArray *p in t_copies)
        if (p[0] == b && [p[1] unsignedLongValue] == start && [p[2] unsignedLongValue] == n) return YES;
    LOCK;
    if (!g_gpu_inflight_max) g_gpu_inflight_max = inflight_cap(b.device);
    unsigned long long next_inflight = 0;
    BOOL ok = !__builtin_add_overflow(g_gpu_inflight, (unsigned long long)n, &next_inflight)
              && next_inflight <= g_gpu_inflight_max;
    if (ok) g_gpu_inflight = next_inflight;   // the budget counts what it stores (write_gpu_snaps)
    UNLOCK;
    if (ok) [t_copies addObject:@[b, @(start), @(n)]];
    return ok;
}

static void restore_encoder(id<MTLComputeCommandEncoder> enc, RecEnc *e) {
    static const uint8_t kEmptyByte = 0;
    if (e->pso) [enc setComputePipelineState:e->pso];
    NSDictionary *vfts = objc_getAssociatedObject(e, kVftBind);
    for (int i = COPY_SRC; i < COPY_SRC + 3; i++) {
        NSUInteger s = e->strides[i];
        NSData *by = e->bytes[i];
        id b = e->bufs[i];
        id vft = vfts[@(i)];
        if (vft) [enc setVisibleFunctionTable:vft atBufferIndex:(NSUInteger)i];
        else if (by && s == NOSTRIDE) [enc setBytes:(by.bytes ?: &kEmptyByte) length:by.length atIndex:(NSUInteger)i];
        else if (by) [enc setBytes:(by.bytes ?: &kEmptyByte) length:by.length attributeStride:s atIndex:(NSUInteger)i];
        else if (b && s == NOSTRIDE) [enc setBuffer:b offset:e->offs[i] atIndex:(NSUInteger)i];
        else if (b) [enc setBuffer:b offset:e->offs[i] attributeStride:s atIndex:(NSUInteger)i];
        else [enc setBuffer:nil offset:0 atIndex:(NSUInteger)i];
    }
}

// Encode the copies planned for dispatch `seq` (t_copies) into the application's encoder, right
// before its dispatch, and queue them on the command buffer for its completion handler. seq
// NSNull: a copy of no dispatch, whose gpu.jsonl line has the fields `extra` (execute_icb_pending).
MTLREC_INTERNAL BOOL encode_gpu_snapshots(id<MTLComputeCommandEncoder> enc, RecEnc *e, id seq, NSDictionary *extra) {
    NSArray *plans = t_copies;
    t_copies = nil;
    if (!plans.count) return NO;
    if (enc_rt_clobbers_copy(e)) {
        unsigned long long lost = 0;
        for (NSArray *p in plans) lost += [p[2] unsignedLongLongValue];
        LOCK; g_gpu_inflight -= lost; UNLOCK;
        return NO;
    }
    BOOL prev_ours = t_ours;
    t_depth++;          // the hooks pass our calls through: not recorded, not in the events
    t_ours = YES;
    id<MTLDevice> dev = enc.device;
    id<MTLComputePipelineState> pso = nil;
    NSMutableArray *done = [NSMutableArray array];
    unsigned long long lost = 0;
    @try {
        pso = copy_pipeline(dev);
        if (pso) [enc setComputePipelineState:pso];
        NSUInteger tg = pso ? MIN((NSUInteger)256, pso.maxTotalThreadsPerThreadgroup) : 0;
        for (NSArray *p in plans) {
            id<MTLBuffer> b = p[0];
            NSUInteger start = [p[1] unsignedLongValue], n = [p[2] unsignedLongValue];
            if (!b || !pso || !tg) continue;
            NSUInteger blen = b.length;
            if (n > blen || start > blen - n) continue;
            id<MTLBuffer> st = stage_acquire(dev, n);
            if (!st) continue;
            uint64_t ga = 0;
            @try { ga = b.gpuAddress; } @catch (NSException *ex) {}
            uint32_t arg[2] = {(uint32_t)n, ga && (ga + start) % 16 == 0};
            [enc setBuffer:b offset:start atIndex:COPY_SRC];
            [enc setBuffer:st offset:0 atIndex:COPY_SRC + 1];
            [enc setBytes:arg length:sizeof arg atIndex:COPY_SRC + 2];
            [enc dispatchThreadgroups:MTLSizeMake(((n + 15) / 16 + tg - 1) / tg, 1, 1)
                threadsPerThreadgroup:MTLSizeMake(tg, 1, 1)];
            [done addObject:@[seq, buf_id(b), @(start), st, @(n), (t_icb_group ?: e->group) ?: (id)[NSNull null],
                              extra ?: (id)[NSNull null], [NSNull null]]];
        }
    } @catch (NSException *ex) {         // never into the program; the copies encoded stay
        fprintf(stderr, "[mtlrec] a GPU snapshot could not be encoded: %s\n", ex.reason.UTF8String ?: "?");
    } @finally {
        // Concurrent encoder: the program's dispatch must not write what any already-encoded copy still reads.
        @try {
            if (done.count && e->concurrent) [enc memoryBarrierWithScope:MTLBarrierScopeBuffers];
        } @catch (NSException *ex) {}
        @try {
            if (pso) restore_encoder(enc, e);
        } @catch (NSException *ex) {}
        t_ours = prev_ours;
        t_depth--;
    }
    for (NSArray *p in plans) lost += [p[2] unsignedLongLongValue];     // planned, not encoded
    for (NSArray *g in done) lost -= [g[4] unsignedLongLongValue];
    LOCK;
    g_gpu_inflight -= lost;
    [e->cb->gsnaps addObjectsFromArray:done];
    UNLOCK;
    return done.count > 0;
}

MTLREC_INTERNAL void drop_gpu_snaps(NSArray *gs) {
    unsigned long long n = 0;
    for (NSArray *g in gs) n += [g[4] unsignedLongLongValue];
    if (!n) return;
    LOCK; g_gpu_inflight -= n; UNLOCK;
}

// Completion handler: one gpu.jsonl line per copy of the command buffer ({seq, buffer, start,
// len, blob, status}; blob null unless the command buffer completed and the bytes were stored;
// a copy of no dispatch has no seq and the fields its entry names), then the staging is released.
// In a concurrent encoder the copy and its dispatch run unordered with the other dispatches
// since the encoder's last buffer barrier, before and after it (the copy's own barrier orders
// only those before it ahead of the dispatch, not ahead of the copy): what they write may differ
// between the copy and the dispatch. Their seqs are "unordered" (-1: a command not seen).
MTLREC_INTERNAL void write_gpu_snaps(RecCB *s, MTLCommandBufferStatus status) {
    LOCK;
    NSArray *gs = [s->gsnaps copy];
    [s->gsnaps removeAllObjects];
    m4_gsnaps_clear_locked(s);
    NSMutableArray *groups = [NSMutableArray array];      // encoding has ended: the groups are whole
    for (NSArray *g in gs) {
        NSMutableArray *u = [NSMutableArray array];
        if (g[5] != [NSNull null])
            for (NSNumber *q in g[5]) if (![q isEqual:g[0]]) [u addObject:q];
        [groups addObject:u];
    }
    UNLOCK;
    for (NSUInteger i = 0; i < gs.count; i++) @autoreleasepool {
        NSArray *g = gs[i];
        id<MTLBuffer> st = g[3];
        NSString *blob = nil;
        if (status == MTLCommandBufferStatusCompleted && st.contents) {
            blob = store_blob_aligned(st.contents, [g[4] unsignedLongValue], [g[2] unsignedLongValue]);
            stage_release(st);
        }
        NSMutableDictionary *l = [NSMutableDictionary dictionaryWithDictionary:
            @{@"buffer": g[1], @"start": g[2], @"len": g[4], @"blob": blob ?: (id)[NSNull null],
              @"status": @((NSInteger)status)}];
        if (g[0] != [NSNull null]) l[@"seq"] = g[0];
        if (g[6] != [NSNull null]) [l addEntriesFromDictionary:g[6]];
        if ([groups[i] count]) l[@"unordered"] = groups[i];
        write_line(&g_gpu, l);
    }
    drop_gpu_snaps(gs);
}

// One BufferBinding dict (+ raw snapshot bytes for pointer scanning). A valid snapshot of CPU
// memory is queued on `cb` for the re-check at commit (recheck_snapshots).
MTLREC_INTERNAL NSMutableDictionary *binding_dict(id<MTLBuffer> b, NSInteger index, NSUInteger off, NSData **raw,
                                         RecCB *cb, long seq) {
    NSUInteger alloc = b.length;
    NSUInteger len = alloc > off ? alloc - off : 0;
    NSMutableDictionary *bb = [NSMutableDictionary dictionary];
    bb[@"index"] = @(index);
    bb[@"length"] = @(len);
    bb[@"offset"] = @(off);
    bb[@"buffer_id"] = buf_id(b);
    bb[@"alloc_length"] = @(alloc);
    bb[@"logical_length"] = [NSNull null];
    // Tensor extent registered by the recorded program for the op being encoded (a read-only
    // input's storage occupies [0, nbytes) of its MTLBuffer; the rest is allocator slack).
    bb[@"extent"] = [NSNull null];
    bb[@"extent_src"] = [NSNull null];
    if (atomic_load_explicit(&g_extents_count, memory_order_acquire) > 0) {
        LOCK;
        NSArray *ex = g_extents ? g_extents[@((uintptr_t)(__bridge void *)b)] : nil;
        if (ex && extent_matches_buf_locked(b, ex, 2) && [ex[1] unsignedLongLongValue] <= alloc) {
            bb[@"extent"] = @[@0, ex[1]];
            bb[@"extent_src"] = @"torch-input";
        }
        UNLOCK;
    }
    if (bb[@"extent"] == [NSNull null]) range_extent(b, off, alloc, bb);
    uint64_t ga = 0;
    @try { ga = b.gpuAddress; } @catch (NSException *e) {}
    bb[@"gpu_address"] = ga ? @(ga + off) : (id)[NSNull null];
    @try {
        id<MTLHeap> h = b.heap;
        if (h) {
            bb[@"heap_id"] = @(obj_uid(h));
            bb[@"heap_offset"] = @(b.heapOffset);
            bb[@"heap_size"] = @(h.size);
            bb[@"heap_type"] = (h.type == MTLHeapTypePlacement) ? @"placement" : @"automatic";
        }
    } @catch (NSException *e) {}
    id blob = [NSNull null];
    BOOL valid = NO;
    NSData *bytes = nil;
    // Kernels may address bytes before the binding offset (a negative-stride view binds its
    // last element and reads backwards, e.g. MLX copies of x[::-1]). The hardware bound is the
    // whole MTLBuffer, so when it fits the cap snapshot [0, alloc) and emit it as
    // data_before = [0, off) + data = [off, alloc). Otherwise fall back to [off, alloc).
    NSUInteger start = (off > 0 && off <= alloc && alloc <= g_snap_max) ? 0 : off;
    // Over the cap: snapshot a window [off, off + cap) instead of nothing. Libraries that put
    // many tensors in one large MTLBuffer (ggml) bind each tensor at its offset; the kernel
    // reads from there. The loader sees len(data) < length: the bytes after the window are
    // unknown (generated, tainted in the interpreter), the window itself is exact.
    NSUInteger slen = len;
    if (len > g_snap_max && g_snap_window) slen = g_snap_max;
    if (g_snapshot && !t_nosnap && off <= alloc && slen <= g_snap_max) {
        BOOL dirty = is_dirty(b) || t_waitpend;
        NSData *whole = nil;
        NSUInteger wlen = (off - start) + slen;  // start <= off
        BOOL cpu = cpu_visible(b), priv = b.storageMode == MTLStorageModePrivate;
        BOOL cpuok = cpu ? !dirty : priv && g_snap_private && !dirty;
        BOOL gpu = (cpu || priv) && (!cpuok || g_gpu_snap == 2) && plan_gpu_snapshot(b, start, wlen);
        if (gpu && !cpuok) {
            // The GPU copy is the snapshot (gpu.jsonl); the CPU bytes serve the pointer scan only.
            bb[@"snap"] = @"gpu";
            if (cpu) {
                int gsup = guard_suppress_push();
                bytes = [NSData dataWithBytes:(uint8_t *)b.contents + off length:MIN(slen, SCAN_BUFFER_MAX)];
                guard_suppress_pop(gsup);
            }
        } else if (cpu) {
            int gsup = guard_suppress_push();
            whole = [NSData dataWithBytes:(uint8_t *)b.contents + start length:wlen];
            guard_suppress_pop(gsup);
            valid = !dirty;
        } else if (g_snap_private && !dirty && b.storageMode == MTLStorageModePrivate) {
            whole = private_snapshot(b, start, wlen);
            valid = whole != nil;
        }
        if (whole) {
            NSUInteger k = off - start;
            bytes = k ? [whole subdataWithRange:NSMakeRange(k, slen)] : whole;
            // A window of a buffer that pending GPU work touches is not emitted: it would only
            // be generated data in the interpreter. The blob holds bytes [start, start + wlen)
            // of the buffer: data from the offset, data_before [0, off) when start is 0.
            NSString *id = (slen == len || valid) ? store_blob_aligned(whole.bytes, wlen, start) : nil;
            if (id) blob = @{@"id": id, @"start": @(start), @"len": @(wlen)};
            else valid = NO;
            if (valid && cb) {
                NSObject *hval = @(snap_hash(whole.bytes, wlen));
                NSArray *c = @[@(seq), wbox(b), @(start), @(wlen), hval, buf_id(b)];
                LOCK; [cb->checks addObject:c]; UNLOCK;
            }
        }
    }
    bb[@"data"] = [NSNull null];
    bb[@"data_before"] = [NSNull null];
    if (blob != [NSNull null]) bb[@"blob"] = blob;
    bb[@"data_valid"] = @(valid);
    if (raw) *raw = bytes;
    return bb;
}

// The dedupe signature of a launch: two launches with the same one have the same
// launch signature in the Lean recording/pipeline reader, so the analysis takes a skipped launch as
// represented by a recorded one (see tests/test_recorder_and_api.py). Its parts: kernel, code (code_key:
// source or library, function constants, linked functions), dispatch kind, grid and
// threadgroup size, threadgroup memory, setBytes data, each buffer binding's length, offset and
// PyTorch input extent, the bound textures' descriptions (TEX_SIG_KEYS) and the
// "(unsupported)" words of its origin (what the analysis cannot model). GPU pointers stored in memory and useResource: are not in it; record_dispatch_state
// never skips a signature whose recorded launch had any, nor a launch whose indirect arguments
// are known only from its own GPU copy. nil (never skip) when the code is unknown.
#define TEX_SIG_KEYS (@[@"type", @"pixel_format", @"width", @"height", @"depth", @"mipmap_levels", \
    @"array_length", @"buffer_offset", @"bytes_per_row"])
static NSString *dedupe_signature(RecEnc *e, NSDictionary *prov, NSString *kind, MTLSize grid, MTLSize tpt,
                                  NSString *origin, NSArray *ftables) {
    if (e->used.count > 0) return nil;
    NSString *code = prov[@"code_key"];
    if (![code isKindOfClass:[NSString class]]) return nil;
    NSMutableString *sig = [NSMutableString stringWithFormat:@"%@|%@|%@|%lu,%lu,%lu|%lu,%lu,%lu",
        prov[@"kernel"], code, kind, (unsigned long)grid.width, (unsigned long)grid.height,
        (unsigned long)grid.depth, (unsigned long)tpt.width, (unsigned long)tpt.height, (unsigned long)tpt.depth];
    for (NSString *w in [origin componentsSeparatedByString:@" "])
        if ([w hasSuffix:@"(unsupported)"]) [sig appendFormat:@"|%@", w];
    for (int i = 0; i < MAXB; i++) if (e->tgset[i]) [sig appendFormat:@"|t%d:%lu", i, (unsigned long)e->tgmem[i]];
    for (NSNumber *k in [e->texs.allKeys sortedArrayUsingSelector:@selector(compare:)]) {
        NSDictionary *t = e->texs[k];
        [sig appendFormat:@"|x%@", k];
        for (NSString *f in TEX_SIG_KEYS) [sig appendFormat:@",%@", t[f] ?: @""];
    }
    if (ftables.count) {
        NSString *fh = json_sha256(ftables);
        if (!fh) return nil;
        [sig appendFormat:@"|ft:%@", fh];
    }
    const void *aliasPtrs[MAXB];
    int nAlias = 0;
    for (int i = 0; i < MAXB; i++) {
        if (e->bytes[i]) {
            [sig appendFormat:@"|b%d:%@", i, [e->bytes[i] base64EncodedStringWithOptions:0]];
            if (e->strides[i] != NOSTRIDE) [sig appendFormat:@":s%lu", (unsigned long)e->strides[i]];
        } else if (e->nilset[i]) {
            [sig appendFormat:@"|n%d", i];
        } else if (e->bufs[i]) {
            id<MTLBuffer> b = e->bufs[i];
            if (!b) continue;                 // freed since the check
            const void *bp = (__bridge const void *)b;
            int aid = -1;
            for (int a = 0; a < nAlias; a++) if (aliasPtrs[a] == bp) { aid = a; break; }
            if (aid < 0 && nAlias < MAXB) { aid = nAlias; aliasPtrs[nAlias++] = bp; }
            [sig appendFormat:@"|m%d:%lu+%lu:a%d", i, (unsigned long)b.length, (unsigned long)e->offs[i], aid];
            if (e->strides[i] != NOSTRIDE) [sig appendFormat:@":s%lu", (unsigned long)e->strides[i]];
            BOOL has_ext = NO;
            if (atomic_load_explicit(&g_extents_count, memory_order_acquire) > 0) {
                LOCK;
                NSArray *ex = g_extents ? g_extents[@((uintptr_t)(__bridge void *)b)] : nil;
                if (ex && extent_matches_buf_locked(b, ex, 2) && [ex[1] unsignedLongLongValue] <= b.length) {
                    [sig appendFormat:@"e%@", ex[1]];
                    has_ext = YES;
                }
                UNLOCK;
            }
            if (!has_ext && atomic_load_explicit(&g_ranges_count, memory_order_acquire) > 0) {
                LOCK;
                NSArray *rs = g_ranges ? g_ranges[@((uintptr_t)(__bridge void *)b)] : nil;
                for (NSArray *r in [rs reverseObjectEnumerator]) {
                    if (!extent_matches_buf_locked(b, r, 2)) continue;
                    unsigned long long lo = [r[0] unsignedLongLongValue], hi = [r[1] unsignedLongLongValue];
                    if (lo <= e->offs[i] && e->offs[i] < hi && hi <= b.length) {
                        [sig appendFormat:@"a%llu:%llu", lo, hi];
                        break;
                    }
                }
                UNLOCK;
            }
        }
    }
    return sig;
}

// Precise, conservative MTLResidencySet commit-state model:
// Allocations are buffered in pendingAdd / pendingRemove / pendingRemoveAll until commit
// applies them to `committed`. A residency set makes its committed allocations (and their
// heap-allocated resources) resident for a dispatch when requested globally (`requestResidency`
// without `endResidency`), attached to the dispatch's command buffer (`useResidencySet:`), or
// attached to the dispatch's queue (`addResidencySet:`, conservatively any queue for Metal 4).
// Any post-dispatch commit/request/attach while a CB with "none" dispatches is still open emits
// a "late-residency" meta note so promote_residency never over-promotes to DEFINITE.
@implementation RecRSet @end

static const void *kRSet = &kRSet;         // MTLResidencySet -> RecRSet
MTLREC_INTERNAL const void *kQRsets = &kQRsets;
MTLREC_INTERNAL const void *kHeapBufs = &kHeapBufs;
MTLREC_INTERNAL uint64_t g_rset_gen;

MTLREC_INTERNAL RecRSet *rset_state(id rs) {
    if (!rs) return nil;
    LOCK;
    RecRSet *s = objc_getAssociatedObject(rs, kRSet);
    if (!s) {
        s = [RecRSet new];
        s->pendingAdd = [NSHashTable weakObjectsHashTable];
        s->pendingRemove = [NSHashTable weakObjectsHashTable];
        s->committed = [NSHashTable weakObjectsHashTable];
        s->queues = [NSHashTable weakObjectsHashTable];
        s->lastAddGen = [NSMapTable weakToStrongObjectsMapTable];
        objc_setAssociatedObject(rs, kRSet, s, OBJC_ASSOCIATION_RETAIN);
        if (g_rsets) [g_rsets addObject:s];
    }
    UNLOCK;
    return s;
}

static void cb_residency_late(RecCB *cb) {
    if (!cb) return;
    LOCK;
    NSArray *seqs = cb->noneSeqs.count ? [cb->noneSeqs copy] : nil;
    [cb->noneSeqs removeAllObjects];
    UNLOCK;
    if (seqs.count) write_line(&g_meta, @{@"phase": @"note", @"what": @"late-residency", @"seqs": seqs});
}

MTLREC_INTERNAL void global_residency_late(void) {
    if (!g_live_cbs) return;
    NSMutableArray *seqs = [NSMutableArray array];
    LOCK;
    for (RecCB *s in g_live_cbs.allObjects) {
        if (!atomic_load(&s->finished) && s->noneSeqs.count) {
            [seqs addObjectsFromArray:s->noneSeqs];
            [s->noneSeqs removeAllObjects];
        }
    }
    UNLOCK;
    if (seqs.count) write_line(&g_meta, @{@"phase": @"note", @"what": @"late-residency", @"seqs": seqs});
}

MTLREC_INTERNAL void queue_add_rset(id q, id rs) {
    if (!q || !rs) return;
    hook_residency_set_class(object_getClass(rs));
    RecRSet *s = rset_state(rs);
    LOCK;
    NSHashTable *qs = objc_getAssociatedObject(q, kQRsets);
    if (!qs) {
        qs = [NSHashTable weakObjectsHashTable];
        objc_setAssociatedObject(q, kQRsets, qs, OBJC_ASSOCIATION_RETAIN);
    }
    [qs addObject:s];
    [s->queues addObject:q];
    g_rset_gen++;
    UNLOCK;
    global_residency_late();
}

MTLREC_INTERNAL void queue_remove_rset(id q, id rs) {
    if (!q || !rs) return;
    RecRSet *s = objc_getAssociatedObject(rs, kRSet);
    if (!s) return;
    LOCK;
    NSHashTable *qs = objc_getAssociatedObject(q, kQRsets);
    [qs removeObject:s];
    [s->queues removeObject:q];
    UNLOCK;
}

MTLREC_INTERNAL void cb_use_rset(id cb, id rs) {
    if (!cb || !rs) return;
    hook_residency_set_class(object_getClass(rs));
    RecRSet *s = rset_state(rs);
    RecCB *cbst = objc_getAssociatedObject(cb, kState) ?: cb_state(cb);
    if (!cbst) return;
    LOCK;
    [cbst->rsets addObject:s];
    g_rset_gen++;
    UNLOCK;
    cb_residency_late(cbst);
}

// Residency of a buffer a dispatch reaches without a binding (useResource or a
// GPU address in its bound bytes): "use" (useResource on the encoder), "bound" (bound at an
// index for an earlier dispatch of the encoder), "heap" (its heap was given to useHeap), "set"
// (it, or its heap, is committed in an active residency set), else "none".
MTLREC_INTERNAL NSString *residency(RecEnc *e, id<MTLBuffer> r) {
    if ([e->used containsObject:r]) return @"use";
    if ([e->everBound containsObject:r]) return @"bound";
    if (!e->mtl4 && e->texBufs) {
        for (id tb in [e->texBufs objectEnumerator]) {
            if (tb == r) return @"texture";
        }
    }
    id h = r.heap;
    if (h && [e->usedHeaps containsObject:h]) return @"heap";
    BOOL in = NO;
    LOCK;
    RecCB *cb = e->cb;
    id qobj = cb ? cb->queueObj : nil;
    NSHashTable *qsets = qobj ? objc_getAssociatedObject(qobj, kQRsets) : nil;
    BOOL unknownQ = (cb == nil || cb->isMtl4 || qobj == nil);
    for (RecRSet *rs in g_rsets) {
        BOOL has = [rs->committed containsObject:r] || (h && [rs->committed containsObject:h]);
        if (!has) continue;
        if (rs->requested ||
            (cb && cb->rsets && [cb->rsets containsObject:rs]) ||
            (qsets && [qsets containsObject:rs]) ||
            (unknownQ && rs->queues.anyObject != nil)) {
            in = YES;
            break;
        }
    }
    UNLOCK;
    return in ? @"set" : @"none";
}
MTLREC_INTERNAL void residency_late(RecEnc *e) {
    if (!e || !e->noneSeqs.count) return;
    NSArray *seqs = [e->noneSeqs copy];
    [e->noneSeqs removeAllObjects];
    if (e->cb) {
        LOCK;
        for (NSNumber *sq in seqs) [e->cb->noneSeqs removeObject:sq];
        UNLOCK;
    }
    write_line(&g_meta, @{@"phase": @"note", @"what": @"late-residency", @"seqs": seqs});
}

MTLREC_INTERNAL const void *kATObj = &kATObj;
MTLREC_INTERNAL void record_dispatch(id enc, NSString *kind, MTLSize grid, MTLSize tpt, NSString *note) {
    RecEnc *e = enc_state(enc);
    if (!e) { note_unsupported(@"dispatch on an encoder created outside the hooked command buffers"); return; }
    // the pool lets go of the bound buffers now: the program's thread may never drain its own
    // (a Python main thread), which would keep freed buffers alive
    @autoreleasepool {
        __attribute__((objc_precise_lifetime)) NSMutableArray *copies = g_gpu_on ? [NSMutableArray array] : nil;
        t_enc = enc;
        t_copies = copies;
        record_dispatch_state(e, kind, grid, tpt, note);
        t_enc = nil;
        t_copies = nil;
    }
}

// One dispatch from encoder-like state (a compute encoder's, or the state an indirect command
// buffer command executes with).
MTLREC_INTERNAL void record_dispatch_state(RecEnc *e, NSString *kind, MTLSize grid, MTLSize tpt, NSString *note) {
    NSDictionary *prov = get_prov(e->pso);
    NSMutableDictionary *d = [NSMutableDictionary dictionary];
    long seq;
    cb_active(e->cb);         // before its seq: see on_sigterm
    LOCK;
    seq = atomic_fetch_add_explicit(&g_seq, 1, memory_order_acq_rel);
    [e->group addObject:@(seq)];
    UNLOCK;
    t_seq_out = seq;
    d[@"kernel"] = prov[@"kernel"] ?: @"<unknown>";
    d[@"library_kind"] = prov[@"library_kind"] ?: @"unknown";
    d[@"library_path"] = prov[@"library_path"] ?: [NSNull null];
    put_source(d, prov[@"source"]);
    d[@"compile_options"] = offload_compile_options(prov[@"compile_options"] ?: @{}, 8);
    d[@"function_constants"] = prov[@"function_constants"] ?: @{};
    // Apple code and linked functions (lean/AIRLean/Rec/Recording.lean)
    for (NSString *k in @[@"caller_image", @"loader_image", @"linked_libraries", @"linked_blob", @"linked_functions", @"linked_groups",
                          @"binary_archives", @"preloaded_libraries", @"pipeline_options", @"pipeline_stats"])
        if (prov[k]) d[k] = prov[k];
    if ([d[@"preloaded_libraries"] isKindOfClass:[NSArray class]])
        d[@"preloaded_libraries"] = offload_dylib_list(d[@"preloaded_libraries"], 8);
    ensure_linked_blob(e->pso, prov, d);
    if (!d[@"pipeline_stats"] && e->pso) {
        NSDictionary *ps = pso_pipeline_stats(e->pso);
        if (ps) d[@"pipeline_stats"] = ps;
    }
    d[@"dispatch_kind"] = kind;
    d[@"grid"] = size3(grid);
    d[@"threads_per_threadgroup"] = size3(tpt);
    NSMutableDictionary *tg = [NSMutableDictionary dictionary];
    for (int i = 0; i < MAXB; i++) if (e->tgset[i]) tg[[NSString stringWithFormat:@"%d", i]] = @(e->tgmem[i]);
    d[@"threadgroup_memory"] = tg;
    NSMutableString *origin = [NSMutableString stringWithFormat:@"rec:pid=%d", atomic_load_explicit(&g_pid, memory_order_relaxed)];
    if (t_m4) [origin appendFormat:@" %@", t_m4];
    if (note) [origin appendFormat:@" %@", note];
    if (prov[@"note"]) [origin appendFormat:@" %@", prov[@"note"]];
    if (e->textures) [origin appendString:@" textures-bound(unsupported)"];
    if (e->heaps) [origin appendString:@" useHeap(resources-not-enumerated)"];
    BOOL tables = e->tables;
    for (id r in e->used) tables |= [r conformsToProtocol:@protocol(MTLVisibleFunctionTable)];
    if (tables) [origin appendString:@" function-table(unsupported)"];
    if (e->tables) put_function_tables(d, e, seq);
    if (e->rtSlots.count) [origin appendString:@" raytracing(unsupported)"];
    if (e->rtAccels.count) {
        NSMutableArray *accelsOut = [NSMutableArray array];
        NSArray *keys = [e->rtAccels.allKeys sortedArrayUsingSelector:@selector(compare:)];
        for (NSNumber *k in keys) {
            [accelsOut addObject:@{@"index": k, @"descriptor": e->rtAccels[k]}];
        }
        d[@"acceleration_structures"] = accelsOut;
    }
    if (e->rtIft) d[@"rt_has_ift"] = @YES;
    if (e->stageIn) [origin appendString:@" stage-in(unsupported)"];
    d[@"origin"] = origin;
    // Test suites and models repeat the same launch many times: after N snapshots of a launch
    // signature, record it without data (MTLREC_DEDUPE_N). Under a byte budget (MTLREC_MAX_BYTES),
    // allocate fairly across signatures: unseen signatures (seen == 0) may use up to the full
    // budget, while repeated snapshots (seen >= 1) stop at budget >> seen so reserve remains for
    // new signatures.
    t_nosnap = NO;
    t_waitpend = g_snapshot && (waits_pending() || enqueued_ahead(e->cb));
    NSString *skipped = nil, *sig = nil;
    if ((g_dedupe_n > 0 || g_max_bytes > 0) && !t_ind && !t_ind4 && !t_icb_pend)
        sig = dedupe_signature(e, prov, kind, grid, tpt, origin, d[@"function_tables"]);
    unsigned long long estBytes = 0;
    if (g_max_bytes > 0 && g_snapshot) {
        estBytes = 512;
        for (int i = 0; i < MAXB; i++) {
            id<MTLBuffer> b = e->bufs[i];
            if (!b) continue;
            NSUInteger alloc = b.length, off = e->offs[i];
            NSUInteger len = alloc > off ? alloc - off : 0;
            if (len > g_snap_max) {
                if (g_snap_window) len = g_snap_max;
                else continue;
            }
            estBytes += (unsigned long long)len;
        }
    }
    unsigned long long reserved = 0;
    LOCK;
    NSUInteger seen = sig ? [g_sigs countForObject:sig] : 0;
    BOOL keep = (sig && [g_keepsigs containsObject:sig]) || kernel_is_kept(d[@"kernel"]);
    if (sig && keep) [g_keepsigs addObject:sig];
    if (g_max_bytes > 0) {
        unsigned long long cap = (sig && seen > 0 && !keep)
            ? (g_max_bytes >> (seen < 30 ? seen : 30))
            : g_max_bytes;
        unsigned long long used = atomic_load_explicit(&g_out_bytes, memory_order_relaxed)
                                + atomic_load_explicit(&g_budget_reserved, memory_order_relaxed);
        if (used >= cap) skipped = @"budget";
    }
    if (!skipped && g_dedupe_n > 0 && sig && seen >= (NSUInteger)g_dedupe_n && !keep)
        skipped = @"dedupe";
    if (!skipped) {
        if (sig) [g_sigs addObject:sig];
        if (estBytes > 0) {
            atomic_fetch_add_explicit(&g_budget_reserved, estBytes, memory_order_relaxed);
            reserved = estBytes;
        }
    }
    UNLOCK;
    t_nosnap = skipped != nil;
    NSMutableArray *bufs = [NSMutableArray array], *byts = [NSMutableArray array], *nils = [NSMutableArray array];
    NSMutableArray *res = [NSMutableArray array], *fix = [NSMutableArray array];
    RecCB *cb = e->cb;
    NSMutableArray *bound = [NSMutableArray array];       // @[index, buffer, offset]
    NSMutableDictionary *boundRaw = [NSMutableDictionary dictionary]; // @(index) -> NSData
    NSMutableDictionary *resRaw = [NSMutableDictionary dictionary];   // buf_id -> NSData
    NSMutableSet *known = [NSMutableSet set];             // buffer ids already recorded
    NSMutableArray *scan = [NSMutableArray array];        // @[@"bytes"|@"buffer", index, NSData]
    NSMutableArray *unscannedPriv = [NSMutableArray array];
    NSMutableArray *unscannedPrivRes = [NSMutableArray array];
    NSMutableArray *freedUids = nil; // @[index, @(uid)] for weak bindings already deallocated
    for (int i = 0; i < MAXB; i++) {
        if (e->bytes[i]) {
            NSMutableDictionary *bd = [@{@"index": @(i), @"data": [e->bytes[i] base64EncodedStringWithOptions:0]} mutableCopy];
            if (e->strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(e->strides[i]);
            [byts addObject:bd];
            [scan addObject:@[@"bytes", @(i), e->bytes[i]]];
            continue;
        }
        if (e->nilset[i]) { [nils addObject:@(i)]; continue; }
        id<MTLBuffer> b = e->bufs[i];
        if (!b) {
            if (e->buf_uids[i] != 0) {
                if (!freedUids) freedUids = [NSMutableArray array];
                [freedUids addObject:@[@(i), @(e->buf_uids[i])]];
            }
            continue;
        }
        NSData *raw = nil;
        NSMutableDictionary *bd = binding_dict(b, i, e->offs[i], &raw, cb, seq);
        if (e->strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(e->strides[i]);
        [bufs addObject:bd];
        [bound addObject:@[@(i), b, @(e->offs[i])]];
        [known addObject:buf_id(b)];
        // argument buffers sit at the binding offset (tinygrad master binds one large buffer
        // of per-kernel argument blocks): scan the first SCAN_BUFFER_MAX bytes
        if (raw.length) {
            boundRaw[@(i)] = raw.length <= SCAN_BUFFER_MAX ? raw : [raw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)];
            [scan addObject:@[@"buffer", @(i), boundRaw[@(i)]]];
        }
        else if (!skipped && b.storageMode == MTLStorageModePrivate && b.length >= 8)
            [unscannedPriv addObject:@(i)];
    }
    // Resources made resident explicitly (useResource:) and not bound at an index.
    NSMutableArray *extra = [NSMutableArray array];
    for (id r in e->used)
        if ([r conformsToProtocol:@protocol(MTLBuffer)] && ![known containsObject:buf_id(r)]) {
            [known addObject:buf_id(r)];   // once, even if also found by the pointer scan
            [extra addObject:r];
        }
    // GPU pointers passed by value (bounded BFS up to depth 3 across indirect resource buffers).
    // scan entries: @[@"bytes"|"buffer"|"resource", index_or_bufid, NSData, @(depth)]
    static const int MAX_PTR_DEPTH = 3;
    static const NSUInteger MAX_PTR_EXTRA = 256;
    NSUInteger ptrExtra = 0;
    LOCK;
    uint64_t rsetGen = g_rset_gen;
    UNLOCK;
    NSMutableArray *queue = [NSMutableArray arrayWithCapacity:scan.count];
    for (NSArray *sc in scan) [queue addObject:@[sc[0], sc[1], sc[2], @0]];
    NSMutableDictionary *resDicts = [NSMutableDictionary dictionary]; // buf_id -> binding_dict
    NSMutableSet *aliasCovered = [NSMutableSet set];                  // aliased buf_ids whose primary is resident
    NSMutableSet *uncoveredPrimary = [NSMutableSet set];              // buf_ids matched without a resident primary
    // Also snapshot and enqueue explicitly-resident (useResource:) buffers for depth-1 pointer scan.
    for (id<MTLBuffer> r in extra) {
        NSData *rraw = nil;
        NSMutableDictionary *bd = binding_dict(r, -1, 0, &rraw, cb, seq);
        NSString *rid = buf_id(r);
        resDicts[rid] = bd;
        if (rraw.length) {
            NSData *slice = rraw.length <= SCAN_BUFFER_MAX ? rraw :
                            [rraw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)];
            resRaw[rid] = slice;
            [queue addObject:@[@"resource", rid, slice, @1]];
        } else if (!skipped && r.storageMode == MTLStorageModePrivate && r.length >= 8) {
            [unscannedPrivRes addObject:rid];
        }
    }
    for (NSUInteger qi = 0; qi < queue.count; qi++) {
        NSArray *sc = queue[qi];
        NSString *skind = sc[0];
        id holder = sc[1];
        NSData *raw = sc[2];
        int depth = [sc[3] intValue];
        const uint8_t *p = raw.bytes;
        for (NSUInteger off = 0; off + 8 <= raw.length; off += 8) {
            uint64_t v; memcpy(&v, p + off, 8);
            NSMutableArray *matches = [NSMutableArray arrayWithCapacity:4];
            uint64_t bases[16];
            long uids[16];
            size_t nm = lookup_gpu_addresses(v, matches, bases, uids, 16);
            if (!nm) continue;
            size_t best = 0;
            BOOL bestResident = NO;
            if (nm > 1) {
                int bestScore = -1;
                long bestUid = -1;
                for (size_t mi = 0; mi < nm; mi++) {
                    id<MTLBuffer> mb = matches[mi];
                    BOOL isRes = ![residency(e, mb) isEqualToString:@"none"];
                    BOOL aliasable = NO;
                    @try { aliasable = mb.isAliasable; } @catch (NSException *ex) {}
                    int score = (isRes ? 4 : 0) + (aliasable ? 0 : 2);
                    if (score > bestScore || (score == bestScore && uids[mi] > bestUid)) {
                        best = mi; bestScore = score; bestUid = uids[mi]; bestResident = isRes;
                    }
                }
            } else {
                bestResident = ![residency(e, matches[0]) isEqualToString:@"none"];
            }
            // Register primary target matches[best] first so an alias never displaces it at MAX_PTR_EXTRA.
            for (size_t step = 0; step < nm; step++) {
                size_t mi = (step == 0) ? best : (step <= best ? step - 1 : step);
                id<MTLBuffer> mt = matches[mi];
                NSString *mtid = buf_id(mt);
                if (![known containsObject:mtid] && ptrExtra < MAX_PTR_EXTRA) {
                    [known addObject:mtid];
                    [extra addObject:mt];
                    ptrExtra++;
                    if (depth + 1 < MAX_PTR_DEPTH) {
                        NSData *traw = nil;
                        NSMutableDictionary *bd = binding_dict(mt, -1, 0, &traw, cb, seq);
                        resDicts[mtid] = bd;
                        if (traw.length) {
                            NSData *slice = traw.length <= SCAN_BUFFER_MAX ? traw :
                                            [traw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)];
                            resRaw[mtid] = slice;
                            [queue addObject:@[@"resource", mtid, slice, @(depth + 1)]];
                        } else if (!skipped && mt.storageMode == MTLStorageModePrivate && mt.length >= 8) {
                            [unscannedPrivRes addObject:mtid];
                        }
                    }
                }
            }
            id<MTLBuffer> t = matches[best];
            uint64_t base = bases[best];
            NSString *tid = buf_id(t);
            if (![known containsObject:tid]) continue;
            NSMutableDictionary *fx;
            if ([skind isEqualToString:@"resource"]) {
                fx = [@{@"in": @"resource", @"buffer": holder, @"offset": @(off),
                        @"target": tid, @"target_offset": @(v - base)} mutableCopy];
            } else {
                fx = [@{@"in": skind, @"index": holder, @"offset": @(off),
                        @"target": tid, @"target_offset": @(v - base)} mutableCopy];
            }
            if (!bestResident) {
                for (size_t mi = 0; mi < nm; mi++) [uncoveredPrimary addObject:buf_id(matches[mi])];
            }
            if (nm > 1) {
                NSMutableArray *aliases = [NSMutableArray arrayWithCapacity:nm - 1];
                for (size_t mi = 0; mi < nm; mi++) {
                    if (mi == best) continue;
                    NSString *aid = buf_id(matches[mi]);
                    if (![known containsObject:aid]) continue;
                    [aliases addObject:@{@"target": aid, @"target_offset": @(v - bases[mi])}];
                    if (bestResident) [aliasCovered addObject:aid];
                }
                if (aliases.count) fx[@"aliases"] = aliases;
            }
            [fix addObject:fx];
        }
    }
    BOOL none = NO;
    for (id<MTLBuffer> r in extra) {
        NSString *rid = buf_id(r);
        NSMutableDictionary *bd = resDicts[rid] ?: binding_dict(r, -1, 0, NULL, cb, seq);
        NSString *rs = residency(e, r);
        if ([rs isEqualToString:@"none"] && [aliasCovered containsObject:rid] && ![uncoveredPrimary containsObject:rid]) {
            rs = @"alias";
        }
        bd[@"resident"] = rs;
        none = none || [rs isEqualToString:@"none"];
        [res addObject:bd];
        [bound addObject:@[@(-1), r, @0]];
    }
    if (none) {
        BOOL lateNow = NO;
        LOCK;
        if (g_rset_gen != rsetGen) {
            lateNow = YES;
        } else {
            [e->noneSeqs addObject:@(seq)];
            if (e->cb) [e->cb->noneSeqs addObject:@(seq)];
        }
        UNLOCK;
        if (lateNow) write_line(&g_meta, @{@"phase": @"note", @"what": @"late-residency", @"seqs": @[@(seq)]});
    }
    // Include backing MTLBuffers of bound buffer-backed textures in resources (for Stage B
    // texture-backed buffer views) and in `bound` (so the dispatch event lists their uid).
    NSArray *tbKeys = e->texBufs ? [[[e->texBufs keyEnumerator] allObjects] sortedArrayUsingSelector:@selector(compare:)] : nil;
    for (NSNumber *k in tbKeys) {
        id<MTLBuffer> tb = [e->texBufs objectForKey:k];
        if (!tb) continue;
        BOOL tseen = NO;
        for (NSArray *a in bound) if (a[1] == tb) { tseen = YES; break; }
        if (!tseen) {
            NSMutableDictionary *bd = binding_dict(tb, -1, 0, NULL, cb, seq);
            bd[@"resident"] = @"texture";
            [res addObject:bd];
            [bound addObject:@[@(-1), tb, @0]];
        }
    }
    BOOL anyIcb = NO;
    put_ift_tables(d, e, cb, seq, bound);
    collect_icb_pso_fixups(e, cb, seq, bound, boundRaw, resRaw, d, &anyIcb);
    // a signature whose launch reaches memory through GPU pointers, useResource:, IFTs, or ICB/bindless handles is never
    // skipped (where the pointers lead is not part of it, see dedupe_signature)
    if (sig && !skipped && (fix.count || res.count || anyIcb || d[@"intersection_function_tables"])) {
        LOCK; [g_keepsigs addObject:sig]; UNLOCK;
    }
    d[@"buffers"] = bufs;
    if (nils.count) d[@"nil_buffers"] = nils;
    d[@"bytes_args"] = byts;
    d[@"resources"] = res;
    d[@"pointer_fixups"] = fix;
    if (unscannedPriv.count) d[@"private_unscanned_buffers"] = unscannedPriv;
    if (unscannedPrivRes.count) d[@"private_unscanned_resources"] = unscannedPrivRes;
    if (skipped) d[@"skipped"] = skipped;
    (void)put_textures(d, e);
    d[@"seq"] = @(seq);
    d[@"command_buffer"] = @(cb ? cb->cbid : 0);
    d[@"fmt"] = @(atoi(MTLREC_FORMAT_VERSION));    // the major version
    if (t_ind) {
        // Arguments the GPU may still write: copied on the GPU like a binding;
        // the reader takes the grid from that copy (recording.apply_gpu_snapshots)
        d[@"indirect_args"] = @{@"buffer": buf_id(t_ind), @"offset": @(t_ind_off)};
        NSUInteger ilen = [(id<MTLBuffer>)t_ind length];
        if (g_snapshot && !t_nosnap && ilen >= 12 && t_ind_off <= ilen - 12)
            plan_gpu_snapshot(t_ind, t_ind_off, 12);
    } else if (t_ind4) {
        // Metal 4: copied on the GPU too (mtl4_copy), 24 bytes for dispatchThreadsWithIndirectBuffer:
        // (threads per grid, then per threadgroup: "len" 24)
        uint64_t base = 0;
        id<MTLBuffer> b = lookup_gpu_address(t_ind4, &base);
        if (b) {
            NSMutableDictionary *a = [@{@"buffer": buf_id(b), @"offset": @(t_ind4 - base)} mutableCopy];
            if (t_ind4_threads) a[@"len"] = @24;
            d[@"indirect_args"] = a;
            if (g_snapshot && !t_nosnap) mtl4_copy(t_enc, e, t_ind4, t_ind4_threads ? 6 : 3, @(seq), nil);
        }
    }
    if (t_icb_pend) d[@"icb_range_pending"] = @{@"call": @(t_icb_call), @"cmd": @(t_icb_cmd)};
    if (g_encoder_status && t_enc && [t_enc respondsToSelector:@selector(insertDebugSignpost:)]) {
        @try {
            [(id<MTLCommandEncoder>)t_enc insertDebugSignpost:[NSString stringWithFormat:@"airlean:seq:%ld", seq]];
        } @catch (NSException *ex) {}
    }
    if (t_copies) {
        RecEnc *te = enc_state(t_enc);
        if (te && te->mtl4) encode_mtl4_gpu_snapshots(t_enc, te, @(seq), nil);
        else encode_gpu_snapshots(t_enc, te, @(seq), nil);   // e: an ICB command's state
    }
    write_line(&g_out, d);
    if (reserved > 0) atomic_fetch_sub_explicit(&g_budget_reserved, reserved, memory_order_relaxed);
    if (g_events_on) {
        NSMutableArray *refs = [NSMutableArray array];
        for (NSArray *a in bound) [refs addObject:bref(a[1])];
        if (freedUids) {
            for (NSArray *fu in freedUids) {
                uint64_t fuid = [fu[1] unsignedLongLongValue];
                [refs addObject:@[[NSString stringWithFormat:@"freed_%llu", (unsigned long long)fuid], @(fuid)]];
            }
        }
        if (e->texObjs && e->texObjs.count) {
            NSMutableSet *seenTex = [NSMutableSet set];
            NSArray *toKeys = [[[e->texObjs keyEnumerator] allObjects] sortedArrayUsingSelector:@selector(compare:)];
            for (NSNumber *k in toKeys) {
                id rt = [e->texObjs objectForKey:k];
                if (!rt) continue;
                NSNumber *uk = @(obj_uid(rt));
                if ([seenTex containsObject:uk]) continue;
                [seenTex addObject:uk];
                [refs addObject:tex_ref(rt)];
            }
        }
        NSMutableDictionary *pso = [NSMutableDictionary dictionary];
        @try {
            id<MTLComputePipelineState> p = e->pso;
            if (p) {
                pso[@"max_threads"] = @(p.maxTotalThreadsPerThreadgroup);
                pso[@"exec_width"] = @(p.threadExecutionWidth);
                pso[@"static_tg"] = @(p.staticThreadgroupMemoryLength);
            }
        } @catch (NSException *ex) {}
        NSMutableDictionary *ev = [@{@"ev": @"dispatch", @"seq": @(seq), @"enc": @(e->eid),
                                     @"cb": @(cb ? cb->cbid : 0), @"bufs": refs, @"pso": pso} mutableCopy];
        uint64_t snapAccelUids[MAXB];
        BOOL snapAccelUntracked[MAXB];
        LOCK;
        memcpy(snapAccelUids, e->accelUids, sizeof(snapAccelUids));
        memcpy(snapAccelUntracked, e->accelUntracked, sizeof(snapAccelUntracked));
        UNLOCK;
        NSMutableArray *accelUids = nil;
        NSMutableArray *untrackedAccelUids = nil;
        for (int i = 0; i < MAXB; i++) {
            uint64_t u = snapAccelUids[i];
            if (!u) continue;
            if (!accelUids) accelUids = [NSMutableArray array];
            NSNumber *un = @(u);
            if (![accelUids containsObject:un]) [accelUids addObject:un];
            if (snapAccelUntracked[i]) {
                if (!untrackedAccelUids) untrackedAccelUids = [NSMutableArray array];
                if (![untrackedAccelUids containsObject:un]) [untrackedAccelUids addObject:un];
            }
        }
        if (accelUids.count) {
            ev[@"accel_uids"] = accelUids;
            ev[@"untracked_accel_uids"] = untrackedAccelUids ?: @[];
        }
        if (t_icb_call) ev[@"icb_call"] = @(t_icb_call);
        if (t_icb_pend) ev[@"icb_pending"] = @[@(t_icb_cmd), @(t_icb_cmd + 1)];
        emit(ev);
    }
    if (cb) {
        record_dispatch_state_post_touch(cb, e, bound, seq);
        if (freedUids) {
            NSMutableArray *freshFreed = [NSMutableArray array];
            LOCK;
            BOOL c_committed = cb->committed;
            if (!cb->released) {
                for (NSArray *fu in freedUids) {
                    if (![cb->touchedUids containsObject:fu[1]]) {
                        [cb->touchedUids addObject:fu[1]];
                        [freshFreed addObject:fu[1]];
                    }
                }
            }
            UNLOCK;
            if (g_events_on && freshFreed.count) {
                NSInteger st;
                if (cb->isMtl4) {
                    st = atomic_load(&cb->finished) ? (NSInteger)MTLCommandBufferStatusCompleted
                        : (c_committed ? (NSInteger)MTLCommandBufferStatusCommitted
                                       : (NSInteger)MTLCommandBufferStatusNotEnqueued);
                } else {
                    id cbo = cb->obj;
                    t_depth++;
                    st = (cbo && [cbo respondsToSelector:@selector(status)])
                        ? (NSInteger)[(id<MTLCommandBuffer>)cbo status] : -1;
                    t_depth--;
                }
                for (NSNumber *fuid in freshFreed) {
                    emit(@{@"ev": @"release", @"uid": fuid, @"how": @"free",
                           @"pending": @[@[@(cb->cbid), @(st), @(c_committed)]]});
                }
            }
        }
    }
}

