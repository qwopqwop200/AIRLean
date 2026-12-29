// metal4.m — Metal 4 argument tables, queues, ML encoder, compiler & shared event hooks
#import "internal.h"

// --------------------------------------------------------------------------- Metal 4
// Metal 4. Command buffers come from the device; each
// beginCommandBufferWithAllocator: starts a new recorded command buffer, and they are committed
// in batches to an MTL4CommandQueue. An MTL4ComputeCommandEncoder takes its buffer bindings from
// an argument table (MTL4ArgumentTable: a GPU address per index) whose contents Metal snapshots
// at each dispatch. The recorder does the same and maps each address to a buffer through the
// buffer registry (lookup_gpu_address), so the launch is recorded like a direct one ("mtl4" in
// its origin). An address the registry does not know, or a resource bound by MTLResourceID at a
// buffer index, makes the launch not modelled ("(unsupported)"); so do textures and samplers
// ("textures"). Pipelines built by an MTL4Compiler get provenance like the device's (library
// source, function name, constants); linked functions make them not modelled.
// Snapshot validity: what a Metal 4 command buffer binds, copies or fills is pending memory from
// encode time until it completes. The recorder learns that from a shared event of its own per
// queue, signalled on the program's queue right after each commit (a queue's
// signalEvent:value: runs "after all GPU work prior to this point is complete",
// MTL4CommandQueue.h). A queue's waitForEvent:value: is an unsatisfied wait (waits_pending) until
// the event reaches the value. No GPU-side snapshots: bindings whose bytes are not final at
// encode time have no data, except indirect arguments (below).
// GPU-written indirect arguments (dispatch...WithIndirectBuffer:) are copied on the GPU right
// before the dispatch (mtl4_copy) and the reader takes the grid from the copy, as in Metal 3,
// when the copy ran ordered as the dispatch's own read of them. Metal 4 orders nothing on its
// own: the copy and the dispatch both follow the encoder's earlier barriers, and they run
// unordered with the encoder's commands since its last barrierAfterEncoderStages: from Dispatch
// (and Blit, after a copy or fill) to Dispatch, which their line lists ("unordered", -1 for a
// copy or fill), and with what follows them up to the next such barrier. Memory that other
// command buffers or earlier encoders of this one may still write (mtl4_outside) is ordered
// only by queue barriers, fences and events the recorder does not follow: such a copy is
// "unordered" [-1], so not used.
// Ordering trace: Metal 4 has no automatic hazard tracking and orders work with stage barriers
// and queue-level events, which the hazard checker does not model. So Metal 4 work writes no
// "cb", "enc", "commit", "dispatch", "blit" or "barrier" events (RecEnc.mtl4; "concurrent"
// encoder use is still written): it is in no dispatch-race pair, and the GPU stage
// chains no output into or across it. An "mtl4" event {q} marks a process that created a
// Metal 4 queue: its cross-command-buffer and cross-queue races stay SUSPECT, since ordering
// may run through Metal 4 queue events. Render and machine-learning encoders, and dispatches
// on a command buffer the recorder did not see begin, are not recorded (exit 3).
#if defined(__MAC_26_0) && !defined(AIRLEAN_DISABLE_MTL4)
@implementation RecAT
@end
@implementation RecQ
@end
@implementation RecM4Batch
@end
@implementation RecM4Opt
@end
static const void *kAT = &kAT;    // on an argument table: its RecAT; on an encoder: its table's
static const void *kArchPath = &kArchPath;  // on an MTL4Archive: NSString file path
static const void *kBinFnProv = &kBinFnProv; // on an MTL4BinaryFunction: provenance dict
static const void *kM4Opt = &kM4Opt;
static MTLSharedEventListener *g_m4lis;

static void hook_mtl4_queue_class(Class c);
static void hook_mtl4_cb_class(Class c);
static void hook_mtl4_encoder_class(Class c);
static void hook_mtl4_render_encoder_class(Class c);
static void hook_mtl4_table_class(Class c);
static void hook_mtl4_compiler_class(Class c);
static void hook_mtl4_archive_class(Class c);
static void hook_mtl4_commit_options_class(Class c);

static RecM4Opt *m4_opt_state(id opt) {
    if (!opt) return nil;
    LOCK;
    RecM4Opt *o = objc_getAssociatedObject(opt, kM4Opt);
    if (!o) {
        o = [RecM4Opt new];
        objc_setAssociatedObject(opt, kM4Opt, o, OBJC_ASSOCIATION_RETAIN);
    }
    UNLOCK;
    return o;
}

static RecAT *at_state(id t) {
    if (!t) return nil;
    LOCK;
    RecAT *a = objc_getAssociatedObject(t, kAT);
    if (!a) {
        a = [RecAT new];
        a->texRids = [NSMutableDictionary dictionary];
        a->samplerRids = [NSMutableDictionary dictionary];
        a->resRids = [NSMutableDictionary dictionary];
        for (int i = 0; i < MAXB; i++) a->strides[i] = NOSTRIDE;
        objc_setAssociatedObject(t, kAT, a, OBJC_ASSOCIATION_RETAIN);
    }
    UNLOCK;
    return a;
}
static void at_address(id t, uint64_t addr, NSUInteger stride, NSUInteger idx) {
    RecAT *a = at_state(t);
    if (!a || idx >= MAXB) return;
    LOCK;
    a->addr[idx] = addr;
    a->strides[idx] = stride;
    [a->resRids removeObjectForKey:@(idx)];
    UNLOCK;
}
// A resource id (nonzero: bound) at index idx: 0 a buffer index, 1 a texture, 2 a sampler.
static void at_resource(id t, int kind, uint64_t rid, NSUInteger idx) {
    RecAT *a = at_state(t);
    if (!a) return;
    LOCK;
    NSMutableDictionary *m = kind == 0 ? a->resRids : kind == 1 ? a->texRids : a->samplerRids;
    if (rid) m[@(idx)] = @(rid);
    else [m removeObjectForKey:@(idx)];
    if (kind == 1) {
        uint64_t g = ++a->texGen;
        if (idx < MAXT) a->texSlotGen[idx] = g;
    }
    if (kind == 0 && idx < MAXB) {
        a->addr[idx] = 0;
        a->strides[idx] = NOSTRIDE;
    }
    UNLOCK;
}

static void mtl4_queue_created(id q) {
    hook_mtl4_queue_class(object_getClass(q));
    RecQ *rq = [RecQ new];
    rq->lock = OS_UNFAIR_LOCK_INIT;
    t_ours = YES;
    rq->ev = [[(id<MTL4CommandQueue>)q device] newSharedEvent];
    t_ours = NO;
    static dispatch_once_t once;
    dispatch_once(&once, ^{ g_m4lis = [MTLSharedEventListener new]; });
    objc_setAssociatedObject(q, kState, rq, OBJC_ASSOCIATION_RETAIN);
    emit(@{@"ev": @"mtl4", @"q": @(obj_uid(q))});
}
static void hook_mtl4_allocator_class(Class c) {
    CLAIM_GUARD(@"mtl4_allocator", c);
    HOOK(c, "reset", ^void(id self) {
        ENTER(_n);
        if (outer && g_events_on && g_live_cbs) {
            long auid = obj_uid(self);
            NSMutableArray *pending = [NSMutableArray array];
            LOCK;
            NSArray *live = g_live_cbs.allObjects;
            UNLOCK;
            for (RecCB *s in live) {
                if (!s->isMtl4 || s->allocUid != auid) continue;
                BOOL comm = atomic_load(&s->committed);
                if (!comm) continue;
                if (!mtl4_cb_completed(s)) {
                    [pending addObject:@[@(s->cbid), @((NSInteger)MTLCommandBufferStatusCommitted), @YES]];
                }
            }
            if (pending.count) {
                emit(@{@"ev": @"allocator_reset", @"uid": @(auid), @"pending": pending});
            }
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
}
static void mtl4_cb_begin(id cb, id alloc) {
    RecCB *s = new_cb_state(cb);
    s->obj = cb;
    s->isMtl4 = YES;
    s->allocUid = alloc ? obj_uid(alloc) : 0;
    s->ready = YES;
    if (alloc) hook_mtl4_allocator_class(object_getClass(alloc));
    LOCK;
    objc_setAssociatedObject(cb, kState, s, OBJC_ASSOCIATION_RETAIN);
    if (g_live_cbs) [g_live_cbs addObject:s];
    UNLOCK;
    emit(@{@"ev": @"cb", @"cb": @(s->cbid), @"q": @0, @"unretained": @1, @"mtl4": @1,
           @"allocator": @(s->allocUid)});
}
static NSArray *mtl4_committing(id q, RecQ *rq, const __unsafe_unretained id *cbs, NSUInteger n) {
    long qid = obj_uid(q);
    BOOL can_track = (rq != nil && rq->ev != nil);
    NSMutableArray *out = [NSMutableArray array];
    for (NSUInteger i = 0; i < n; i++) {
        RecCB *s = cbs[i] ? objc_getAssociatedObject(cbs[i], kState) : nil;
        if (!s || atomic_exchange(&s->committed, YES)) continue;
        if (can_track) cb_active(s);
        LOCK; s->qid = qid; UNLOCK;
        recheck_snapshots(s);
        emit(@{@"ev": @"commit", @"cb": @(s->cbid), @"q": @(qid)});
        if (can_track) {
            if (g_guard) guard_protect_cb(s);
        } else {
            LOCK;
            [s->guardBufs removeAllObjects];
            [s->afters removeAllObjects];
            NSArray *gs = [s->gsnaps copy];
            [s->gsnaps removeAllObjects];
            m4_gsnaps_clear_locked(s);
            UNLOCK;
            drop_gpu_snaps(gs);
            cb_done(s);
        }
        [out addObject:s];
    }
    return out;
}
static void mtl4_committed(id q, RecQ *rq, NSArray *cbs) {
    if (!cbs.count || !rq->ev) return;
    uint64_t v = ++rq->value;
    LOCK;
    for (RecCB *s in cbs) {
        s->doneEv = rq->ev;
        s->doneVal = v;
    }
    UNLOCK;
    t_ours = YES;
    [(id<MTL4CommandQueue>)q signalEvent:rq->ev value:v];
    [rq->ev notifyListener:g_m4lis atValue:v block:^(id<MTLSharedEvent> __unused ev, uint64_t __unused value) {
        atomic_fetch_add(&g_handlers, 1);
        t_depth++;
        for (RecCB *s in cbs) {
            if (g_guard) guard_unprotect_cb(s->cbid, (int)MTLCommandBufferStatusCompleted);
            if (g_events_on) emit(@{@"ev": @"complete", @"cb": @(s->cbid), @"status": @((NSInteger)MTLCommandBufferStatusCompleted)});
            release_touched(s);
            write_gpu_snaps(s, MTLCommandBufferStatusCompleted);
            write_after_snaps(s, MTLCommandBufferStatusCompleted);
            cb_done(s);
        }
        t_depth--;
        atomic_fetch_sub(&g_handlers, 1);
    }];
    t_ours = NO;
}
static void mtl4_encoder_created(id enc, id cb) {
    // Metal 4 dispatches run concurrently unless a barrier orders them
    RecEnc *e = new_enc_state(enc, objc_getAssociatedObject(cb, kState), YES);
    e->mtl4 = YES;
    e->group = [NSMutableArray array];
    if (e->cb) {
        LOCK;
        e->m4prior = [e->cb->touched copy];
        e->cb->activeM4Eid = e->eid;
        UNLOCK;
    }
    objc_setAssociatedObject(enc, kAT, nil, OBJC_ASSOCIATION_RETAIN);
    emit(@{@"ev": @"enc", @"enc": @(e->eid), @"cb": @(e->cb ? e->cb->cbid : 0),
           @"kind": @"compute", @"concurrent": @1, @"mtl4": @1});
    hook_mtl4_encoder_class(object_getClass(enc));
}
// The encoder's bindings at a dispatch: its argument table's addresses mapped to buffers,
// plus textures, samplers, acceleration structures and function tables resolved via gpuResourceID.
// Returns the origin words: "mtl4", and why the launch is not modelled (if any resource or address
// could not be unambiguously resolved).
static NSString *mtl4_bind(id enc, RecEnc *e) {
    RecAT *a = objc_getAssociatedObject(enc, kAT);
    uint64_t addr[MAXB] = {0};
    NSUInteger strides[MAXB];
    NSDictionary *texRids = nil, *smpRids = nil, *resRids = nil;
    BOOL res = NO, unknown = NO, unresolvedTex = NO;
    LOCK;
    for (int i = 0; i < MAXB; i++) { addr[i] = a ? a->addr[i] : 0; strides[i] = a ? a->strides[i] : NOSTRIDE; }
    if (a) {
        texRids = a->texRids.count ? [a->texRids copy] : nil;
        smpRids = a->samplerRids.count ? [a->samplerRids copy] : nil;
        resRids = a->resRids.count ? [a->resRids copy] : nil;
    }
    UNLOCK;
    // Clear prior dispatch non-buffer state so an earlier dispatch on this encoder cannot leak.
    e->texs = nil;
    e->texBufs = nil;
    e->texObjs = nil;
    e->samplers = nil;
    e->textures = NO;
    e->rtSlots = nil;
    e->rtIftSlots = nil;
    e->rtIftObjs = nil;
    e->rtAccels = nil;
    e->rtIft = NO;
    e->tables = NO;
    LOCK;
    memset(e->accelUids, 0, sizeof(e->accelUids));
    memset(e->accelUntracked, 0, sizeof(e->accelUntracked));
    UNLOCK;
    objc_setAssociatedObject(e, kVftBind, nil, OBJC_ASSOCIATION_RETAIN);
    for (int i = 0; i < MAXB; i++) {
        e->bufs[i] = nil; e->buf_uids[i] = 0; e->bytes[i] = nil; e->offs[i] = 0; e->strides[i] = strides[i];
        if (!addr[i]) continue;
        uint64_t base = 0;
        id<MTLBuffer> b = lookup_gpu_address(addr[i], &base);
        if (!b) { unknown = YES; continue; }
        e->bufs[i] = b;
        e->buf_uids[i] = buf_pend_key_existing(b);
        e->offs[i] = (NSUInteger)(addr[i] - base);
    }
    if (texRids.count) {
        e->texs = [NSMutableDictionary dictionaryWithCapacity:texRids.count];
        for (NSNumber *idxKey in texRids) {
            NSUInteger idx = idxKey.unsignedIntegerValue;
            uint64_t rid = [texRids[idxKey] unsignedLongLongValue];
            id obj = lookup_rid_kind(rid, RID_TEX);
            if (obj && [obj conformsToProtocol:@protocol(MTLTexture)]) {
                id<MTLTexture> tex = (id<MTLTexture>)obj;
                e->texs[idxKey] = texture_dict(tex, idx);
                id tb = texture_buffer(tex);
                if (tb) {
                    if (!e->texBufs) e->texBufs = [NSMapTable strongToWeakObjectsMapTable];
                    [e->texBufs setObject:tb forKey:idxKey];
                    register_buffer(tb);
                } else {
                    id<MTLTexture> rt = root_tex(tex);
                    if (rt) {
                        if (!e->texObjs) e->texObjs = [NSMapTable strongToWeakObjectsMapTable];
                        [e->texObjs setObject:rt forKey:idxKey];
                    }
                }
            } else {
                e->texs[idxKey] = @{@"index": idxKey};
                unresolvedTex = YES;
            }
        }
    }
    if (smpRids.count) {
        e->samplers = [NSMutableIndexSet indexSet];
        for (NSNumber *idxKey in smpRids) {
            [e->samplers addIndex:idxKey.unsignedIntegerValue];
        }
    }
    e->textures = (e->texs.count > 0 || e->samplers.count > 0);
    if (unresolvedTex) note_unsupported(@"compute textures");
    for (NSNumber *idxKey in resRids) {
        NSUInteger idx = idxKey.unsignedIntegerValue;
        uint64_t rid = [resRids[idxKey] unsignedLongLongValue];
        if (idx >= MAXB) { res = YES; continue; }
        id accel = lookup_rid_kind(rid, RID_ACCEL);
        id vft = lookup_rid_kind(rid, RID_VFT);
        id ift = lookup_rid_kind(rid, RID_IFT);
        id other = lookup_rid_kind(rid, RID_OTHER);
        // Only treat a VFT as a candidate for this dispatch if it belongs to this pipeline (or pso unknown).
        if (vft && e->pso) {
            RecVft *rv = objc_getAssociatedObject(vft, kVft);
            if (rv && rv->pso && rv->pso != e->pso) vft = nil;
        }
        int matches = (accel != nil) + (vft != nil) + (ift != nil) + (other != nil);
        if (matches != 1) {
            res = YES;
            continue;
        }
        if (accel) {
            if (!e->rtSlots) e->rtSlots = [NSMutableIndexSet indexSet];
            [e->rtSlots addIndex:idx];
            uint64_t auid = (uint64_t)obj_uid(accel);
            BOOL auntracked = is_res_untracked(accel);
            LOCK;
            e->accelUids[idx] = auid;
            e->accelUntracked[idx] = auntracked;
            NSDictionary *cd = objc_getAssociatedObject(accel, kAccelDesc);
            UNLOCK;
            if (!e->rtAccels) e->rtAccels = [NSMutableDictionary dictionary];
            e->rtAccels[idxKey] = cd ?: @{@"kind": @"unknown"};
        } else if (vft) {
            vft_bind(e, vft, idx);
        } else if (ift) {
            if (!e->rtSlots) e->rtSlots = [NSMutableIndexSet indexSet];
            [e->rtSlots addIndex:idx];
            if (!e->rtIftSlots) e->rtIftSlots = [NSMutableIndexSet indexSet];
            [e->rtIftSlots addIndex:idx];
            if (!e->rtIftObjs) e->rtIftObjs = [NSMapTable strongToWeakObjectsMapTable];
            [e->rtIftObjs setObject:ift forKey:idxKey];
            e->rtIft = YES;
        } else {
            res = YES;
        }
    }
    NSMutableString *w = [NSMutableString stringWithString:@"mtl4"];
    if (res) [w appendString:@" argument-table-resource(unsupported)"];
    if (unknown) [w appendString:@" unknown-gpu-address(unsupported)"];
    return w;
}
static BOOL mtl4_recorded(RecEnc *e) {
    if (e && e->cb) return YES;
    note_unsupported(@"Metal 4 work on a command buffer begun outside the recorder's hooks: not recorded");
    return NO;
}
static void mtl4_dispatch(id enc, NSString *kind, MTLSize grid, MTLSize tpt, NSString *note) {
    RecEnc *e = enc_state(enc);
    if (!mtl4_recorded(e)) return;
    if (@available(macOS 26.0, *)) {
        LOCK; e->m4stages |= MTLStageDispatch; UNLOCK;
    }
    @autoreleasepool {
        __attribute__((objc_precise_lifetime)) NSString *w = mtl4_bind(enc, e);
        t_m4 = w;
        t_enc = enc;
        __attribute__((objc_precise_lifetime)) NSMutableArray *copies = (g_gpu_on && e->pso && e->cb && e->cb->obj && objc_getAssociatedObject(enc, kATObj))
            ? [NSMutableArray array] : nil;
        t_copies = copies;
        record_dispatch_state(e, kind, grid, tpt, note);
        t_copies = nil;
        t_enc = nil;
        t_m4 = nil;
    }
}
// A copy, fill or indirect command buffer change in a Metal 4 encoder: unordered with its
// dispatches up to a barrier from Blit (mtl4_barrier).
MTLREC_INTERNAL void mtl4_blit_op(RecEnc *e) {
    if (!e || !e->mtl4) return;
    if (@available(macOS 26.0, *)) {
        LOCK; [e->group addObject:@(-1)]; e->m4stages |= MTLStageBlit; UNLOCK;
    } else {
        LOCK; [e->group addObject:@(-1)]; UNLOCK;
    }
}
// barrierAfterEncoderStages:beforeEncoderStages:visibilityOptions: from all encoded stages
// to Dispatch with memory visibility: the encoder's earlier commands run before its later dispatches.
static void mtl4_barrier(RecEnc *e, NSUInteger after, NSUInteger before, NSUInteger vis) {
    if (@available(macOS 26.0, *)) {
        if (!e || !(before & MTLStageDispatch) ||
            !(vis & (MTL4VisibilityOptionDevice | MTL4VisibilityOptionResourceAlias))) return;
        LOCK;
        if ((e->m4stages & ~after) == 0) {
            e->group = [NSMutableArray array];
            e->m4stages = 0;
        }
        UNLOCK;
    }
}
// May GPU work the recorder cannot order with encoder e's commands write bytes [lo, hi) of
// `b`? Pending work of another command buffer or of an earlier encoder of e's command buffer
// (ordered only by queue barriers, fences and events), an unsatisfied queue wait, or pending
// state the recorder lost.
static BOOL mtl4_outside(RecEnc *e, id<MTLBuffer> b, NSUInteger lo, NSUInteger hi) {
    if (waits_pending()) return YES;
    uint64_t r[4];
    mem_ranges(b, r);
    uint64_t g[2] = {r[0] + lo, r[0] + hi}, c[2] = {r[2] + lo, r[2] + hi};
    LOCK;
    BOOL out = g_pend_lost || g_opaque > 0 || !e->cb;
    for (size_t i = 0; i < g_npend && !out; i++) {
        if (!((r[0] && overlaps(g_pend[i].r, g)) || (r[2] && overlaps(g_pend[i].r + 2, c)))) continue;
        PendingKey pk = {g_pend[i].key, {g_pend[i].r[0], g_pend[i].r[1], g_pend[i].r[2], g_pend[i].r[3]}};
        NSData *dk = [NSData dataWithBytes:&pk length:sizeof pk];
        BOOL mine = [e->cb->touched containsObject:dk];
        out = g_pend[i].n > (mine ? 1 : 0) || [e->m4prior containsObject:dk];
    }
    UNLOCK;
    return out;
}
// Copy `words` uint32 at GPU address `addr` on the GPU in Metal 4 encoder `enc` (state e), right
// before the program's next command, for gpu.jsonl (write_gpu_snaps; seq NSNull: a copy of no
// dispatch, with the line fields `extra`). Metal 4 has no setBytes and no implicit residency: the
// copy kernel (mtlrec_copy4) binds the source and a staging buffer through an argument table of
// the recorder, the staging buffer is resident through a residency set of the recorder on the
// command buffer, and the program's argument table and pipeline are set back. NO when it
// cannot be made (no copy kernel, no table or pipeline of the program to set back, an address
// no buffer has, the staging cap). Its "unordered" seqs: the encoder's group (whole at
// completion), or -1 alone when mtl4_outside.
static NSMutableArray *mtl4_gsnap_entry(RecEnc *e, id seq, id<MTLBuffer> b, NSUInteger off, id<MTLBuffer> st,
                                        NSUInteger n, id group, NSDictionary *extra, id keep) {
    uint64_t rr[4];
    mem_ranges(b, rr);
    NSArray *ri = @[@(e->eid), @(rr[0] ? rr[0] + off : 0), @(rr[0] ? rr[0] + off + n : 0),
                    @(rr[2] ? rr[2] + off : 0), @(rr[2] ? rr[2] + off + n : 0)];
    return [@[seq, buf_id(b), @(off), st, @(n), group ?: (id)[NSNull null], extra ?: (id)[NSNull null], keep, ri] mutableCopy];
}
static void mtl4_restore_enc(id enc, RecEnc *e, id table, BOOL needBarrier) {
    if (@available(macOS 26.0, *)) {
        id<MTL4ComputeCommandEncoder> m = enc;
        @try {
            if (needBarrier)
                [m barrierAfterEncoderStages:MTLStageDispatch beforeEncoderStages:MTLStageDispatch visibilityOptions:MTL4VisibilityOptionDevice];
            if (table) [m setArgumentTable:table];
            if (e->pso) [m setComputePipelineState:e->pso];
        } @catch (NSException *ex) {}
    }
}
MTLREC_INTERNAL BOOL mtl4_copy(id enc, RecEnc *e, uint64_t addr, NSUInteger words, id seq, NSDictionary *extra) {
    id table = enc ? objc_getAssociatedObject(enc, kATObj) : nil;
    uint64_t base = 0;
    id<MTLBuffer> b = lookup_gpu_address(addr, &base);
    id cbo = e && e->cb ? e->cb->obj : nil;
    NSUInteger n = 4 * words, off = (NSUInteger)(addr - base);
    if (!g_gpu_on || !e || !b || !cbo || words > 8 || n > b.length || off > b.length - n) return NO;
    if (!extra && (!table || !e->pso)) return NO;
    id<MTLDevice> dev = [(id<MTLComputeCommandEncoder>)enc device];
    BOOL prev_ours = t_ours;
    t_depth++;          // our calls pass the hooks through: not recorded, not counted
    t_ours = YES;
    id<MTLComputePipelineState> pso = copy_pipeline_named(dev, @"mtlrec_copy4");
    if (!pso) {
        t_ours = prev_ours;
        t_depth--;
        return NO;
    }
    LOCK;
    if (!g_gpu_inflight_max) g_gpu_inflight_max = inflight_cap(dev);
    unsigned long long next_inflight = 0;
    BOOL ok = !__builtin_add_overflow(g_gpu_inflight, (unsigned long long)n, &next_inflight)
              && next_inflight <= g_gpu_inflight_max;
    if (ok) g_gpu_inflight = next_inflight;
    UNLOCK;
    if (!ok) {
        t_ours = prev_ours;
        t_depth--;
        return NO;
    }
    NSArray *group = mtl4_outside(e, b, off, off + n) ? @[@(-1)] : (t_icb_group ?: e->group);
    BOOL done = NO;
    BOOL changedEnc = NO;
    @try {
        if (@available(macOS 26.0, *)) {
            id<MTLBuffer> st = [dev newBufferWithLength:36 options:MTLResourceStorageModeShared];
            MTL4ArgumentTableDescriptor *ad = [MTL4ArgumentTableDescriptor new];
            ad.maxBufferBindCount = 2;
            id<MTL4ArgumentTable> at = [dev newArgumentTableWithDescriptor:ad error:nil];
            id<MTLResidencySet> rs = [dev newResidencySetWithDescriptor:[MTLResidencySetDescriptor new] error:nil];
            if (st && at && rs) {
                ((uint32_t *)st.contents)[8] = (uint32_t)words;
                [rs addAllocation:st];
                [rs commit];
                [(id<MTL4CommandBuffer>)cbo useResidencySet:rs];
                [at setAddress:addr atIndex:0];
                [at setAddress:st.gpuAddress atIndex:1];
                id<MTL4ComputeCommandEncoder> m = enc;
                changedEnc = YES;
                [m setArgumentTable:at];
                [m setComputePipelineState:pso];
                [m dispatchThreads:MTLSizeMake(words, 1, 1) threadsPerThreadgroup:MTLSizeMake(words, 1, 1)];
                [m barrierAfterEncoderStages:MTLStageDispatch
                         beforeEncoderStages:MTLStageDispatch
                           visibilityOptions:MTL4VisibilityOptionDevice];
                NSMutableArray *entry = mtl4_gsnap_entry(e, seq, b, off, st, n, group, extra, @[at, rs]);
                LOCK; [e->cb->gsnaps addObject:entry]; m4_gsnaps_mark_locked(e->cb); UNLOCK;
                done = YES;
            }
        }
    } @catch (NSException *ex) {
        fprintf(stderr, "[mtlrec] a Metal 4 GPU copy could not be encoded: %s\n", ex.reason.UTF8String ?: "?");
    } @finally {
        if (changedEnc) mtl4_restore_enc(enc, e, table, NO);
    }
    t_ours = prev_ours;
    t_depth--;
    if (!done) { LOCK; g_gpu_inflight -= n; UNLOCK; }
    return done;
}
// Encode planned arbitrary-length Metal 4 GPU snapshots right before the program's dispatch.
MTLREC_INTERNAL void encode_mtl4_gpu_snapshots(id enc, RecEnc *e, id seq, NSDictionary *extra) {
    NSArray *plans = t_copies;
    t_copies = nil;
    if (!plans.count) return;
    id table = enc ? objc_getAssociatedObject(enc, kATObj) : nil;
    id cbo = e && e->cb ? e->cb->obj : nil;
    if (!e || !e->pso || !table || !cbo) {
        unsigned long long lost = 0;
        for (NSArray *p in plans) lost += [p[2] unsignedLongLongValue];
        LOCK; g_gpu_inflight -= lost; UNLOCK;
        return;
    }
    BOOL prev_ours = t_ours;
    t_depth++;
    t_ours = YES;
    id<MTLDevice> dev = [(id<MTLComputeCommandEncoder>)enc device];
    id<MTLComputePipelineState> pso = copy_pipeline_named(dev, @"mtlrec_copy4_bytes");
    NSMutableArray *done = [NSMutableArray array];
    unsigned long long lost = 0;
    BOOL changedEnc = NO;
    BOOL barrierDone = NO;
    @try {
        id<MTLBuffer> metaBuf = pso ? [dev newBufferWithLength:plans.count * 16 options:MTLResourceStorageModeShared] : nil;
        id<MTLResidencySet> rs = metaBuf ? [dev newResidencySetWithDescriptor:[MTLResidencySetDescriptor new] error:nil] : nil;
        if (pso && metaBuf && rs) {
            if (@available(macOS 26.0, *)) {
                id<MTL4ComputeCommandEncoder> m = enc;
                NSUInteger tg = MIN((NSUInteger)256, pso.maxTotalThreadsPerThreadgroup);
                NSMutableArray *keep = [NSMutableArray arrayWithObjects:rs, metaBuf, nil];
                [rs addAllocation:metaBuf];
                NSMutableArray *encoded = [NSMutableArray array];
                for (NSUInteger ci = 0; ci < plans.count; ci++) {
                    NSArray *p = plans[ci];
                    id<MTLBuffer> b = p[0];
                    NSUInteger start = [p[1] unsignedLongValue], n = [p[2] unsignedLongValue];
                    uint64_t ga = 0;
                    @try { ga = b.gpuAddress; } @catch (NSException *ex) {}
                    if (!ga || n > b.length || start > b.length - n) continue;
                    id<MTLBuffer> st = stage_acquire(dev, n);
                    if (!st) continue;
                    MTL4ArgumentTableDescriptor *ad = [MTL4ArgumentTableDescriptor new];
                    ad.maxBufferBindCount = 3;
                    id<MTL4ArgumentTable> at = [dev newArgumentTableWithDescriptor:ad error:nil];
                    if (!at) continue;
                    uint32_t *mp = (uint32_t *)((uint8_t *)metaBuf.contents + ci * 16);
                    mp[0] = (uint32_t)n;
                    mp[1] = (uint32_t)((ga + start) % 16 == 0);
                    [rs addAllocation:st];
                    [at setAddress:ga + start atIndex:0];
                    [at setAddress:st.gpuAddress atIndex:1];
                    [at setAddress:metaBuf.gpuAddress + ci * 16 atIndex:2];
                    [keep addObject:at];
                    [encoded addObject:@[b, @(start), @(n), st, at]];
                }
                if (encoded.count) {
                    [rs commit];
                    [(id<MTL4CommandBuffer>)cbo useResidencySet:rs];
                    changedEnc = YES;
                    [m setComputePipelineState:pso];
                    for (NSArray *item in encoded) {
                        id<MTLBuffer> b = item[0];
                        NSUInteger start = [item[1] unsignedLongValue], n = [item[2] unsignedLongValue];
                        id<MTLBuffer> st = item[3];
                        id<MTL4ArgumentTable> at = item[4];
                        [m setArgumentTable:at];
                        [m dispatchThreadgroups:MTLSizeMake(((n + 15) / 16 + tg - 1) / tg, 1, 1)
                          threadsPerThreadgroup:MTLSizeMake(tg, 1, 1)];
                        NSArray *group = mtl4_outside(e, b, start, start + n) ? @[@(-1)] : (t_icb_group ?: e->group);
                        [done addObject:mtl4_gsnap_entry(e, seq, b, start, st, n, group, extra, keep)];
                    }
                    [m barrierAfterEncoderStages:MTLStageDispatch
                             beforeEncoderStages:MTLStageDispatch
                               visibilityOptions:MTL4VisibilityOptionDevice];
                    barrierDone = YES;
                }
            }
        }
    } @catch (NSException *ex) {
        fprintf(stderr, "[mtlrec] a Metal 4 GPU snapshot could not be encoded: %s\n", ex.reason.UTF8String ?: "?");
    } @finally {
        if (changedEnc) mtl4_restore_enc(enc, e, table, done.count && !barrierDone);
        t_ours = prev_ours;
        t_depth--;
    }
    for (NSArray *p in plans) lost += [p[2] unsignedLongLongValue];
    for (NSArray *g in done) lost -= [g[4] unsignedLongLongValue];
    LOCK;
    g_gpu_inflight -= lost;
    if (done.count) { [e->cb->gsnaps addObjectsFromArray:done]; m4_gsnaps_mark_locked(e->cb); }
    UNLOCK;
}
// `n` uint32 at GPU address `addr` (indirect arguments) when their encode-time bytes are final;
// callers touch the buffer after snapshotting the command's own bindings.
static const uint32_t *mtl4_args_info(id enc, uint64_t addr, NSUInteger n, id<MTLBuffer> *outBuf, NSUInteger *outOff) {
    uint64_t base = 0;
    id<MTLBuffer> b = lookup_gpu_address(addr, &base);
    if (!b) return NULL;
    RecEnc *e = enc_state(enc);
    BOOL final = !is_dirty(b) && !waits_pending() && !enqueued_ahead(e ? e->cb : nil)
                 && cpu_visible(b) && n <= b.length / 4 && (addr - base) <= b.length - 4 * n;
    if (!final) return NULL;
    if (outBuf) *outBuf = b;
    if (outOff) *outOff = (NSUInteger)(addr - base);
    return (const uint32_t *)((const uint8_t *)b.contents + (addr - base));
}
static void mtl4_indirect(id enc, uint64_t addr, MTLSize tpt, BOOL threads) {
    id<MTLBuffer> ib = nil;
    NSUInteger ioff = 0;
    NSUInteger n = threads ? 6 : 3;
    uint64_t base = 0;
    id<MTLBuffer> ab = lookup_gpu_address(addr, &base);
    if (ab) emit_indirect_read(enc, @"indirect_args", ab, (NSUInteger)(addr - base), 4 * n);
    const uint32_t *g = mtl4_args_info(enc, addr, n, &ib, &ioff);
    if (!g) {
        t_ind4 = addr;            // copied on the GPU (record_dispatch_state, mtl4_copy)
        t_ind4_threads = threads;
        mtl4_dispatch(enc, @"indirect", MTLSizeMake(0, 0, 0), tpt, @"indirect(unresolved)");
        t_ind4 = 0;
        RecEnc *e = enc_state(enc);
        if (e && ab) touch(e->cb, ab);
    } else {
        uint32_t gv[6] = {0};
        int gsup = guard_suppress_push();
        memcpy(gv, g, 4 * n);
        guard_suppress_pop(gsup);
        uint64_t h = snap_hash((const uint8_t *)gv, 4 * n);
        t_seq_out = -1;
        mtl4_dispatch(enc, threads ? @"threads" : @"threadgroups", MTLSizeMake(gv[0], gv[1], gv[2]),
                      threads ? MTLSizeMake(gv[3], gv[4], gv[5]) : tpt, @"indirect(resolved-at-encode)");
        RecEnc *e = enc_state(enc);
        if (e && e->cb && ib && t_seq_out >= 0) {
            NSArray *c = @[@(t_seq_out), wbox(ib), @(ioff), @(4 * n), @(h), @"*indirect*"];
            LOCK; [e->cb->checks addObject:c]; UNLOCK;
        }
        if (e && (ib ?: ab)) touch(e->cb, ib ?: ab);
    }
}
static NSArray *mtl4_execute(id enc, id icb, NSRange rg, NSString *how) {
    RecEnc *e = enc_state(enc);
    if (!mtl4_recorded(e)) return nil;
    NSArray *icbSeqs = nil;
    @autoreleasepool {
        __attribute__((objc_precise_lifetime)) NSString *w = mtl4_bind(enc, e);
        t_m4 = w;
        icbSeqs = execute_icb(enc, icb, rg, how);
        t_m4 = nil;
    }
    return icbSeqs;
}

MTLREC_INTERNAL void hook_device_mtl4(Class c) {
    Class oc = NSClassFromString(@"MTL4CommitOptions");
    if (oc) hook_mtl4_commit_options_class(oc);
    HOOK(c, "newMTL4CommandQueue", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (r) mtl4_queue_created((__bridge id)r);
        LEAVE; return r;
    });
    HOOK(c, "newMTL4CommandQueueWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (r) mtl4_queue_created((__bridge id)r);
        LEAVE; return r;
    });
    HOOK(c, "newCommandBuffer", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (r) hook_mtl4_cb_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newCommandAllocator", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (r) hook_mtl4_allocator_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newCommandAllocatorWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (r) hook_mtl4_allocator_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newArgumentTableWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (r) hook_mtl4_table_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newCompilerWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (r) hook_mtl4_compiler_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newArchiveWithURL:error:", ^void *(id self, NSURL *url, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, url, err);
        if (outer && r) {
            id arch = (__bridge id)r;
            hook_mtl4_archive_class(object_getClass(arch));
            if (url.path.length) {
                objc_setAssociatedObject(arch, kArchPath, url.path, OBJC_ASSOCIATION_COPY_NONATOMIC);
                manifest_library(url.path);
            }
        }
        LEAVE; return r;
    });
    HOOK(c, "newBufferWithLength:options:placementSparsePageSize:", ^void *(id self, NSUInteger len, MTLResourceOptions opt, NSInteger ps) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, MTLResourceOptions, NSInteger))_o)(self, _s, len, opt, ps);
        if (outer && r) register_buffer((__bridge id)r);
        LEAVE; return r;
    });
    HOOK(c, "newTensorWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) {
            id t = (__bridge id)r;
            register_tensor_buffers(t);
            register_rid_kind(t, RID_OTHER);
        }
        LEAVE; return r;
    });
    HOOK(c, "newTensorWithDescriptor:attachments:error:", ^void *(id self, id desc, id att, void *err) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, id, void *))_o)(self, _s, desc, att, err);
        if (outer && r) {
            id t = (__bridge id)r;
            register_tensor_buffers(t);
            register_rid_kind(t, RID_OTHER);
        }
        LEAVE; return r;
    });
}

static void hook_mtl4_commit_options_class(Class c) {
    CLAIM_GUARD(@"mtl4_commit_options", c);
    HOOK(c, "addFeedbackHandler:", ^void(id self, void (^blk)(id)) {
        ENTER(_n);
        void (^pass)(id) = blk;
        if (outer && blk) {
            RecM4Opt *o = m4_opt_state(self);
            LOCK;
            if (!o->pending) o->pending = [RecM4Batch new];
            RecM4Batch *batch = o->pending;
            UNLOCK;
            void (^copy)(id) = [blk copy];
            pass = ^(id fb) {
                atomic_fetch_add(&g_handlers, 1);
                t_depth++;
                NSArray *committed = nil;
                LOCK;
                committed = batch->cbs;
                UNLOCK;
                NSError *err = [fb respondsToSelector:@selector(error)] ? [fb error] : nil;
                NSInteger st = err ? MTLCommandBufferStatusError : MTLCommandBufferStatusCompleted;
                NSDictionary *errInfo = error_info(err);
                for (RecCB *s in committed) {
                    if (g_guard) guard_unprotect_cb(s->cbid, (int)st);
                    emit_host_wait_once(s, st, errInfo, @"feedback_handler");
                }
                if (g_guard) mtl4_unprotect_completed();
                t_depth--;
                atomic_fetch_sub(&g_handlers, 1);
                AS_PROGRAM(copy(fb));
            };
        }
        ((void (*)(id, SEL, void (^)(id)))_o)(self, _s, pass);
        LEAVE;
    });
}

static void hook_mtl4_queue_class(Class c) {
    CLAIM_GUARD(@"mtl4_queue", c);
    HOOK(c, "commit:count:", ^void(id self, const __unsafe_unretained id *cbs, NSUInteger n) {
        ENTER(_n);
        if (outer) {
            RecQ *rq = objc_getAssociatedObject(self, kState);
            pthread_mutex_lock(&g_commit_lock);
            NSArray *list = mtl4_committing(self, rq, cbs, n);
            if (rq) os_unfair_lock_lock(&rq->lock);
            int gsup = guard_suppress_push();
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, cbs, n);
            guard_suppress_pop(gsup);
            if (rq) { mtl4_committed(self, rq, list); os_unfair_lock_unlock(&rq->lock); }
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, cbs, n);
        }
        LEAVE;
    });
    HOOK(c, "commit:count:options:", ^void(id self, const __unsafe_unretained id *cbs, NSUInteger n, id opt) {
        ENTER(_n);
        if (outer) {
            RecQ *rq = objc_getAssociatedObject(self, kState);
            pthread_mutex_lock(&g_commit_lock);
            NSArray *list = mtl4_committing(self, rq, cbs, n);
            if (opt && n > 0) {
                RecM4Opt *o = objc_getAssociatedObject(opt, kM4Opt);
                if (o) {
                    LOCK;
                    RecM4Batch *b = o->pending;
                    o->pending = nil;
                    if (b) b->cbs = list;
                    UNLOCK;
                }
            }
            if (rq) os_unfair_lock_lock(&rq->lock);
            int gsup = guard_suppress_push();
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger, id))_o)(self, _s, cbs, n, opt);
            guard_suppress_pop(gsup);
            if (rq) { mtl4_committed(self, rq, list); os_unfair_lock_unlock(&rq->lock); }
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger, id))_o)(self, _s, cbs, n, opt);
        }
        LEAVE;
    });
    HOOK(c, "signalEvent:value:", ^void(id self, id ev, uint64_t v) {
        ENTER(_n);
        if (outer && ev) {
            pthread_mutex_lock(&g_commit_lock);
            emit(@{@"ev": @"q_signal", @"q": @(obj_uid(self)), @"event": @(obj_uid(ev)), @"value": @(v)});
            ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, v);
            pthread_mutex_unlock(&g_commit_lock);
        } else {
            ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, v);
        }
        LEAVE;
    });
    HOOK(c, "waitForEvent:value:", ^void(id self, id ev, uint64_t v) {
        ENTER(_n);
        if (outer && ev) {
            pthread_mutex_lock(&g_commit_lock);
            BOOL shared = [ev respondsToSelector:@selector(signaledValue)];
            if (shared) { LOCK; [g_waits addObject:make_wait(ev, v, nil)]; UNLOCK; }
            emit(@{@"ev": @"q_wait", @"q": @(obj_uid(self)), @"event": @(obj_uid(ev)), @"value": @(v)});
            RecQ *rq = shared ? nil : objc_getAssociatedObject(self, kState);
            if (rq) os_unfair_lock_lock(&rq->lock);
            ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, v);
            if (rq && rq->ev) {
                uint64_t sv = ++rq->value;
                BOOL prev_ours = t_ours; t_ours = YES;
                [(id<MTL4CommandQueue>)self signalEvent:rq->ev value:sv];
                t_ours = prev_ours;
                os_unfair_lock_unlock(&rq->lock);
                LOCK; [g_waits addObject:make_wait(rq->ev, sv, nil)]; UNLOCK;
            } else if (rq) os_unfair_lock_unlock(&rq->lock);
            pthread_mutex_unlock(&g_commit_lock);
        } else ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, ev, v);
        LEAVE;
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

@implementation RecMLEnc @end

static void hook_mtl4_ml_encoder_class(Class c) {
    CLAIM_GUARD(@"mtl4_ml_encoder", c);
    HOOK(c, "setPipelineState:", ^void(id self, id pso) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) {
                uint64_t pid = pso ? obj_uid(pso) : 0;
                NSString *lbl = nil;
                if (pso && [pso respondsToSelector:@selector(label)]) {
                    lbl = ((id (*)(id, SEL))objc_msgSend)(pso, @selector(label));
                }
                NSString *clean = [lbl isKindOfClass:[NSString class]] ? lbl : nil;
                os_unfair_lock_lock(&st->lock);
                st->pipeid = pid;
                st->pipeLabel = clean;
                os_unfair_lock_unlock(&st->lock);
            }
        }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        LEAVE;
    });
    HOOK(c, "setArgumentTable:", ^void(id self, id tbl) {
        ENTER(_n);
        if (outer) {
            if (tbl) hook_mtl4_table_class(object_getClass(tbl));
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) {
                uint64_t tid = tbl ? obj_uid(tbl) : 0;
                RecAT *ats = tbl ? at_state(tbl) : nil;
                os_unfair_lock_lock(&st->lock);
                st->argtable = tid;
                st->at = ats;
                os_unfair_lock_unlock(&st->lock);
            }
        }
        ((void (*)(id, SEL, id))_o)(self, _s, tbl);
        LEAVE;
    });
    HOOK(c, "dispatchNetworkWithIntermediatesHeap:", ^void(id self, id heap) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            RecCB *cb = nil;
            RecAT *ats = nil;
            uint64_t cbid = 0, encid = 0, pid = 0, tid = 0;
            NSString *lbl = @"";
            if (st) {
                cb = st->cb;
                cbid = st->cbid;
                encid = st->encid;
                os_unfair_lock_lock(&st->lock);
                pid = st->pipeid;
                tid = st->argtable;
                ats = st->at;
                lbl = st->pipeLabel ?: @"";
                os_unfair_lock_unlock(&st->lock);
            }
            NSMutableArray *bufRefs = [NSMutableArray array];
            if (ats) {
                uint64_t addrs[MAXB] = {0};
                NSDictionary *tRids = nil, *rRids = nil;
                LOCK;
                for (int i = 0; i < MAXB; i++) addrs[i] = ats->addr[i];
                if (ats->texRids.count) tRids = [ats->texRids copy];
                if (ats->resRids.count) rRids = [ats->resRids copy];
                UNLOCK;
                NSMutableSet *seen = [NSMutableSet set];
                void (^addBuf)(id<MTLBuffer>) = ^(id<MTLBuffer> b) {
                    if (!b) return;
                    register_buffer(b);
                    if (cb) touch(cb, b);
                    NSString *bid = buf_id(b);
                    if (![seen containsObject:bid]) {
                        [seen addObject:bid];
                        [bufRefs addObject:bref(b)];
                    }
                };
                for (int i = 0; i < MAXB; i++) {
                    if (!addrs[i]) continue;
                    uint64_t base = 0;
                    id<MTLBuffer> b = lookup_gpu_address(addrs[i], &base);
                    if (b) addBuf(b);
                }
                for (NSNumber *idxKey in tRids) {
                    id obj = lookup_rid_kind([tRids[idxKey] unsignedLongLongValue], RID_TEX);
                    if (!obj || ![obj conformsToProtocol:@protocol(MTLTexture)]) continue;
                    id tb = texture_buffer((id<MTLTexture>)obj);
                    if (tb) addBuf(tb);
                    else {
                        id<MTLTexture> rt = root_tex((id<MTLTexture>)obj);
                        if (rt) [bufRefs addObject:tex_ref(rt)];
                    }
                }
                for (NSNumber *idxKey in rRids) {
                    id obj = lookup_rid_kind([rRids[idxKey] unsignedLongLongValue], RID_OTHER);
                    if (!obj) continue;
                    id<MTLBuffer> pb = res_backing_buf(obj, NULL);
                    if (pb) addBuf(pb);
                    @try {
                        if ([obj respondsToSelector:@selector(auxiliaryPlanes)]) {
                            id raw = ((id (*)(id, SEL))objc_msgSend)(obj, @selector(auxiliaryPlanes));
                            if ([raw isKindOfClass:[NSArray class]]) {
                                for (id ap in (NSArray *)raw) {
                                    id ab = [ap respondsToSelector:@selector(buffer)] ? [ap buffer] : nil;
                                    if (ab && [ab conformsToProtocol:@protocol(MTLBuffer)]) addBuf((id<MTLBuffer>)ab);
                                }
                            }
                        }
                    } @catch (NSException *ex) {}
                }
            }
            uint64_t hid = heap ? obj_uid(heap) : 0;
            NSMutableDictionary *ev = [@{
                @"ev": @"ml_dispatch", @"cb": @(cbid), @"enc": @(encid),
                @"pipeline": @(pid), @"label": lbl, @"arg_table": @(tid), @"heap": @(hid),
            } mutableCopy];
            if (bufRefs.count) ev[@"bufs"] = bufRefs;
            emit(ev);
            write_line(&g_meta, @{@"phase": @"ml_dispatch", @"cb": @(cbid), @"enc": @(encid),
                                  @"pipeline": @(pid), @"label": lbl, @"arg_table": @(tid), @"heap": @(hid)});
        }
        ((void (*)(id, SEL, id))_o)(self, _s, heap);
        LEAVE;
    });
    HOOK(c, "endEncoding", ^void(id self) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"end", @"enc": @(st->encid)});
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "barrierAfterEncoderStages:beforeEncoderStages:visibilityOptions:", ^void(id self, NSUInteger after, NSUInteger before, NSUInteger vis) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"barrier", @"enc": @(st->encid), @"cb": @(st->cbid),
                           @"after": @(after), @"before": @(before), @"vis": @(vis)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, after, before, vis);
        LEAVE;
    });
    HOOK(c, "barrierAfterQueueStages:beforeStages:visibilityOptions:", ^void(id self, NSUInteger afterQ, NSUInteger before, NSUInteger vis) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"q_barrier", @"enc": @(st->encid), @"cb": @(st->cbid),
                           @"kind": @"consumer", @"after": @(afterQ), @"before": @(before), @"vis": @(vis)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, afterQ, before, vis);
        LEAVE;
    });
    HOOK(c, "barrierAfterStages:beforeQueueStages:visibilityOptions:", ^void(id self, NSUInteger after, NSUInteger beforeQ, NSUInteger vis) {
        ENTER(_n);
        if (outer) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"q_barrier", @"enc": @(st->encid), @"cb": @(st->cbid),
                           @"kind": @"producer", @"after": @(after), @"before": @(beforeQ), @"vis": @(vis)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, after, beforeQ, vis);
        LEAVE;
    });
    HOOK(c, "updateFence:afterEncoderStages:", ^void(id self, id f, NSUInteger after) {
        ENTER(_n);
        if (outer && f) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"fence_update", @"enc": @(st->encid), @"cb": @(st->cbid),
                           @"fence": @(obj_uid(f)), @"stages": @(after)});
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, after);
        LEAVE;
    });
    HOOK(c, "waitForFence:beforeEncoderStages:", ^void(id self, id f, NSUInteger before) {
        ENTER(_n);
        if (outer && f) {
            RecMLEnc *st = objc_getAssociatedObject(self, kState);
            if (st) emit(@{@"ev": @"fence_wait", @"enc": @(st->encid), @"cb": @(st->cbid),
                           @"fence": @(obj_uid(f)), @"stages": @(before)});
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, before);
        LEAVE;
    });
}

static void mtl4_ml_encoder_created(id enc, id cb) {
    if (!enc) return;
    hook_mtl4_ml_encoder_class(object_getClass(enc));
    RecCB *s = cb ? objc_getAssociatedObject(cb, kState) : nil;
    RecMLEnc *st = [RecMLEnc new];
    st->lock = OS_UNFAIR_LOCK_INIT;
    st->cb = s;
    st->cbid = s ? s->cbid : 0;
    st->encid = obj_uid(enc);
    objc_setAssociatedObject(enc, kState, st, OBJC_ASSOCIATION_RETAIN);
    emit(@{@"ev": @"enc", @"enc": @(st->encid), @"cb": @(st->cbid), @"kind": @"ml", @"concurrent": @NO, @"mtl4": @YES});
}

static NSString *mtl4_render_bind(RecRenderEnc *e, uint32_t activeStages) {
    if (!e) return nil;
    id ats[5] = {nil};
    BOOL atTexFresh[5] = {NO};
    uint64_t atPsoTexGen[5] = {0};
    os_unfair_lock_lock(&e->lock);
    for (int st = 0; st < 5; st++) {
        ats[st] = e->m4at[st];
        atTexFresh[st] = e->m4atTexFresh[st];
        atPsoTexGen[st] = e->m4atPsoTexGen[st];
    }
    os_unfair_lock_unlock(&e->lock);

    id stageBufs[5][MAXB] = {{0}};
    uint64_t stageBufUids[5][MAXB] = {{0}};
    NSUInteger stageOffs[5][MAXB] = {{0}};
    NSUInteger stageStrides[5][MAXB];
    RecTexSubres stageTex[5][MAXT] = {{{0}}};
    BOOL stageTexFresh[5][MAXT] = {{0}};
    uint64_t stageAccelUids[5][MAXB] = {{0}};
    BOOL stageAccelUntracked[5][MAXB] = {{0}};
    NSMutableDictionary *stageAccels = nil;
    BOOL anyTex = NO;
    BOOL unknownAddr = NO;

    for (int st = 0; st < 5; st++) {
        for (int i = 0; i < MAXB; i++) stageStrides[st][i] = NOSTRIDE;
        if (!(activeStages & (1u << st))) continue;
        RecAT *a = (RecAT *)ats[st];
        if (!a) continue;
        uint64_t addrs[MAXB] = {0};
        NSUInteger strides[MAXB];
        uint64_t slotGen[MAXT] = {0};
        NSDictionary *tRids = nil, *rRids = nil;
        LOCK;
        for (int i = 0; i < MAXB; i++) { addrs[i] = a->addr[i]; strides[i] = a->strides[i]; }
        memcpy(slotGen, a->texSlotGen, sizeof(slotGen));
        if (a->texRids.count) tRids = [a->texRids copy];
        if (a->resRids.count) rRids = [a->resRids copy];
        UNLOCK;
        for (int i = 0; i < MAXB; i++) {
            stageStrides[st][i] = strides[i];
            if (!addrs[i]) continue;
            uint64_t base = 0;
            id<MTLBuffer> b = lookup_gpu_address(addrs[i], &base);
            if (b) {
                stageBufs[st][i] = b;
                stageBufUids[st][i] = buf_pend_key_existing(b);
                stageOffs[st][i] = (NSUInteger)(addrs[i] - base);
            } else {
                unknownAddr = YES;
            }
        }
        for (NSNumber *idxKey in tRids) {
            NSUInteger idx = idxKey.unsignedIntegerValue;
            if (idx >= MAXT) continue;
            id obj = lookup_rid_kind([tRids[idxKey] unsignedLongLongValue], RID_TEX);
            if (obj && [obj conformsToProtocol:@protocol(MTLTexture)]) {
                RecTexSubres sr = resolve_tex_subres((id<MTLTexture>)obj);
                if (sr.uid) {
                    stageTex[st][idx] = sr;
                    stageTexFresh[st][idx] = atTexFresh[st] || (slotGen[idx] > atPsoTexGen[st]);
                    anyTex = YES;
                }
            }
        }
        for (NSNumber *idxKey in rRids) {
            NSUInteger idx = idxKey.unsignedIntegerValue;
            if (idx >= MAXB) continue;
            id accel = lookup_rid_kind([rRids[idxKey] unsignedLongLongValue], RID_ACCEL);
            if (accel) {
                stageAccelUids[st][idx] = (uint64_t)obj_uid(accel);
                stageAccelUntracked[st][idx] = is_res_untracked(accel);
                LOCK;
                NSDictionary *cd = objc_getAssociatedObject(accel, kAccelDesc);
                UNLOCK;
                if (!stageAccels) stageAccels = [NSMutableDictionary dictionary];
                NSString *sk = [NSString stringWithFormat:@"%d:%lu", st, (unsigned long)idx];
                stageAccels[sk] = cd ?: @{@"kind": @"unknown"};
            }
        }
    }

    os_unfair_lock_lock(&e->lock);
    for (int i = 0; i < MAXB; i++) {
        e->vbufs[i] = stageBufs[0][i]; e->vbuf_uids[i] = stageBufUids[0][i]; e->voffs[i] = stageOffs[0][i]; e->vstrides[i] = stageStrides[0][i]; e->vbytes[i] = nil; e->vnil[i] = NO;
        e->fbufs[i] = stageBufs[1][i]; e->fbuf_uids[i] = stageBufUids[1][i]; e->foffs[i] = stageOffs[1][i]; e->fbytes[i] = nil; e->fnil[i] = NO;
        e->obufs[i] = stageBufs[2][i]; e->obuf_uids[i] = stageBufUids[2][i]; e->ooffs[i] = stageOffs[2][i]; e->obytes[i] = nil; e->onil[i] = NO;
        e->mbufs[i] = stageBufs[3][i]; e->mbuf_uids[i] = stageBufUids[3][i]; e->moffs[i] = stageOffs[3][i]; e->mbytes[i] = nil; e->mnil[i] = NO;
        e->tbufs[i] = stageBufs[4][i]; e->tbuf_uids[i] = stageBufUids[4][i]; e->toffs[i] = stageOffs[4][i]; e->tbytes[i] = nil; e->tnil[i] = NO;
    }
    e->hasTextures = anyTex;
    memcpy(e->rtexSubres, stageTex, sizeof(e->rtexSubres));
    memcpy(e->rtexFresh, stageTexFresh, sizeof(e->rtexFresh));
    memcpy(e->accelUids, stageAccelUids, sizeof(e->accelUids));
    memcpy(e->accelUntracked, stageAccelUntracked, sizeof(e->accelUntracked));
    e->rtAccels = stageAccels;
    os_unfair_lock_unlock(&e->lock);
    return unknownAddr ? @"unknown-gpu-address(unsupported)" : nil;
}

static void hook_mtl4_render_encoder_class(Class c) {
    CLAIM_GUARD(@"mtl4_render_encoder", c);
    HOOK(c, "setRenderPipelineState:", ^void(id self, id pso) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                os_unfair_lock_lock(&e->lock);
                if (e->pso && pso != e->pso) {
                    memset(e->rtexFresh, 0, sizeof(e->rtexFresh));
                    LOCK;
                    for (int st = 0; st < 5; st++) {
                        e->m4atTexFresh[st] = NO;
                        RecAT *a = (RecAT *)e->m4at[st];
                        e->m4atPsoTexGen[st] = a ? a->texGen : 0;
                    }
                    UNLOCK;
                }
                e->pso = pso;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        LEAVE;
    });
    HOOK(c, "setArgumentTable:atStages:", ^void(id self, id tbl, NSUInteger stages) {
        ENTER(_n);
        if (outer) {
            if (tbl) hook_mtl4_table_class(object_getClass(tbl));
            RecAT *ats = tbl ? at_state(tbl) : nil;
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                const NSUInteger stageBits[5] = {
                    MTLRenderStageVertex, MTLRenderStageFragment,
                    MTLRenderStageObject, MTLRenderStageMesh, MTLRenderStageTile
                };
                os_unfair_lock_lock(&e->lock);
                for (int st = 0; st < 5; st++) {
                    if (!(stages & stageBits[st])) continue;
                    if (e->m4at[st] == ats && !e->m4atTexFresh[st]) {
                        continue;
                    }
                    e->m4at[st] = ats;
                    e->m4atTexFresh[st] = (ats != nil);
                    e->m4atPsoTexGen[st] = 0;
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, tbl, stages);
        LEAVE;
    });
    HOOK(c, "setViewport:", ^void(id self, MTLViewport vp) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) { os_unfair_lock_lock(&e->lock); e->viewport = vp; e->hasViewport = YES; os_unfair_lock_unlock(&e->lock); }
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
            if (e) { os_unfair_lock_lock(&e->lock); e->cullMode = mode; e->hasCullMode = YES; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, NSUInteger))_o)(self, _s, mode);
        LEAVE;
    });
    HOOK(c, "setFrontFacingWinding:", ^void(id self, NSUInteger winding) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) { os_unfair_lock_lock(&e->lock); e->frontFacingWinding = winding; e->hasWinding = YES; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, NSUInteger))_o)(self, _s, winding);
        LEAVE;
    });
    HOOK(c, "setColorStoreAction:atIndex:", ^void(id self, NSUInteger act, NSUInteger idx) {
        ENTER(_n);
        if (outer) render_set_color_store_action(self, act, idx);
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, act, idx);
        LEAVE;
    });
    HOOK(c, "setDepthStoreAction:", ^void(id self, NSUInteger act) {
        ENTER(_n);
        if (outer) render_set_depth_store_action(self, act);
        ((void (*)(id, SEL, NSUInteger))_o)(self, _s, act);
        LEAVE;
    });
    HOOK(c, "setStencilStoreAction:", ^void(id self, NSUInteger act) {
        ENTER(_n);
        if (outer) render_set_stencil_store_action(self, act);
        ((void (*)(id, SEL, NSUInteger))_o)(self, _s, act);
        LEAVE;
    });
    HOOK(c, "setColorAttachmentMap:", ^void(id self, id mapping) {
        ENTER(_n);
        if (outer) render_set_color_attachment_map(self, mapping);
        ((void (*)(id, SEL, id))_o)(self, _s, mapping);
        LEAVE;
    });
    HOOK(c, "setThreadgroupMemoryLength:offset:atIndex:", ^void(id self, NSUInteger len, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                e->tgmem[idx] = len; e->tgoff[idx] = off; e->tgset[idx] = YES;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, len, off, idx);
        LEAVE;
    });
    HOOK(c, "drawPrimitives:vertexStart:vertexCount:", ^void(id self, NSUInteger pt, NSUInteger vs, NSUInteger vc) {
        ENTER(_n);
        if (outer) {
            NSString *note = mtl4_render_bind(render_enc_state(self), REC_STAGES_REGULAR);
            record_render_draw_ex(self, @"primitives", pt, vs, vc, 1, 0, 0, 0, 0, nil, 0, NSUIntegerMax,
                                  MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), note);
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, pt, vs, vc);
        LEAVE;
    });
    HOOK(c, "drawPrimitives:vertexStart:vertexCount:instanceCount:", ^void(id self, NSUInteger pt, NSUInteger vs, NSUInteger vc, NSUInteger ic) {
        ENTER(_n);
        if (outer) {
            NSString *note = mtl4_render_bind(render_enc_state(self), REC_STAGES_REGULAR);
            record_render_draw_ex(self, @"primitives", pt, vs, vc, ic, 0, 0, 0, 0, nil, 0, NSUIntegerMax,
                                  MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), note);
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, pt, vs, vc, ic);
        LEAVE;
    });
    HOOK(c, "drawPrimitives:vertexStart:vertexCount:instanceCount:baseInstance:", ^void(id self, NSUInteger pt, NSUInteger vs, NSUInteger vc, NSUInteger ic, NSUInteger bi) {
        ENTER(_n);
        if (outer) {
            NSString *note = mtl4_render_bind(render_enc_state(self), REC_STAGES_REGULAR);
            record_render_draw_ex(self, @"primitives", pt, vs, vc, ic, 0, bi, 0, 0, nil, 0, NSUIntegerMax,
                                  MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), note);
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, pt, vs, vc, ic, bi);
        LEAVE;
    });
    HOOK(c, "drawPrimitives:indirectBuffer:", ^void(id self, NSUInteger pt, uint64_t indAddr) {
        ENTER(_n);
        if (outer) {
            (void)mtl4_render_bind(render_enc_state(self), REC_STAGES_REGULAR);
            uint64_t base = 0;
            id<MTLBuffer> ab = indAddr ? lookup_gpu_address(indAddr, &base) : nil;
            if (ab) emit_indirect_read(self, @"indirect_args", ab, (NSUInteger)(indAddr - base), 16);
            render_bump_draw_stages(self, REC_STAGES_REGULAR);
        }
        ((void (*)(id, SEL, NSUInteger, uint64_t))_o)(self, _s, pt, indAddr);
        LEAVE;
    });
    HOOK(c, "drawIndexedPrimitives:indexCount:indexType:indexBuffer:indexBufferLength:",
         ^void(id self, NSUInteger pt, NSUInteger icnt, NSUInteger itype, uint64_t idxAddr, NSUInteger idxLen) {
        ENTER(_n);
        if (outer) {
            NSString *note = mtl4_render_bind(render_enc_state(self), REC_STAGES_REGULAR);
            uint64_t base = 0;
            id<MTLBuffer> ibuf = idxAddr ? lookup_gpu_address(idxAddr, &base) : nil;
            if (idxAddr && !ibuf && !note) note = @"unknown-gpu-address(unsupported)";
            NSUInteger ioff = ibuf ? (NSUInteger)(idxAddr - base) : 0;
            record_render_draw_ex(self, @"indexed", pt, 0, 0, 1, 0, 0, icnt, itype, ibuf, ioff, idxLen,
                                  MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), note);
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, uint64_t, NSUInteger))_o)(self, _s, pt, icnt, itype, idxAddr, idxLen);
        LEAVE;
    });
    HOOK(c, "drawIndexedPrimitives:indexCount:indexType:indexBuffer:indexBufferLength:instanceCount:",
         ^void(id self, NSUInteger pt, NSUInteger icnt, NSUInteger itype, uint64_t idxAddr, NSUInteger idxLen, NSUInteger inst) {
        ENTER(_n);
        if (outer) {
            NSString *note = mtl4_render_bind(render_enc_state(self), REC_STAGES_REGULAR);
            uint64_t base = 0;
            id<MTLBuffer> ibuf = idxAddr ? lookup_gpu_address(idxAddr, &base) : nil;
            if (idxAddr && !ibuf && !note) note = @"unknown-gpu-address(unsupported)";
            NSUInteger ioff = ibuf ? (NSUInteger)(idxAddr - base) : 0;
            record_render_draw_ex(self, @"indexed", pt, 0, 0, inst, 0, 0, icnt, itype, ibuf, ioff, idxLen,
                                  MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), note);
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, uint64_t, NSUInteger, NSUInteger))_o)(self, _s, pt, icnt, itype, idxAddr, idxLen, inst);
        LEAVE;
    });
    HOOK(c, "drawIndexedPrimitives:indexCount:indexType:indexBuffer:indexBufferLength:instanceCount:baseVertex:baseInstance:",
         ^void(id self, NSUInteger pt, NSUInteger icnt, NSUInteger itype, uint64_t idxAddr, NSUInteger idxLen,
               NSUInteger inst, NSInteger bv, NSUInteger bi) {
        ENTER(_n);
        if (outer) {
            NSString *note = mtl4_render_bind(render_enc_state(self), REC_STAGES_REGULAR);
            uint64_t base = 0;
            id<MTLBuffer> ibuf = idxAddr ? lookup_gpu_address(idxAddr, &base) : nil;
            if (idxAddr && !ibuf && !note) note = @"unknown-gpu-address(unsupported)";
            NSUInteger ioff = ibuf ? (NSUInteger)(idxAddr - base) : 0;
            record_render_draw_ex(self, @"indexed", pt, 0, 0, inst, bv, bi, icnt, itype, ibuf, ioff, idxLen,
                                  MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), MTLSizeMake(0, 0, 0), note);
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger, uint64_t, NSUInteger, NSUInteger, NSInteger, NSUInteger))_o)(
            self, _s, pt, icnt, itype, idxAddr, idxLen, inst, bv, bi);
        LEAVE;
    });
    HOOK(c, "drawIndexedPrimitives:indexType:indexBuffer:indexBufferLength:indirectBuffer:",
         ^void(id self, NSUInteger pt, NSUInteger itype, uint64_t idxAddr, NSUInteger idxLen, uint64_t indAddr) {
        ENTER(_n);
        if (outer) {
            (void)mtl4_render_bind(render_enc_state(self), REC_STAGES_REGULAR);
            uint64_t base = 0;
            id<MTLBuffer> ab = indAddr ? lookup_gpu_address(indAddr, &base) : nil;
            if (ab) emit_indirect_read(self, @"indirect_args", ab, (NSUInteger)(indAddr - base), 20);
            render_bump_draw_stages(self, REC_STAGES_REGULAR);
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, uint64_t, NSUInteger, uint64_t))_o)(self, _s, pt, itype, idxAddr, idxLen, indAddr);
        LEAVE;
    });
    HOOK(c, "drawMeshThreadgroups:threadsPerObjectThreadgroup:threadsPerMeshThreadgroup:",
         ^void(id self, MTLSize g, MTLSize ot, MTLSize mt) {
        ENTER(_n);
        if (outer) {
            NSString *note = mtl4_render_bind(render_enc_state(self), REC_STAGES_MESH);
            record_render_draw_ex(self, @"mesh_threadgroups", 0, 0, 0, 1, 0, 0, 0, 0, nil, 0, NSUIntegerMax, g, ot, mt, note);
        }
        ((void (*)(id, SEL, MTLSize, MTLSize, MTLSize))_o)(self, _s, g, ot, mt);
        LEAVE;
    });
    HOOK(c, "drawMeshThreads:threadsPerObjectThreadgroup:threadsPerMeshThreadgroup:",
         ^void(id self, MTLSize g, MTLSize ot, MTLSize mt) {
        ENTER(_n);
        if (outer) {
            NSString *note = mtl4_render_bind(render_enc_state(self), REC_STAGES_MESH);
            record_render_draw_ex(self, @"mesh_threads", 0, 0, 0, 1, 0, 0, 0, 0, nil, 0, NSUIntegerMax, g, ot, mt, note);
        }
        ((void (*)(id, SEL, MTLSize, MTLSize, MTLSize))_o)(self, _s, g, ot, mt);
        LEAVE;
    });
    HOOK(c, "drawMeshThreadgroupsWithIndirectBuffer:threadsPerObjectThreadgroup:threadsPerMeshThreadgroup:",
         ^void(id self, uint64_t indAddr, MTLSize ot, MTLSize mt) {
        ENTER(_n);
        if (outer) {
            (void)mtl4_render_bind(render_enc_state(self), REC_STAGES_MESH);
            uint64_t base = 0;
            id<MTLBuffer> ab = indAddr ? lookup_gpu_address(indAddr, &base) : nil;
            if (ab) emit_indirect_read(self, @"indirect_args", ab, (NSUInteger)(indAddr - base), 12);
            if (mt.width > 0 && mt.height > 0 && mt.depth > 0) render_bump_draw_stages(self, REC_STAGES_MESH);
        }
        ((void (*)(id, SEL, uint64_t, MTLSize, MTLSize))_o)(self, _s, indAddr, ot, mt);
        LEAVE;
    });
    HOOK(c, "dispatchThreadsPerTile:", ^void(id self, MTLSize sz) {
        ENTER(_n);
        if (outer) {
            NSString *note = mtl4_render_bind(render_enc_state(self), REC_STAGES_TILE);
            record_tile_dispatch_ex(self, sz, note);
        }
        ((void (*)(id, SEL, MTLSize))_o)(self, _s, sz);
        LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:withRange:", ^void(id self, id icb, NSRange rg) {
        ENTER(_n);
        if (outer) {
            (void)mtl4_render_bind(render_enc_state(self), REC_STAGES_RENDER);
            render_execute_icb(self, icb, rg, @"range");
        }
        ((void (*)(id, SEL, id, NSRange))_o)(self, _s, icb, rg);
        LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:indirectBuffer:", ^void(id self, id icb, uint64_t indAddr) {
        ENTER(_n);
        if (outer) {
            (void)mtl4_render_bind(render_enc_state(self), REC_STAGES_RENDER);
            uint64_t base = 0;
            id<MTLBuffer> ib = indAddr ? lookup_gpu_address(indAddr, &base) : nil;
            render_execute_icb_indirect(self, icb, ib, ib ? (NSUInteger)(indAddr - base) : 0);
        }
        ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, icb, indAddr);
        LEAVE;
    });
    HOOK(c, "barrierAfterEncoderStages:beforeEncoderStages:visibilityOptions:",
         ^void(id self, NSUInteger after, NSUInteger before, NSUInteger vis) {
        ENTER(_n);
        if (outer && g_events_on) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                long cbid = e->cb ? e->cb->cbid : 0;
                NSUInteger scope = 0;
                if (@available(macOS 26.0, *)) {
                    if (vis & (MTL4VisibilityOptionDevice | MTL4VisibilityOptionResourceAlias)) {
                        scope = MTLBarrierScopeBuffers | MTLBarrierScopeTextures | MTLBarrierScopeRenderTargets;
                    }
                }
                emit(@{@"ev": @"render_barrier", @"cb": @(cbid), @"enc": @(e->eid),
                       @"scope": @(scope), @"res": @[],
                       @"after": @(after), @"before": @(before), @"vis": @(vis)});
                emit(@{@"ev": @"barrier", @"cb": @(cbid), @"enc": @(e->eid),
                       @"after": @(after), @"before": @(before), @"vis": @(vis)});
            }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, after, before, vis);
        LEAVE;
    });
    HOOK(c, "barrierAfterQueueStages:beforeStages:visibilityOptions:",
         ^void(id self, NSUInteger afterQ, NSUInteger before, NSUInteger vis) {
        ENTER(_n);
        if (outer && g_events_on) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) emit(@{@"ev": @"q_barrier", @"enc": @(e->eid), @"cb": @(e->cb ? e->cb->cbid : 0),
                          @"kind": @"consumer", @"after": @(afterQ), @"before": @(before), @"vis": @(vis)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, afterQ, before, vis);
        LEAVE;
    });
    HOOK(c, "barrierAfterStages:beforeQueueStages:visibilityOptions:",
         ^void(id self, NSUInteger after, NSUInteger beforeQ, NSUInteger vis) {
        ENTER(_n);
        if (outer && g_events_on) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) emit(@{@"ev": @"q_barrier", @"enc": @(e->eid), @"cb": @(e->cb ? e->cb->cbid : 0),
                          @"kind": @"producer", @"after": @(after), @"before": @(beforeQ), @"vis": @(vis)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, after, beforeQ, vis);
        LEAVE;
    });
    HOOK(c, "updateFence:afterEncoderStages:", ^void(id self, id f, NSUInteger after) {
        ENTER(_n);
        if (outer && g_events_on && f) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) emit(@{@"ev": @"fence_update", @"enc": @(e->eid), @"cb": @(e->cb ? e->cb->cbid : 0),
                          @"fence": @(obj_uid(f)), @"stages": @(after)});
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, after);
        LEAVE;
    });
    HOOK(c, "waitForFence:beforeEncoderStages:", ^void(id self, id f, NSUInteger before) {
        ENTER(_n);
        if (outer && g_events_on && f) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) emit(@{@"ev": @"fence_wait", @"enc": @(e->eid), @"cb": @(e->cb ? e->cb->cbid : 0),
                          @"fence": @(obj_uid(f)), @"stages": @(before)});
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, before);
        LEAVE;
    });
    HOOK(c, "endEncoding", ^void(id self) {
        ENTER(_n);
        if (outer && g_events_on) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) emit(@{@"ev": @"end", @"enc": @(e->eid), @"cb": @(e->cb ? e->cb->cbid : 0)});
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
}

static void mtl4_render_encoder_created(id enc, id cb, id desc) {
    if (!enc) return;
    RecCB *rcb = cb ? objc_getAssociatedObject(cb, kState) : nil;
    if (!rcb) {
        note_unsupported(@"Metal 4 render work on a command buffer begun outside the recorder's hooks: not recorded");
        return;
    }
    RecRenderEnc *e = [RecRenderEnc new];
    e->cb = rcb;
    e->cbObj = cb;
    e->mtl4 = YES;
    LOCK;
    e->eid = ++g_objid;
    e->firstDrawClean = !rcb->opaque;
    UNLOCK;
    e->lock = OS_UNFAIR_LOCK_INIT;
    e->used = [NSHashTable hashTableWithOptions:NSPointerFunctionsWeakMemory | NSPointerFunctionsObjectPointerPersonality];
    e->usedUsage = [NSMutableDictionary dictionary];
    e->usedHeaps = [NSHashTable hashTableWithOptions:NSPointerFunctionsWeakMemory | NSPointerFunctionsObjectPointerPersonality];
    for (int i = 0; i < MAXB; i++) e->vstrides[i] = NOSTRIDE;
    NSMutableArray *atts = g_events_on ? [NSMutableArray array] : nil;
    if (desc) {
        e->passInfo = render_pass_info(desc);
        if (@available(macOS 26.0, *)) {
            @try {
                MTL4RenderPassDescriptor *rpd = (MTL4RenderPassDescriptor *)desc;
                if ([rpd respondsToSelector:@selector(tileWidth)]) e->passTileWidth = rpd.tileWidth;
                if ([rpd respondsToSelector:@selector(tileHeight)]) e->passTileHeight = rpd.tileHeight;
                if ([rpd respondsToSelector:@selector(imageblockSampleLength)]) e->imageblockSampleLength = rpd.imageblockSampleLength;
                MTLRenderPassColorAttachmentDescriptorArray *cas = [rpd respondsToSelector:@selector(colorAttachments)]
                    ? rpd.colorAttachments : nil;
                for (NSUInteger i = 0; cas && i < 8; i++) {
                    MTLRenderPassColorAttachmentDescriptor *ca = cas[i];
                    id<MTLTexture> tex = ca ? ca.texture : nil;
                    id tb = tex ? texture_buffer(tex) : nil;
                    if (tb && e->cb) touch(e->cb, tb);
                    if (ca) {
                        NSDictionary *ad = render_pass_att_dict(ca, [NSString stringWithFormat:@"color%lu", (unsigned long)i]);
                        if (ad) {
                            e->colorAtts[i] = ad;
                            if (atts) [atts addObject:ad];
                        }
                    }
                }
                MTLRenderPassDepthAttachmentDescriptor *da = [rpd respondsToSelector:@selector(depthAttachment)]
                    ? rpd.depthAttachment : nil;
                id<MTLTexture> dtex = da ? da.texture : nil;
                id dtb = dtex ? texture_buffer(dtex) : nil;
                if (dtb && e->cb) touch(e->cb, dtb);
                if (da) {
                    NSDictionary *ad = render_pass_att_dict(da, @"depth");
                    if (ad) {
                        e->depthAtt = ad;
                        if (atts) [atts addObject:ad];
                    }
                }
                MTLRenderPassStencilAttachmentDescriptor *sa = [rpd respondsToSelector:@selector(stencilAttachment)]
                    ? rpd.stencilAttachment : nil;
                id<MTLTexture> stex = sa ? sa.texture : nil;
                id stb = stex ? texture_buffer(stex) : nil;
                if (stb && e->cb) touch(e->cb, stb);
                if (sa) {
                    NSDictionary *ad = render_pass_att_dict(sa, @"stencil");
                    if (ad) {
                        e->stencilAtt = ad;
                        if (atts) [atts addObject:ad];
                    }
                }
            } @catch (NSException *ex) {}
        }
    }
    if (g_events_on) {
        long cbid = e->cb ? e->cb->cbid : 0;
        emit(@{@"ev": @"enc", @"enc": @(e->eid), @"cb": @(cbid), @"kind": @"render", @"concurrent": @NO, @"mtl4": @1});
        emit(@{@"ev": @"render_pass", @"cb": @(cbid), @"enc": @(e->eid), @"attachments": atts ?: @[], @"mtl4": @1});
    }
    render_enc_set_state(enc, e);
    hook_mtl4_render_encoder_class(object_getClass(enc));
    if (e->cb) opaque_encoder(cb, @"render");
}

static void hook_mtl4_cb_class(Class c) {
    CLAIM_GUARD(@"mtl4_commandbuffer", c);
    HOOK(c, "beginCommandBufferWithAllocator:", ^void(id self, id alloc) {
        ENTER(_n);
        if (outer) mtl4_cb_begin(self, alloc);
        ((void (*)(id, SEL, id))_o)(self, _s, alloc);
        LEAVE;
    });
    HOOK(c, "beginCommandBufferWithAllocator:options:", ^void(id self, id alloc, id opt) {
        ENTER(_n);
        if (outer) mtl4_cb_begin(self, alloc);
        ((void (*)(id, SEL, id, id))_o)(self, _s, alloc, opt);
        LEAVE;
    });
    HOOK(c, "computeCommandEncoder", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (outer && r) mtl4_encoder_created((__bridge id)r, self);
        LEAVE; return r;
    });
    HOOK(c, "machineLearningCommandEncoder", ^void *(id self) {
        ENTER(_n);
        void *r = ((IMP_o)_o)(self, _s);
        if (outer && r) {
            note_unsupported(@"MTL4MachineLearningCommandEncoder (its GPU work is not recorded)");
            if (objc_getAssociatedObject(self, kState)) opaque_encoder(self, @"ml");
            mtl4_ml_encoder_created((__bridge id)r, self);
        }
        LEAVE; return r;
    });
    HOOK(c, "renderCommandEncoderWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) mtl4_render_encoder_created((__bridge id)r, self, desc);
        LEAVE; return r;
    });
    HOOK(c, "renderCommandEncoderWithDescriptor:options:", ^void *(id self, id desc, NSUInteger opt) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger))_o)(self, _s, desc, opt);
        if (outer && r) mtl4_render_encoder_created((__bridge id)r, self, desc);
        LEAVE; return r;
    });
    HOOK(c, "useResidencySet:", ^void(id self, id rs) {
        ENTER(_n);
        if (outer && rs && objc_getAssociatedObject(self, kState)) cb_use_rset(self, rs);
        ((void (*)(id, SEL, id))_o)(self, _s, rs);
        LEAVE;
    });
    HOOK(c, "useResidencySets:count:", ^void(id self, const __unsafe_unretained id *rss, NSUInteger n) {
        ENTER(_n);
        if (outer && rss && objc_getAssociatedObject(self, kState))
            for (NSUInteger i = 0; i < n; i++) if (rss[i]) cb_use_rset(self, rss[i]);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rss, n);
        LEAVE;
    });
    if (@available(macOS 26.0, *)) {
        HOOK(c, "resolveCounterHeap:withRange:intoBuffer:waitFence:updateFence:",
             ^void(id self, id heap, NSRange rg, MTL4BufferRange dst, id wf, id uf) {
            ENTER(_n);
            if (outer) {
                RecCB *cb = objc_getAssociatedObject(self, kState);
                if (cb) {
                    uint64_t base = 0;
                    id<MTLBuffer> b = dst.bufferAddress ? lookup_gpu_address(dst.bufferAddress, &base) : nil;
                    if (b) touch(cb, b);
                    else opaque_encoder(self, @"counter_resolve");
                }
            }
            ((void (*)(id, SEL, id, NSRange, MTL4BufferRange, id, id))_o)(self, _s, heap, rg, dst, wf, uf);
            LEAVE;
        });
    }
}

static void hook_mtl4_table_class(Class c) {
    CLAIM_GUARD(@"mtl4_argument_table", c);
    HOOK(c, "setAddress:atIndex:", ^void(id self, uint64_t a, NSUInteger idx) {
        ENTER(_n);
        if (outer) at_address(self, a, NOSTRIDE, idx);
        ((void (*)(id, SEL, uint64_t, NSUInteger))_o)(self, _s, a, idx);
        LEAVE;
    });
    HOOK(c, "setAddress:attributeStride:atIndex:", ^void(id self, uint64_t a, NSUInteger st, NSUInteger idx) {
        ENTER(_n);
        if (outer) at_address(self, a, st, idx);
        ((void (*)(id, SEL, uint64_t, NSUInteger, NSUInteger))_o)(self, _s, a, st, idx);
        LEAVE;
    });
    HOOK(c, "setResource:atBufferIndex:", ^void(id self, MTLResourceID r, NSUInteger idx) {
        ENTER(_n);
        if (outer) at_resource(self, 0, r._impl, idx);
        ((void (*)(id, SEL, MTLResourceID, NSUInteger))_o)(self, _s, r, idx);
        LEAVE;
    });
    HOOK(c, "setTexture:atIndex:", ^void(id self, MTLResourceID r, NSUInteger idx) {
        ENTER(_n);
        if (outer) at_resource(self, 1, r._impl, idx);
        ((void (*)(id, SEL, MTLResourceID, NSUInteger))_o)(self, _s, r, idx);
        LEAVE;
    });
    HOOK(c, "setSamplerState:atIndex:", ^void(id self, MTLResourceID r, NSUInteger idx) {
        ENTER(_n);
        if (outer) at_resource(self, 2, r._impl, idx);
        ((void (*)(id, SEL, MTLResourceID, NSUInteger))_o)(self, _s, r, idx);
        LEAVE;
    });
}

static void hook_mtl4_encoder_class(Class c) {
    CLAIM_GUARD(@"mtl4_compute_encoder", c);
    hook_texture_blits(c);
    hook_icb_blits(c);
    HOOK(c, "setComputePipelineState:", ^void(id self, id pso) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e) e->pso = pso; }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        ENC_LEAVE;
    });
    HOOK(c, "setArgumentTable:", ^void(id self, id t) {
        ENC_ENTER(_n);
        if (outer) {
            objc_setAssociatedObject(self, kAT, at_state(t), OBJC_ASSOCIATION_RETAIN);
            objc_setAssociatedObject(self, kATObj, t, OBJC_ASSOCIATION_RETAIN);
        }
        ((void (*)(id, SEL, id))_o)(self, _s, t);
        ENC_LEAVE;
    });
    HOOK(c, "setThreadgroupMemoryLength:atIndex:", ^void(id self, NSUInteger len, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e && idx < MAXB) { e->tgmem[idx] = len; e->tgset[idx] = YES; } }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, len, idx);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreads:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) mtl4_dispatch(self, @"threads", g, t, nil);
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreadgroups:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) mtl4_dispatch(self, @"threadgroups", g, t, nil);
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        ENC_LEAVE;
    });
    HOOK(c, "endEncoding", ^void(id self) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            if (e && e->cb) {
                LOCK;
                if (e->cb->activeM4Eid == e->eid) e->cb->activeM4Eid = 0;
                UNLOCK;
            }
            enc_event(self, @"end", nil);
        }
        ((void (*)(id, SEL))_o)(self, _s);
        ENC_LEAVE;
    });
    HOOK(c, "barrierAfterEncoderStages:beforeEncoderStages:visibilityOptions:", ^void(id self, NSUInteger after, NSUInteger before, NSUInteger vis) {
        ENC_ENTER(_n);
        if (outer) {
            mtl4_barrier(enc_state(self), after, before, vis);
            enc_event(self, @"barrier", @{@"after": @(after), @"before": @(before), @"vis": @(vis)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, after, before, vis);
        ENC_LEAVE;
    });
    HOOK(c, "barrierAfterQueueStages:beforeStages:visibilityOptions:", ^void(id self, NSUInteger afterQ, NSUInteger before, NSUInteger vis) {
        ENC_ENTER(_n);
        if (outer)
            enc_event(self, @"q_barrier", @{@"kind": @"consumer", @"after": @(afterQ), @"before": @(before), @"vis": @(vis)});
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, afterQ, before, vis);
        ENC_LEAVE;
    });
    HOOK(c, "barrierAfterStages:beforeQueueStages:visibilityOptions:", ^void(id self, NSUInteger after, NSUInteger beforeQ, NSUInteger vis) {
        ENC_ENTER(_n);
        if (outer)
            enc_event(self, @"q_barrier", @{@"kind": @"producer", @"after": @(after), @"before": @(beforeQ), @"vis": @(vis)});
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, after, beforeQ, vis);
        ENC_LEAVE;
    });
    HOOK(c, "updateFence:afterEncoderStages:", ^void(id self, id f, NSUInteger after) {
        ENC_ENTER(_n);
        if (outer && f) enc_event(self, @"fence_update", @{@"fence": @(obj_uid(f)), @"stages": @(after)});
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, after);
        ENC_LEAVE;
    });
    HOOK(c, "waitForFence:beforeEncoderStages:", ^void(id self, id f, NSUInteger before) {
        ENC_ENTER(_n);
        if (outer && f) enc_event(self, @"fence_wait", @{@"fence": @(obj_uid(f)), @"stages": @(before)});
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, before);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreadgroupsWithIndirectBuffer:threadsPerThreadgroup:", ^void(id self, uint64_t a, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) mtl4_indirect(self, a, t, NO);
        ((void (*)(id, SEL, uint64_t, MTLSize))_o)(self, _s, a, t);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreadsWithIndirectBuffer:", ^void(id self, uint64_t a) {
        ENC_ENTER(_n);
        if (outer) mtl4_indirect(self, a, MTLSizeMake(0, 0, 0), YES);
        ((void (*)(id, SEL, uint64_t))_o)(self, _s, a);
        ENC_LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:withRange:", ^void(id self, id icb, NSRange rg) {
        ENC_ENTER(_n);
        if (outer) (void)mtl4_execute(self, icb, rg, @"range");
        ((void (*)(id, SEL, id, NSRange))_o)(self, _s, icb, rg);
        ENC_LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:indirectBuffer:", ^void(id self, id icb, uint64_t a) {
        ENC_ENTER(_n);
        if (outer) {
            uint64_t base = 0;
            id<MTLBuffer> ab = lookup_gpu_address(a, &base);
            if (ab) emit_indirect_read(self, @"icb_range", ab, (NSUInteger)(a - base), 8);
            id<MTLBuffer> ib = nil;
            NSUInteger ioff = 0;
            RecICB *s = icb_state(icb);
            const uint32_t *r = mtl4_args_info(self, a, 2, &ib, &ioff);     // location, length
            BOOL resolved = NO;
            if (r && s) {
                uint32_t rv[2];
                int gsup = guard_suppress_push();
                memcpy(rv, r, 8);
                guard_suppress_pop(gsup);
                if (rv[0] <= s->maxCount && rv[1] <= s->maxCount - rv[0] && rv[1] > 0) {
                    uint64_t h = snap_hash((const uint8_t *)rv, 8);
                    NSArray *icbSeqs = mtl4_execute(self, icb, NSMakeRange(rv[0], rv[1]), @"indirect-range");
                    RecEnc *e = enc_state(self);
                    if (e && e->cb && ib && icbSeqs.count) {
                        LOCK;
                        for (NSNumber *sq in icbSeqs)
                            [e->cb->checks addObject:@[sq, wbox(ib), @(ioff), @(8), @(h), @"*indirect*"]];
                        UNLOCK;
                    }
                    if (e && (ib ?: ab)) touch(e->cb, ib ?: ab);
                    resolved = YES;
                }
            }
            if (!resolved) {
                if (ab) {
                    RecEnc *e = enc_state(self);
                    if (mtl4_recorded(e)) {
                        @autoreleasepool {
                            __attribute__((objc_precise_lifetime)) NSString *w = mtl4_bind(self, e);
                            t_m4 = w;
                            execute_icb_pending(self, icb, ab, (NSUInteger)(a - base));
                            t_m4 = nil;
                        }
                        touch(e->cb, ab);
                    }
                } else {
                    note_unsupported(@"executeCommandsInBuffer with a GPU-written range (not recorded)");
                }
            }
        }
        ((void (*)(id, SEL, id, uint64_t))_o)(self, _s, icb, a);
        ENC_LEAVE;
    });
    // ---- the copy and fill commands Metal 4 folds into the compute encoder
    HOOK(c, "copyFromBuffer:sourceOffset:toBuffer:destinationOffset:size:", ^void(id self, id src, NSUInteger so, id dst, NSUInteger dof, NSUInteger sz) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            mtl4_blit_op(e);
            if (src) { register_buffer(src); if (e) touch_read(e->cb, src); }
            if (dst) { register_buffer(dst); if (e) touch(e->cb, dst); }
            if (g_events_on) enc_event(self, @"blit", @{@"op": @"copy", @"src": bref(src), @"src_off": @(so),
                                                        @"dst": bref(dst), @"dst_off": @(dof), @"size": @(sz)});
        }
        ((void (*)(id, SEL, id, NSUInteger, id, NSUInteger, NSUInteger))_o)(self, _s, src, so, dst, dof, sz);
        ENC_LEAVE;
    });
    HOOK(c, "fillBuffer:range:value:", ^void(id self, id buf, NSRange rg, uint8_t v) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            mtl4_blit_op(e);
            if (buf) { register_buffer(buf); if (e) touch(e->cb, buf); }
            if (g_events_on) enc_event(self, @"blit", @{@"op": @"fill", @"dst": bref(buf), @"dst_off": @(rg.location),
                                                        @"size": @(rg.length), @"value": @(v)});
        }
        ((void (*)(id, SEL, id, NSRange, uint8_t))_o)(self, _s, buf, rg, v);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTensor:sourceOrigin:sourceDimensions:toTensor:destinationOrigin:destinationDimensions:",
         ^void(id self, id src, id so, id sd, id dst, id dor, id dd) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, 0, 0);
        ((void (*)(id, SEL, id, id, id, id, id, id))_o)(self, _s, src, so, sd, dst, dor, dd);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTensor:sourceOrigin:sourceDimensions:sourcePlane:toTensor:destinationOrigin:destinationDimensions:destinationPlane:",
         ^void(id self, id src, id so, id sd, NSInteger sp, id dst, id dor, id dd, NSInteger dp) {
        ENC_ENTER(_n);
        if (outer) blit_copy_tensor_planes(self, src, sp, dst, dp);
        ((void (*)(id, SEL, id, id, id, NSInteger, id, id, id, NSInteger))_o)(self, _s, src, so, sd, sp, dst, dor, dd, dp);
        ENC_LEAVE;
    });
    // ---- acceleration structure build/refit/copy folded into MTL4ComputeCommandEncoder
    if (@available(macOS 26.0, *)) {
        void (^touch_accel_stage)(id, MTL4BufferRange, id<MTLBuffer> *, NSUInteger *, NSUInteger *) =
            ^(id encObj, MTL4BufferRange scratch, id<MTLBuffer> *outBuf, NSUInteger *outOff, NSUInteger *outLen) {
            RecEnc *e = enc_state(encObj);
            id<MTLBuffer> sb = nil;
            NSUInteger soff = 0;
            NSUInteger slen = (scratch.length != UINT64_MAX && scratch.length > 0) ? (NSUInteger)scratch.length : 0;
            if (scratch.bufferAddress) {
                uint64_t base = 0;
                sb = lookup_gpu_address(scratch.bufferAddress, &base);
                if (sb) {
                    soff = (NSUInteger)(scratch.bufferAddress - base);
                    if (e) touch(e->cb, sb);
                }
            }
            if (outBuf) *outBuf = sb;
            if (outOff) *outOff = soff;
            if (outLen) *outLen = slen;
            if (e) {
                LOCK; [e->group addObject:@(-1)]; e->m4stages |= MTLStageAccelerationStructure; UNLOCK;
            }
        };
        HOOK(c, "buildAccelerationStructure:descriptor:scratchBuffer:",
             ^void(id self, id accel, id desc, MTL4BufferRange scratch) {
            ENC_ENTER(_n);
            if (outer) {
                record_accel_build(accel, desc);
                id<MTLBuffer> sb = nil; NSUInteger soff = 0, slen = 0;
                touch_accel_stage(self, scratch, &sb, &soff, &slen);
                if (g_events_on) {
                    RecEnc *e = enc_state(self);
                    emit_accel_op_ex(e && e->cb ? e->cb->cbid : 0, e ? e->eid : 0,
                                     @"build", accel, nil, desc, sb, soff, slen);
                }
            }
            ((void (*)(id, SEL, id, id, MTL4BufferRange))_o)(self, _s, accel, desc, scratch);
            ENC_LEAVE;
        });
        HOOK(c, "refitAccelerationStructure:descriptor:destination:scratchBuffer:",
             ^void(id self, id src, id desc, id dst, MTL4BufferRange scratch) {
            ENC_ENTER(_n);
            if (outer) {
                record_accel_build(dst ?: src, desc);
                id<MTLBuffer> sb = nil; NSUInteger soff = 0, slen = 0;
                touch_accel_stage(self, scratch, &sb, &soff, &slen);
                if (g_events_on) {
                    RecEnc *e = enc_state(self);
                    emit_accel_op_ex(e && e->cb ? e->cb->cbid : 0, e ? e->eid : 0,
                                     @"refit", dst ?: src, src, desc, sb, soff, slen);
                }
            }
            ((void (*)(id, SEL, id, id, id, MTL4BufferRange))_o)(self, _s, src, desc, dst, scratch);
            ENC_LEAVE;
        });
        HOOK(c, "refitAccelerationStructure:descriptor:destination:scratchBuffer:options:",
             ^void(id self, id src, id desc, id dst, MTL4BufferRange scratch, NSUInteger opts) {
            ENC_ENTER(_n);
            if (outer) {
                record_accel_build(dst ?: src, desc);
                id<MTLBuffer> sb = nil; NSUInteger soff = 0, slen = 0;
                touch_accel_stage(self, scratch, &sb, &soff, &slen);
                if (g_events_on) {
                    RecEnc *e = enc_state(self);
                    emit_accel_op_ex(e && e->cb ? e->cb->cbid : 0, e ? e->eid : 0,
                                     @"refit", dst ?: src, src, desc, sb, soff, slen);
                }
            }
            ((void (*)(id, SEL, id, id, id, MTL4BufferRange, NSUInteger))_o)(self, _s, src, desc, dst, scratch, opts);
            ENC_LEAVE;
        });
        HOOK(c, "copyAccelerationStructure:toAccelerationStructure:", ^void(id self, id src, id dst) {
            ENC_ENTER(_n);
            if (outer) {
                if (src && dst) {
                    register_rid_kind(src, RID_ACCEL);
                    register_rid_kind(dst, RID_ACCEL);
                    LOCK;
                    NSDictionary *cd = objc_getAssociatedObject(src, kAccelDesc);
                    objc_setAssociatedObject(dst, kAccelDesc, cd, OBJC_ASSOCIATION_RETAIN);
                    UNLOCK;
                }
                RecEnc *e = enc_state(self);
                if (e) { LOCK; [e->group addObject:@(-1)]; e->m4stages |= MTLStageAccelerationStructure; UNLOCK; }
                if (g_events_on) {
                    emit_accel_op_ex(e && e->cb ? e->cb->cbid : 0, e ? e->eid : 0,
                                     @"copy", dst, src, nil, nil, 0, 0);
                }
            }
            ((void (*)(id, SEL, id, id))_o)(self, _s, src, dst);
            ENC_LEAVE;
        });
        HOOK(c, "copyAndCompactAccelerationStructure:toAccelerationStructure:", ^void(id self, id src, id dst) {
            ENC_ENTER(_n);
            if (outer) {
                if (src && dst) {
                    register_rid_kind(src, RID_ACCEL);
                    register_rid_kind(dst, RID_ACCEL);
                    LOCK;
                    NSDictionary *cd = objc_getAssociatedObject(src, kAccelDesc);
                    objc_setAssociatedObject(dst, kAccelDesc, cd, OBJC_ASSOCIATION_RETAIN);
                    UNLOCK;
                }
                RecEnc *e = enc_state(self);
                if (e) { LOCK; [e->group addObject:@(-1)]; e->m4stages |= MTLStageAccelerationStructure; UNLOCK; }
                if (g_events_on) {
                    emit_accel_op_ex(e && e->cb ? e->cb->cbid : 0, e ? e->eid : 0,
                                     @"compact", dst, src, nil, nil, 0, 0);
                }
            }
            ((void (*)(id, SEL, id, id))_o)(self, _s, src, dst);
            ENC_LEAVE;
        });
        HOOK(c, "writeCompactedAccelerationStructureSize:toBuffer:", ^void(id self, id accel, MTL4BufferRange buf) {
            ENC_ENTER(_n);
            if (outer) {
                if (accel) register_rid_kind(accel, RID_ACCEL);
                touch_accel_stage(self, buf, NULL, NULL, NULL);
            }
            ((void (*)(id, SEL, id, MTL4BufferRange))_o)(self, _s, accel, buf);
            ENC_LEAVE;
        });
    }
}

// ---- MTL4Compiler: library and pipeline provenance
static NSDictionary *mtl4_lib_prov(id desc) {
    NSString *src = nil;
    MTLCompileOptions *o = nil;
    if (@available(macOS 26.0, *)) {
        @try {
            MTL4LibraryDescriptor *ld = (MTL4LibraryDescriptor *)desc;
            src = [ld source];
            o = [ld options];
        } @catch (NSException *ex) {}
    }
    return @{@"library_kind": @"source", @"source": src ?: @"", @"compile_options": compile_options_dict(o)};
}
// Extract provenance for one MTL4 function descriptor (LibraryFunctionDescriptor or SpecializedFunctionDescriptor).
static NSDictionary *mtl4_fn_desc_entry(id fd, BOOL isPrivate, BOOL *complete, NSMutableOrderedSet *libs) {
    id lib = nil;
    NSString *name = nil, *specName = nil;
    MTLFunctionConstantValues *cv = nil;
    if (@available(macOS 26.0, *)) {
        @try {
            if ([fd isKindOfClass:NSClassFromString(@"MTL4SpecializedFunctionDescriptor")]) {
                cv = [(MTL4SpecializedFunctionDescriptor *)fd constantValues];
                if ([fd respondsToSelector:@selector(specializedName)]) specName = [fd specializedName];
                fd = [(MTL4SpecializedFunctionDescriptor *)fd functionDescriptor];
            }
            if ([fd isKindOfClass:NSClassFromString(@"MTL4LibraryFunctionDescriptor")]) {
                lib = [(MTL4LibraryFunctionDescriptor *)fd library];
                name = [(MTL4LibraryFunctionDescriptor *)fd name];
            }
        } @catch (NSException *ex) { lib = nil; }
    }
    if (!lib || !name) { *complete = NO; return nil; }
    NSDictionary *lp = get_prov(lib);
    NSMutableDictionary *e = [NSMutableDictionary dictionary];
    e[@"name"] = specName.length ? specName : name;
    if (specName.length && ![specName isEqualToString:name]) e[@"function"] = name;
    if (isPrivate) e[@"private"] = @YES;
    for (NSString *k in @[@"library_kind", @"library_path", @"library_origin", @"compile_options"])
        if (lp[k]) e[k] = lp[k];
    // Store inline source in linked_functions entries so linked_blob remains self-contained across mtlrec_rotate().
    if ([lp[@"source"] isKindOfClass:[NSString class]]) e[@"source"] = lp[@"source"];
    if ([lp[@"library_path"] isKindOfClass:[NSString class]]) [libs addObject:lp[@"library_path"]];
    if (lp[@"caller_image"]) [libs addObject:lp[@"caller_image"]];
    NSDictionary *consts = resolve_function_constants(nil, lib, name, fcv_snapshot(cv));
    if (consts.count) e[@"function_constants"] = consts;
    if (!e[@"source"] && !e[@"source_blob"] && ![lp[@"library_path"] isKindOfClass:[NSString class]])
        *complete = NO;
    return e;
}
static NSArray *mtl4_pso_source(id desc, BOOL dynamic) {
    id fd = nil, lib = nil;
    MTLFunctionConstantValues *cv = nil;
    NSString *name = nil;
    NSMutableArray *linkedFns = [NSMutableArray array];
    NSMutableDictionary *linkedGroups = [NSMutableDictionary dictionary];
    NSMutableOrderedSet *linkedLibs = [NSMutableOrderedSet orderedSet];
    NSMutableDictionary *popts = [NSMutableDictionary dictionary];
    BOOL hasStaticLink = NO, staticComplete = YES;
    if (@available(macOS 26.0, *)) {
        @try {
            MTL4ComputePipelineDescriptor *cd = (MTL4ComputePipelineDescriptor *)desc;
            fd = [cd computeFunctionDescriptor];
            MTL4StaticLinkingDescriptor *link = [cd staticLinkingDescriptor];
            if ([fd isKindOfClass:NSClassFromString(@"MTL4SpecializedFunctionDescriptor")]) {
                cv = [(MTL4SpecializedFunctionDescriptor *)fd constantValues];
                fd = [(MTL4SpecializedFunctionDescriptor *)fd functionDescriptor];
            }
            if ([fd isKindOfClass:NSClassFromString(@"MTL4LibraryFunctionDescriptor")]) {
                lib = [(MTL4LibraryFunctionDescriptor *)fd library];
                name = [(MTL4LibraryFunctionDescriptor *)fd name];
            }
            if (link) {
                if (link.functionDescriptors.count || link.privateFunctionDescriptors.count || link.groups.count)
                    hasStaticLink = YES;
                for (id lfd in link.functionDescriptors) {
                    NSDictionary *ent = mtl4_fn_desc_entry(lfd, NO, &staticComplete, linkedLibs);
                    if (ent) [linkedFns addObject:ent];
                }
                for (id lfd in link.privateFunctionDescriptors) {
                    NSDictionary *ent = mtl4_fn_desc_entry(lfd, YES, &staticComplete, linkedLibs);
                    if (ent) [linkedFns addObject:ent];
                }
                for (NSString *gk in link.groups) {
                    NSMutableArray *gnames = [NSMutableArray array];
                    for (id gfd in link.groups[gk]) {
                        id cur = gfd;
                        NSString *gn = nil;
                        if ([cur isKindOfClass:NSClassFromString(@"MTL4SpecializedFunctionDescriptor")]) {
                            if ([cur respondsToSelector:@selector(specializedName)]) gn = [cur specializedName];
                            if (!gn.length) cur = [(MTL4SpecializedFunctionDescriptor *)cur functionDescriptor];
                        }
                        if (!gn.length && [cur respondsToSelector:@selector(name)]) gn = [cur name];
                        [gnames addObject:gn ?: @""];
                    }
                    linkedGroups[gk] = gnames;
                }
            }
            if ([cd respondsToSelector:@selector(maxTotalThreadsPerThreadgroup)] && cd.maxTotalThreadsPerThreadgroup > 0)
                popts[@"maxTotalThreadsPerThreadgroup"] = @(cd.maxTotalThreadsPerThreadgroup);
            if ([cd respondsToSelector:@selector(threadGroupSizeIsMultipleOfThreadExecutionWidth)] &&
                cd.threadGroupSizeIsMultipleOfThreadExecutionWidth)
                popts[@"threadGroupSizeIsMultipleOfThreadExecutionWidth"] = @YES;
            if ([cd respondsToSelector:@selector(maxCallStackDepth)]) {
                NSUInteger mcs = ((NSUInteger (*)(id, SEL))objc_msgSend)(cd, @selector(maxCallStackDepth));
                if (mcs > 1) popts[@"maxCallStackDepth"] = @(mcs);
            }
        } @catch (NSException *ex) { lib = nil; }
    }
    if (!lib || !name) return nil;
    NSDictionary *consts = fcv_snapshot(cv);
    NSDictionary *linkInfo = hasStaticLink ? @{
        @"fns": linkedFns, @"groups": linkedGroups, @"libs": linkedLibs.array,
        @"complete": @(staticComplete && !dynamic),
    } : @{};
    return @[lib, name, consts ?: @{}, @(dynamic), linkInfo, popts];
}
static void mtl4_pso_created(id pso, NSArray *src, NSString *img) {
    if (!pso || !src) return;
    id lib = src[0];
    BOOL prev_ours = t_ours;
    t_depth++;
    t_ours = YES;
    id<MTLFunction> fn = [(id<MTLLibrary>)lib newFunctionWithName:src[1]];   // its constants' reflection
    t_ours = prev_ours;
    t_depth--;
    fn_created(fn, lib, src[1], src[2]);
    pso_created(pso, fn, img);
    BOOL dyn = [src[3] boolValue];
    NSDictionary *linkInfo = src.count > 4 ? src[4] : @{};
    NSDictionary *popts = src.count > 5 ? src[5] : @{};
    if (!dyn && !linkInfo.count && !popts.count) return;
    NSMutableDictionary *p = [get_prov(pso) mutableCopy] ?: [NSMutableDictionary dictionary];
    if (popts.count) p[@"pipeline_options"] = popts;
    if (linkInfo.count) {
        NSArray *fns = linkInfo[@"fns"];
        NSDictionary *groups = linkInfo[@"groups"];
        BOOL complete = [linkInfo[@"complete"] boolValue];
        NSMutableDictionary *spec = [NSMutableDictionary dictionaryWithObject:fns forKey:@"linked_functions"];
        if (groups.count) spec[@"linked_groups"] = groups;
        NSData *j = nil;
        if (g_blobs_on) {
            @try {
                j = [NSJSONSerialization dataWithJSONObject:spec options:NSJSONWritingSortedKeys error:nil];
            } @catch (NSException *ex) {
                j = nil;
            }
        }
        long lgen = atomic_load_explicit(&g_gen, memory_order_acquire);
        NSString *bid = j ? store_blob(j.bytes, j.length) : nil;
        if (bid) {
            p[@"linked_blob"] = bid;
            p[@"linked_blob_data"] = j;
            p[@"linked_blob_gen"] = @(lgen);
        } else {
            [p addEntriesFromDictionary:spec];
        }
        if (p[@"code_key"]) {
            NSString *lh = bid ?: json_sha256(spec);
            p[@"code_key"] = lh && [p[@"code_key"] isKindOfClass:[NSString class]]
                ? [p[@"code_key"] stringByAppendingFormat:@"|linked:%@", lh] : [NSNull null];
        }
        p[@"linked_libraries"] = linkInfo[@"libs"] ?: @[];
        p[@"note"] = complete ? @"linked-functions" : @"linked-functions(unsupported)";
        if (!complete) note_unsupported(@"compute pipeline with linkedFunctions that cannot be rebuilt");
    } else if (dyn) {
        note_unsupported(@"compute pipeline with linkedFunctions");
        p[@"note"] = @"linked-functions(unsupported)";
    }
    set_prov(pso, p);
}
static NSDictionary *mtl4_binfn_desc_prov(id desc, NSString *archPath, NSString *img) {
    NSMutableDictionary *p = [NSMutableDictionary dictionary];
    id fd = nil;
    @try {
        if (desc && [desc respondsToSelector:@selector(functionDescriptor)]) fd = [desc functionDescriptor];
    } @catch (NSException *ex) {}
    if (fd) {
        id lib = nil;
        if (@available(macOS 26.0, *)) {
            @try {
                if ([fd isKindOfClass:NSClassFromString(@"MTL4SpecializedFunctionDescriptor")])
                    fd = [(MTL4SpecializedFunctionDescriptor *)fd functionDescriptor];
                if ([fd isKindOfClass:NSClassFromString(@"MTL4LibraryFunctionDescriptor")])
                    lib = [(MTL4LibraryFunctionDescriptor *)fd library];
            } @catch (NSException *ex) {}
        }
        NSDictionary *lp = lib ? get_prov(lib) : nil;
        if (lp) [p addEntriesFromDictionary:lp];
    }
    if (!p[@"library_path"] && archPath.length) {
        p[@"library_kind"] = @"metallib";
        p[@"library_path"] = archPath;
        p[@"library_origin"] = @"MTL4Archive";
    }
    if (img && !p[@"caller_image"]) p[@"caller_image"] = img;
    return p;
}
static void mtl4_binfn_attach(id bfn, NSDictionary *baseProv) {
    if (!bfn) return;
    NSMutableDictionary *p = [baseProv mutableCopy] ?: [NSMutableDictionary dictionary];
    NSString *name = nil;
    @try { name = [(id)bfn name]; } @catch (NSException *ex) {}
    if (name.length) p[@"name"] = name;
    objc_setAssociatedObject(bfn, kBinFnProv, p, OBJC_ASSOCIATION_RETAIN);
}
static void mtl4_binfn_created(id bfn, id desc, NSString *archPath, NSString *img) {
    if (!bfn) return;
    mtl4_binfn_attach(bfn, mtl4_binfn_desc_prov(desc, archPath, img));
}
static void mtl4_archive_pso_created(id pso, id arch, id desc, BOOL dynamic, NSString *img) {
    if (!pso) return;
    NSArray *src = mtl4_pso_source(desc, dynamic);
    if (src) {
        mtl4_pso_created(pso, src, img);
        NSMutableDictionary *p = [get_prov(pso) mutableCopy] ?: [NSMutableDictionary dictionary];
        p[@"binary_archives"] = @1;
        set_prov(pso, p);
        return;
    }
    NSString *archPath = objc_getAssociatedObject(arch, kArchPath);
    NSString *name = nil;
    MTLFunctionConstantValues *cv = nil;
    BOOL hasStaticLink = NO;
    if (@available(macOS 26.0, *)) {
        @try {
            MTL4ComputePipelineDescriptor *cd = (MTL4ComputePipelineDescriptor *)desc;
            id fd = [cd computeFunctionDescriptor];
            if ([fd isKindOfClass:NSClassFromString(@"MTL4SpecializedFunctionDescriptor")]) {
                cv = [(MTL4SpecializedFunctionDescriptor *)fd constantValues];
                fd = [(MTL4SpecializedFunctionDescriptor *)fd functionDescriptor];
            }
            if ([fd respondsToSelector:@selector(name)]) name = [fd name];
            MTL4StaticLinkingDescriptor *link = [cd staticLinkingDescriptor];
            if (link && (link.functionDescriptors.count || link.privateFunctionDescriptors.count || link.groups.count))
                hasStaticLink = YES;
        } @catch (NSException *ex) {}
    }
    NSMutableDictionary *p = [NSMutableDictionary dictionary];
    p[@"kernel"] = name ?: @"";
    p[@"binary_archives"] = @1;
    if (archPath.length) {
        p[@"library_kind"] = @"metallib";
        p[@"library_path"] = archPath;
        p[@"library_origin"] = @"MTL4Archive";
    }
    NSDictionary *rawConsts = fcv_snapshot(cv);
    BOOL unresolvedNamedConst = NO;
    if (rawConsts.count) {
        for (NSString *k in rawConsts) if ([k hasPrefix:@"name:"]) { unresolvedNamedConst = YES; break; }
        p[@"function_constants"] = rawConsts;
    }
    if (img) p[@"caller_image"] = img;
    if (dynamic || hasStaticLink) {
        p[@"note"] = @"linked-functions(unsupported)";
        note_unsupported(@"MTL4Archive compute pipeline with linked functions");
    } else if (unresolvedNamedConst) {
        p[@"note"] = @"named-constants(unsupported)";
        note_unsupported(@"MTL4Archive compute pipeline with unresolved named function constants");
    }
    NSDictionary *ps = pso_pipeline_stats(pso);
    if (ps) p[@"pipeline_stats"] = ps;
    if (g_dedupe_n > 0 || g_max_bytes > 0) p[@"code_key"] = code_key(p) ?: [NSNull null];
    set_prov(pso, p);
    register_pso_rid(pso);
    hook_pso_class(object_getClass(pso));
}
static NSDictionary *mtl4_render_fn_prov(id fd, NSString *archPath, NSString *img) {
    if (!fd) return nil;
    id lib = nil;
    NSString *name = nil;
    MTLFunctionConstantValues *cv = nil;
    if (@available(macOS 26.0, *)) {
        @try {
            if ([fd isKindOfClass:NSClassFromString(@"MTL4SpecializedFunctionDescriptor")]) {
                cv = [(MTL4SpecializedFunctionDescriptor *)fd constantValues];
                fd = [(MTL4SpecializedFunctionDescriptor *)fd functionDescriptor];
            }
            if ([fd isKindOfClass:NSClassFromString(@"MTL4LibraryFunctionDescriptor")]) {
                lib = [(MTL4LibraryFunctionDescriptor *)fd library];
                name = [(MTL4LibraryFunctionDescriptor *)fd name];
            } else if ([fd respondsToSelector:@selector(name)]) {
                name = [fd name];
            }
        } @catch (NSException *ex) {}
    }
    NSMutableDictionary *p = [NSMutableDictionary dictionary];
    NSDictionary *lp = lib ? get_prov(lib) : nil;
    if (lp) [p addEntriesFromDictionary:lp];
    p[@"kernel"] = name ?: @"";
    if (!p[@"library_kind"]) {
        if (archPath.length) {
            p[@"library_kind"] = @"metallib";
            p[@"library_path"] = archPath;
            p[@"library_origin"] = @"MTL4Archive";
        } else {
            p[@"library_kind"] = @"unknown";
        }
    }
    if (!p[@"compile_options"]) p[@"compile_options"] = @{};
    NSDictionary *consts = resolve_function_constants(nil, lib, name, fcv_snapshot(cv));
    p[@"function_constants"] = consts ?: @{};
    if (img && !p[@"caller_image"]) p[@"caller_image"] = img;
    return p;
}

static void mtl4_render_pso_created(id pso, id desc, id basePso, NSString *archPath, NSString *img) {
    if (!pso) return;
    hook_pso_ift_class(object_getClass(pso));
    register_rid_kind(pso, RID_RENDER_PSO);
    if (!desc) return;
    if (@available(macOS 26.0, *)) {
        NSMutableDictionary *p = basePso ? ([get_prov(basePso) mutableCopy] ?: [NSMutableDictionary dictionary])
                                         : [NSMutableDictionary dictionary];
        if ([desc isKindOfClass:NSClassFromString(@"MTL4TileRenderPipelineDescriptor")]) {
            MTL4TileRenderPipelineDescriptor *td = (MTL4TileRenderPipelineDescriptor *)desc;
            p[@"stage"] = @"tile";
            NSDictionary *tp = mtl4_render_fn_prov(td.tileFunctionDescriptor, archPath, img);
            if (tp) {
                p[@"tile_function"] = tp;
                for (NSString *k in @[@"kernel", @"library_kind", @"library_path", @"source",
                                      @"compile_options", @"function_constants", @"caller_image", @"loader_image"])
                    if (tp[k]) p[k] = tp[k];
            }
            NSMutableArray *colors = [NSMutableArray array];
            uint8_t colorWriteMask = 0;
            @try {
                for (NSUInteger i = 0; i < 8; i++) {
                    MTLTileRenderPipelineColorAttachmentDescriptor *ca = td.colorAttachments[i];
                    if (!ca || ca.pixelFormat == MTLPixelFormatInvalid) continue;
                    [colors addObject:@{@"index": @(i), @"pixel_format": @((NSUInteger)ca.pixelFormat)}];
                    // Do not assume every declared tile color attachment is written.
                }
            } @catch (NSException *ex) {}
            NSMutableDictionary *pipe = [NSMutableDictionary dictionary];
            pipe[@"color_attachments"] = colors;
            pipe[@"color_write_mask"] = @(colorWriteMask);
            pipe[@"raster_sample_count"] = @(td.rasterSampleCount ?: 1);
            pipe[@"threadgroup_size_matches_tile_size"] = @(td.threadgroupSizeMatchesTileSize);
            if (td.maxTotalThreadsPerThreadgroup > 0)
                pipe[@"max_total_threads_per_threadgroup"] = @(td.maxTotalThreadsPerThreadgroup);
            p[@"color_write_mask"] = @(colorWriteMask);
            p[@"pipeline"] = pipe;
            if (archPath.length) p[@"binary_archives"] = @1;
            set_prov(pso, p);
            return;
        }
        if ([desc isKindOfClass:NSClassFromString(@"MTL4MeshRenderPipelineDescriptor")]) {
            MTL4MeshRenderPipelineDescriptor *md = (MTL4MeshRenderPipelineDescriptor *)desc;
            p[@"stage"] = @"render";
            NSDictionary *op = mtl4_render_fn_prov(md.objectFunctionDescriptor, archPath, img);
            NSDictionary *mp = mtl4_render_fn_prov(md.meshFunctionDescriptor, archPath, img);
            NSDictionary *fp = mtl4_render_fn_prov(md.fragmentFunctionDescriptor, archPath, img);
            if (op) p[@"object_function"] = op;
            if (mp) p[@"mesh_function"] = mp;
            if (fp) p[@"fragment_function"] = fp;
            NSDictionary *primary = mp ?: (op ?: fp);
            if (primary) {
                for (NSString *k in @[@"kernel", @"library_kind", @"library_path", @"source",
                                      @"compile_options", @"function_constants", @"caller_image", @"loader_image"])
                    if (primary[k]) p[k] = primary[k];
            }
            NSMutableArray *colors = [NSMutableArray array];
            uint8_t colorWriteMask = 0;
            BOOL rasterEnabled = NO, hasFrag = NO;
            @try {
                rasterEnabled = md.isRasterizationEnabled;
                hasFrag = (md.fragmentFunctionDescriptor != nil || p[@"fragment_function"] != nil);
                for (NSUInteger i = 0; i < 8; i++) {
                    MTL4RenderPipelineColorAttachmentDescriptor *ca = md.colorAttachments[i];
                    if (!ca || ca.pixelFormat == MTLPixelFormatInvalid) continue;
                    MTLColorWriteMask wm = ca.writeMask;
                    [colors addObject:@{@"index": @(i), @"pixel_format": @((NSUInteger)ca.pixelFormat), @"write_mask": @((NSUInteger)wm)}];
                    if (rasterEnabled && hasFrag && wm != MTLColorWriteMaskNone) colorWriteMask |= (uint8_t)(1u << i);
                }
            } @catch (NSException *ex) {}
            if (!rasterEnabled || !hasFrag) colorWriteMask = 0;
            NSMutableDictionary *pipe = [NSMutableDictionary dictionary];
            pipe[@"color_attachments"] = colors;
            pipe[@"color_write_mask"] = @(colorWriteMask);
            pipe[@"depth_attachment_pixel_format"] = @0;
            pipe[@"stencil_attachment_pixel_format"] = @0;
            pipe[@"raster_sample_count"] = @(md.rasterSampleCount ?: 1);
            pipe[@"rasterization_enabled"] = @(rasterEnabled);
            pipe[@"payload_memory_length"] = @(md.payloadMemoryLength);
            pipe[@"max_total_threads_per_object_threadgroup"] = @(md.maxTotalThreadsPerObjectThreadgroup);
            pipe[@"max_total_threads_per_mesh_threadgroup"] = @(md.maxTotalThreadsPerMeshThreadgroup);
            p[@"color_write_mask"] = @(colorWriteMask);
            BOOL mappingIdentity = YES;
            @try {
                if ([md respondsToSelector:@selector(colorAttachmentMappingState)]) {
                    mappingIdentity = (md.colorAttachmentMappingState != MTL4LogicalToPhysicalColorAttachmentMappingStateInherited);
                }
            } @catch (NSException *ex) {}
            p[@"color_attachment_mapping_identity"] = @(mappingIdentity);
            p[@"pipeline"] = pipe;
            if (archPath.length) p[@"binary_archives"] = @1;
            set_prov(pso, p);
            return;
        }
        if ([desc isKindOfClass:NSClassFromString(@"MTL4RenderPipelineDescriptor")]) {
            MTL4RenderPipelineDescriptor *rd = (MTL4RenderPipelineDescriptor *)desc;
            p[@"stage"] = @"render";
            NSDictionary *vp = mtl4_render_fn_prov(rd.vertexFunctionDescriptor, archPath, img);
            NSDictionary *fp = mtl4_render_fn_prov(rd.fragmentFunctionDescriptor, archPath, img);
            if (vp) p[@"vertex_function"] = vp;
            if (fp) p[@"fragment_function"] = fp;
            NSDictionary *primary = vp ?: fp;
            if (primary) {
                for (NSString *k in @[@"kernel", @"library_kind", @"library_path", @"source",
                                      @"compile_options", @"function_constants", @"caller_image", @"loader_image"])
                    if (primary[k]) p[k] = primary[k];
            }
            NSDictionary *vd = vertex_descriptor_dict(rd.vertexDescriptor);
            if (vd) p[@"vertex_descriptor"] = vd;
            NSMutableArray *colors = [NSMutableArray array];
            uint8_t colorWriteMask = 0;
            BOOL rasterEnabled = NO, hasFrag = NO;
            @try {
                rasterEnabled = rd.isRasterizationEnabled;
                hasFrag = (rd.fragmentFunctionDescriptor != nil || p[@"fragment_function"] != nil);
                for (NSUInteger i = 0; i < 8; i++) {
                    MTL4RenderPipelineColorAttachmentDescriptor *ca = rd.colorAttachments[i];
                    if (!ca || ca.pixelFormat == MTLPixelFormatInvalid) continue;
                    MTLColorWriteMask wm = ca.writeMask;
                    [colors addObject:@{@"index": @(i), @"pixel_format": @((NSUInteger)ca.pixelFormat), @"write_mask": @((NSUInteger)wm)}];
                    if (rasterEnabled && hasFrag && wm != MTLColorWriteMaskNone) colorWriteMask |= (uint8_t)(1u << i);
                }
            } @catch (NSException *ex) {}
            if (!rasterEnabled || !hasFrag) colorWriteMask = 0;
            NSMutableDictionary *pipe = [NSMutableDictionary dictionary];
            pipe[@"color_attachments"] = colors;
            pipe[@"color_write_mask"] = @(colorWriteMask);
            pipe[@"depth_attachment_pixel_format"] = @0;
            pipe[@"stencil_attachment_pixel_format"] = @0;
            pipe[@"raster_sample_count"] = @(rd.rasterSampleCount ?: 1);
            pipe[@"rasterization_enabled"] = @(rasterEnabled);
            pipe[@"input_primitive_topology"] = @((NSUInteger)rd.inputPrimitiveTopology);
            p[@"color_write_mask"] = @(colorWriteMask);
            BOOL mappingIdentity = YES;
            @try {
                if ([rd respondsToSelector:@selector(colorAttachmentMappingState)]) {
                    mappingIdentity = (rd.colorAttachmentMappingState != MTL4LogicalToPhysicalColorAttachmentMappingStateInherited);
                }
            } @catch (NSException *ex) {}
            p[@"color_attachment_mapping_identity"] = @(mappingIdentity);
            p[@"pipeline"] = pipe;
            if (archPath.length) p[@"binary_archives"] = @1;
            set_prov(pso, p);
        }
    }
}

static void hook_mtl4_archive_class(Class c) {
    CLAIM_GUARD(@"mtl4_archive", c);
    HOOK(c, "newComputePipelineStateWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) mtl4_archive_pso_created((__bridge id)r, self, desc, NO, _img);
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:dynamicLinkingDescriptor:error:", ^void *(id self, id desc, id dl, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, void *))_o)(self, _s, desc, dl, err);
        if (outer && r) mtl4_archive_pso_created((__bridge id)r, self, desc, dl != nil, _img);
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) mtl4_render_pso_created((__bridge id)r, desc, nil, objc_getAssociatedObject(self, kArchPath), _img);
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:dynamicLinkingDescriptor:error:", ^void *(id self, id desc, id dl, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, void *))_o)(self, _s, desc, dl, err);
        if (outer && r) mtl4_render_pso_created((__bridge id)r, desc, nil, objc_getAssociatedObject(self, kArchPath), _img);
        LEAVE; return r;
    });
    HOOK(c, "newBinaryFunctionWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) mtl4_binfn_created((__bridge id)r, desc, objc_getAssociatedObject(self, kArchPath), _img);
        LEAVE; return r;
    });
}
static void hook_mtl4_compiler_class(Class c) {
    CLAIM_GUARD(@"mtl4_compiler", c);
    HOOK(c, "newLibraryWithDescriptor:error:", ^void *(id self, id desc, void *err) {
        ENTER(_n); CALLER;
        void *r = ((IMP_oe)_o)(self, _s, desc, err);
        if (outer && r) lib_created((__bridge id)r, mtl4_lib_prov(desc), _img);
        LEAVE; return r;
    });
    HOOK(c, "newLibraryWithDescriptor:completionHandler:", ^void *(id self, id desc, MTLNewLibraryCompletionHandler h) {
        ENTER(_n); CALLER;
        NSDictionary *p = mtl4_lib_prov(desc);
        MTLNewLibraryCompletionHandler w = ^(id<MTLLibrary> lib, NSError *e) {
            if (lib) lib_created(lib, p, _img);
            AS_PROGRAM(h(lib, e));
        };
        void *r = ((void *(*)(id, SEL, id, id))_o)(self, _s, desc, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newDynamicLibrary:error:", ^void *(id self, id lib, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, lib, err);
        if (outer && r) dylib_created((__bridge id)r, get_prov(lib), nil);
        LEAVE; return r;
    });
    HOOK(c, "newDynamicLibrary:completionHandler:", ^void *(id self, id lib, void (^h)(id, NSError *)) {
        ENTER(_n);
        NSDictionary *lp = get_prov(lib);
        void (^w)(id, NSError *) = ^(id dl, NSError *e) {
            if (dl) dylib_created(dl, lp, nil);
            AS_PROGRAM(h(dl, e));
        };
        void *r = ((void *(*)(id, SEL, id, id))_o)(self, _s, lib, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newDynamicLibraryWithURL:error:", ^void *(id self, NSURL *url, void *err) {
        ENTER(_n);
        void *r = ((IMP_oe)_o)(self, _s, url, err);
        if (outer && r) dylib_created((__bridge id)r, nil, url.path);
        LEAVE; return r;
    });
    HOOK(c, "newDynamicLibraryWithURL:completionHandler:", ^void *(id self, NSURL *url, void (^h)(id, NSError *)) {
        ENTER(_n);
        NSString *path = [url.path copy];
        void (^w)(id, NSError *) = ^(id dl, NSError *e) {
            if (dl) dylib_created(dl, nil, path);
            AS_PROGRAM(h(dl, e));
        };
        void *r = ((void *(*)(id, SEL, id, id))_o)(self, _s, url, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newBinaryFunctionWithDescriptor:compilerTaskOptions:error:", ^void *(id self, id desc, id opt, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, void *))_o)(self, _s, desc, opt, err);
        if (outer && r) mtl4_binfn_created((__bridge id)r, desc, nil, _img);
        LEAVE; return r;
    });
    HOOK(c, "newBinaryFunctionWithDescriptor:compilerTaskOptions:completionHandler:", ^void *(id self, id desc, id opt, void (^h)(id, NSError *)) {
        ENTER(_n); CALLER;
        NSDictionary *bp = outer ? mtl4_binfn_desc_prov(desc, nil, _img) : nil;
        void (^w)(id, NSError *) = ^(id bfn, NSError *e) {
            if (bfn) mtl4_binfn_attach(bfn, bp);
            if (h) AS_PROGRAM(h(bfn, e));
        };
        void *r = ((void *(*)(id, SEL, id, id, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:compilerTaskOptions:error:", ^void *(id self, id desc, id opt, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, void *))_o)(self, _s, desc, opt, err);
        if (outer && r) mtl4_pso_created((__bridge id)r, mtl4_pso_source(desc, NO), _img);
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:dynamicLinkingDescriptor:compilerTaskOptions:error:", ^void *(id self, id desc, id dl, id opt, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, id, void *))_o)(self, _s, desc, dl, opt, err);
        if (outer && r) mtl4_pso_created((__bridge id)r, mtl4_pso_source(desc, dl != nil), _img);
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:compilerTaskOptions:completionHandler:", ^void *(id self, id desc, id opt, MTLNewComputePipelineStateCompletionHandler h) {
        ENTER(_n); CALLER;
        NSArray *src = mtl4_pso_source(desc, NO);
        MTLNewComputePipelineStateCompletionHandler w = ^(id<MTLComputePipelineState> p, NSError *e) {
            mtl4_pso_created(p, src, _img);
            AS_PROGRAM(h(p, e));
        };
        void *r = ((void *(*)(id, SEL, id, id, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newComputePipelineStateWithDescriptor:dynamicLinkingDescriptor:compilerTaskOptions:completionHandler:", ^void *(id self, id desc, id dl, id opt, MTLNewComputePipelineStateCompletionHandler h) {
        ENTER(_n); CALLER;
        NSArray *src = mtl4_pso_source(desc, dl != nil);
        MTLNewComputePipelineStateCompletionHandler w = ^(id<MTLComputePipelineState> p, NSError *e) {
            mtl4_pso_created(p, src, _img);
            AS_PROGRAM(h(p, e));
        };
        void *r = ((void *(*)(id, SEL, id, id, id, id))_o)(self, _s, desc, dl, opt, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:compilerTaskOptions:error:", ^void *(id self, id desc, id opt, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, void *))_o)(self, _s, desc, opt, err);
        if (outer && r) mtl4_render_pso_created((__bridge id)r, desc, nil, nil, _img);
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:dynamicLinkingDescriptor:compilerTaskOptions:error:", ^void *(id self, id desc, id dl, id opt, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, id, void *))_o)(self, _s, desc, dl, opt, err);
        if (outer && r) mtl4_render_pso_created((__bridge id)r, desc, nil, nil, _img);
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateBySpecializationWithDescriptor:pipeline:error:", ^void *(id self, id desc, id basePso, void *err) {
        ENTER(_n); CALLER;
        void *r = ((void *(*)(id, SEL, id, id, void *))_o)(self, _s, desc, basePso, err);
        if (outer && r) mtl4_render_pso_created((__bridge id)r, desc, basePso, nil, _img);
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:compilerTaskOptions:completionHandler:", ^void *(id self, id desc, id opt, MTLNewRenderPipelineStateCompletionHandler h) {
        ENTER(_n); CALLER;
        id dc = outer ? [desc copy] : nil;
        MTLNewRenderPipelineStateCompletionHandler w = ^(id<MTLRenderPipelineState> p, NSError *e) {
            t_depth++;
            if (p) mtl4_render_pso_created(p, dc, nil, nil, _img);
            t_depth--;
            if (h) AS_PROGRAM(h(p, e));
        };
        void *r = ((void *(*)(id, SEL, id, id, id))_o)(self, _s, desc, opt, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateWithDescriptor:dynamicLinkingDescriptor:compilerTaskOptions:completionHandler:", ^void *(id self, id desc, id dl, id opt, MTLNewRenderPipelineStateCompletionHandler h) {
        ENTER(_n); CALLER;
        id dc = outer ? [desc copy] : nil;
        MTLNewRenderPipelineStateCompletionHandler w = ^(id<MTLRenderPipelineState> p, NSError *e) {
            t_depth++;
            if (p) mtl4_render_pso_created(p, dc, nil, nil, _img);
            t_depth--;
            if (h) AS_PROGRAM(h(p, e));
        };
        void *r = ((void *(*)(id, SEL, id, id, id, id))_o)(self, _s, desc, dl, opt, outer ? w : h);
        LEAVE; return r;
    });
    HOOK(c, "newRenderPipelineStateBySpecializationWithDescriptor:pipeline:completionHandler:", ^void *(id self, id desc, id basePso, MTLNewRenderPipelineStateCompletionHandler h) {
        ENTER(_n); CALLER;
        id dc = outer ? [desc copy] : nil;
        MTLNewRenderPipelineStateCompletionHandler w = ^(id<MTLRenderPipelineState> p, NSError *e) {
            t_depth++;
            if (p) mtl4_render_pso_created(p, dc, basePso, nil, _img);
            t_depth--;
            if (h) AS_PROGRAM(h(p, e));
        };
        void *r = ((void *(*)(id, SEL, id, id, id))_o)(self, _s, desc, basePso, outer ? w : h);
        LEAVE; return r;
    });
}
#else
MTLREC_INTERNAL BOOL mtl4_copy(id enc, RecEnc *e, uint64_t addr, NSUInteger words, id seq, NSDictionary *extra) {
    (void)enc; (void)e; (void)addr; (void)words; (void)seq; (void)extra;
    return NO;
}
MTLREC_INTERNAL void encode_mtl4_gpu_snapshots(id enc, RecEnc *e, id seq, NSDictionary *extra) {
    (void)enc; (void)e; (void)seq; (void)extra;
}
MTLREC_INTERNAL void hook_device_mtl4(Class c) { (void)c; }
MTLREC_INTERNAL void mtl4_blit_op(RecEnc *e) { (void)e; }
#endif

// --------------------------------------------------------------------------- shared events
// The program reading a shared event's value (or waiting for it on the CPU) learns that the
// GPU work signalled up to that value has finished. The program setting the value releases GPU
// work that waits for it: CPU work before the call is ordered before that GPU work.
@implementation RecEventSeen @end

MTLREC_INTERNAL void hook_event_class(Class c) {
    CLAIM_GUARD(@"event", c);
    HOOK(c, "setSignaledValue:", ^void(id self, uint64_t v) {
        ENTER(_n);
        if (outer) emit(@{@"ev": @"host_signal", @"event": @(obj_uid(self)), @"value": @(v)});
        ((void (*)(id, SEL, uint64_t))_o)(self, _s, v);
        LEAVE;
    });
    HOOK(c, "signaledValue", ^uint64_t(id self) {
        ENTER(_n);
        uint64_t v = ((uint64_t (*)(id, SEL))_o)(self, _s);
        if (outer && g_events_on) {
            static const void *kSeen = &kSeen;
            RecEventSeen *seen = objc_getAssociatedObject(self, kSeen);
            if (!seen) {
                LOCK;
                seen = objc_getAssociatedObject(self, kSeen);
                if (!seen) {
                    seen = [RecEventSeen new];
                    objc_setAssociatedObject(self, kSeen, seen, OBJC_ASSOCIATION_RETAIN);
                }
                UNLOCK;
            }
            uint64_t ev_uid = obj_uid(self);
            os_unfair_lock_lock(&seen->lock);
            if (!seen->init || seen->val < v) {
                seen->init = YES;
                seen->val = v;
                emit(@{@"ev": @"host_event", @"event": @(ev_uid), @"value": @(v)});
            }
            os_unfair_lock_unlock(&seen->lock);
            if (g_guard) mtl4_unprotect_completed();
        }
        LEAVE; return v;
    });
    HOOK(c, "waitUntilSignaledValue:timeoutMS:", ^BOOL(id self, uint64_t v, uint64_t ms) {
        ENTER(_n);
        BOOL r = ((BOOL (*)(id, SEL, uint64_t, uint64_t))_o)(self, _s, v, ms);
        if (outer && r) {
            if (g_guard) mtl4_unprotect_completed();
            emit(@{@"ev": @"host_event", @"event": @(obj_uid(self)), @"value": @(v)});
        }
        LEAVE; return r;
    });
    HOOK(c, "notifyListener:atValue:block:", ^void(id self, id listener, uint64_t v, MTLSharedEventNotificationBlock block) {
        ENTER(_n);
        MTLSharedEventNotificationBlock pass = block;
        if (outer && !t_ours && block) {
            MTLSharedEventNotificationBlock copy = [block copy];
            pass = ^(id<MTLSharedEvent> ev, uint64_t value) {
                atomic_fetch_add(&g_handlers, 1);
                t_depth++;
                if (g_events_on) {
                    uint64_t seen = value >= v ? value : v;
                    emit(@{@"ev": @"host_event", @"event": @(obj_uid(ev)), @"value": @(seen), @"via": @"notify"});
                }
                t_depth--;
                atomic_fetch_sub(&g_handlers, 1);
                AS_PROGRAM(copy(ev, value));
            };
        }
        ((void (*)(id, SEL, id, uint64_t, MTLSharedEventNotificationBlock))_o)(self, _s, listener, v, pass);
        LEAVE;
    });
}

