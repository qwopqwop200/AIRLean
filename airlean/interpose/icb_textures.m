// icb_textures.m — Indirect command buffers, textures, compute encoder & blit encoder hooks
#import "internal.h"

// --------------------------------------------------------------------------- indirect command buffers
// MTLIndirectCommandBuffer commands are encoded on the CPU through MTLIndirectComputeCommand
// objects (tinygrad's MetalGraph / TinyJit, tinygrad master for every launch) and run later by
// executeCommandsInBuffer:withRange: on a compute encoder. The setters are recorded per
// (ICB, command index); at execute time every command in the range that has a dispatch emits a
// dispatch record exactly like a direct one (snapshots taken then, i.e. at encode time of the
// execute). Commands encoded by the GPU (indirect command encoding in a kernel) are not seen:
// executing a command we never saw is reported as unsupported.
@implementation RecICmd
@end
@implementation RecICB
@end
static const void *kICmd = &kICmd;   // on an MTLIndirectComputeCommand object: RecICmd

// Live gpuResourceID._impl -> weak object registries for ICBs and ComputePipelineStates,
// plus reflection slot cache and MTLArgumentEncoder write tracking.
MTLREC_INTERNAL NSMutableDictionary *g_icbreg;
MTLREC_INTERNAL NSMutableDictionary *g_psoreg;
static const void *kResIdTag = &kResIdTag;
static const void *kPsoResSlots = &kPsoResSlots;
static const void *kArgBufMeta = &kArgBufMeta;
static const void *kArgEncState = &kArgEncState;

@implementation RecWeakObj
@end

@implementation RecResIdTag
- (void)dealloc {
    LOCK;
    if (box) box->dead = YES;
    NSMutableDictionary *reg = isPso ? g_psoreg : g_icbreg;
    if (reg && rid && reg[@(rid)] == box) [reg removeObjectForKey:@(rid)];
    UNLOCK;
}
@end

@implementation RecArgEnc
@end

static void register_res_id(id obj, uint64_t rid, BOOL isPso) {
    if (!obj || !rid) return;
    LOCK;
    NSMutableDictionary *reg = isPso ? g_psoreg : g_icbreg;
    if (!reg) {
        reg = [NSMutableDictionary new];
        if (isPso) g_psoreg = reg;
        else g_icbreg = reg;
    }
    RecResIdTag *existing = objc_getAssociatedObject(obj, kResIdTag);
    if (existing && existing->rid == rid && existing->isPso == isPso && reg[@(rid)] == existing->box) {
        UNLOCK;
        return;
    }
    RecWeakObj *box = [RecWeakObj new];
    box->obj = obj;
    RecResIdTag *tag = [RecResIdTag new];
    tag->rid = rid;
    tag->isPso = isPso;
    tag->box = box;
    reg[@(rid)] = box;
    objc_setAssociatedObject(obj, kResIdTag, tag, OBJC_ASSOCIATION_RETAIN);
    UNLOCK;
}

MTLREC_INTERNAL void register_pso_rid(id pso) {
    if (!pso) return;
    uint64_t rid = 0;
    @try {
        if ([pso respondsToSelector:@selector(gpuResourceID)]) {
            rid = [(id<MTLComputePipelineState>)pso gpuResourceID]._impl;
        }
    } @catch (NSException *ex) {}
    if (rid) register_res_id(pso, rid, YES);
}

static id lookup_icb_rid(uint64_t rid) {
    if (!rid) return nil;
    id found = nil;
    LOCK;
    RecWeakObj *box = g_icbreg[@(rid)];
    if (box && !box->dead) found = box->obj;
    UNLOCK;
    return found;
}

static id lookup_pso_rid(uint64_t rid) {
    if (!rid) return nil;
    id found = nil;
    LOCK;
    RecWeakObj *box = g_psoreg[@(rid)];
    if (box && !box->dead) found = box->obj;
    UNLOCK;
    return found;
}

static NSUInteger struct_estimated_size(MTLStructType *st) {
    NSUInteger sz = 0;
    for (MTLStructMember *m in st.members) if (m.offset + 8 > sz) sz = m.offset + 8;
    return sz;
}
static void walk_struct_res_slots(MTLStructType *st, NSUInteger baseOff, NSUInteger bufIdx, int depth, NSMutableArray *out);
static void walk_array_res_slots(MTLArrayType *at, NSUInteger off, NSUInteger bufIdx, int depth, NSMutableArray *out) {
    if (!at || depth > 8) return;
    NSUInteger cnt = MIN(at.arrayLength, (NSUInteger)64), stride = at.stride;
    MTLDataType et = at.elementType;
    if (et == MTLDataTypeIndirectCommandBuffer || et == MTLDataTypeComputePipeline) {
        if (!stride) stride = 8;
        NSString *kind = et == MTLDataTypeIndirectCommandBuffer ? @"icb" : @"pso";
        for (NSUInteger k = 0; k < cnt; k++) [out addObject:@{@"buf": @(bufIdx), @"off": @(off + k * stride), @"kind": kind}];
    } else if (et == MTLDataTypeStruct) {
        MTLStructType *est = [at elementStructType];
        if (!stride) {
            NSUInteger argStride = [at respondsToSelector:@selector(argumentIndexStride)] ? at.argumentIndexStride : 0;
            stride = argStride ? argStride * 8 : struct_estimated_size(est);
        }
        if (stride) for (NSUInteger k = 0; k < cnt; k++) walk_struct_res_slots(est, off + k * stride, bufIdx, depth + 1, out);
    } else if (et == MTLDataTypeArray) {
        MTLArrayType *eat = [at elementArrayType];
        if (!stride && eat) stride = (eat.stride ?: 8) * eat.arrayLength;
        if (stride) for (NSUInteger k = 0; k < cnt; k++) walk_array_res_slots(eat, off + k * stride, bufIdx, depth + 1, out);
    }
}

static void walk_struct_res_slots(MTLStructType *st, NSUInteger baseOff, NSUInteger bufIdx,
                                  int depth, NSMutableArray *out) {
    if (!st || depth > 8) return;
    for (MTLStructMember *m in st.members) {
        NSUInteger off = baseOff + m.offset;
        MTLDataType dt = m.dataType;
        if (dt == MTLDataTypeIndirectCommandBuffer) {
            [out addObject:@{@"buf": @(bufIdx), @"off": @(off), @"kind": @"icb"}];
        } else if (dt == MTLDataTypeComputePipeline) {
            [out addObject:@{@"buf": @(bufIdx), @"off": @(off), @"kind": @"pso"}];
        } else if (dt == MTLDataTypeStruct) {
            walk_struct_res_slots([m structType], off, bufIdx, depth + 1, out);
        } else if (dt == MTLDataTypeArray) {
            walk_array_res_slots([m arrayType], off, bufIdx, depth + 1, out);
        }
    }
}

static NSArray *extract_pso_res_slots(MTLComputePipelineReflection *refl) {
    if (!refl) return @[];
    NSMutableArray *out = [NSMutableArray array];
    @try {
        if ([refl respondsToSelector:@selector(bindings)]) {
            for (id<MTLBinding> b in refl.bindings) {
                if (b.type == MTLBindingTypeBuffer) {
                    id<MTLBufferBinding> bb = (id<MTLBufferBinding>)b;
                    if (bb.bufferStructType) {
                        walk_struct_res_slots(bb.bufferStructType, 0, b.index, 0, out);
                    }
                }
            }
        }
    } @catch (NSException *ex) {}
    return out;
}

MTLREC_INTERNAL void pso_capture_res_slots(id pso, id fn, MTLComputePipelineDescriptor *desc,
                                  MTLComputePipelineReflection *refl) {
    if (!pso) return;
    if (refl) {
        NSArray *slots = extract_pso_res_slots(refl);
        LOCK; objc_setAssociatedObject(pso, kPsoResSlots, slots, OBJC_ASSOCIATION_RETAIN); UNLOCK;
        return;
    }
    LOCK;
    NSArray *existing = objc_getAssociatedObject(pso, kPsoResSlots);
    UNLOCK;
    if (existing != nil) return;
    NSDictionary *prov = get_prov(pso);
    NSString *src = [prov[@"source"] isKindOfClass:[NSString class]] ? prov[@"source"] : nil;
    BOOL needQuery = NO;
    if (src) {
        needQuery = ([src rangeOfString:@"command_buffer"].location != NSNotFound ||
                     [src rangeOfString:@"compute_pipeline_state"].location != NSNotFound);
    } else if (fn) {
        // Compiled metallib without inline source: query cached pipeline reflection (microseconds).
        needQuery = YES;
    }
    if (!needQuery || !fn) {
        if (fn && !needQuery) {
            LOCK; objc_setAssociatedObject(pso, kPsoResSlots, @[], OBJC_ASSOCIATION_RETAIN); UNLOCK;
        }
        return;
    }
    MTLComputePipelineReflection *localRefl = nil;
    BOOL prev_ours = t_ours;
    t_depth++;
    t_ours = YES;
    @try {
        id<MTLDevice> dev = [(id<MTLComputePipelineState>)pso device];
        NSError *localErr = nil;
        if (dev) {
            if (desc) {
                MTLComputePipelineDescriptor *dc = [desc copy];
                (void)[dev newComputePipelineStateWithDescriptor:dc
                                                         options:MTLPipelineOptionBindingInfo
                                                      reflection:&localRefl
                                                           error:&localErr];
            } else {
                (void)[dev newComputePipelineStateWithFunction:fn
                                                       options:MTLPipelineOptionBindingInfo
                                                    reflection:&localRefl
                                                         error:&localErr];
            }
        }
    } @catch (NSException *ex) {}
    t_ours = prev_ours;
    t_depth--;
    if (localRefl) {
        NSArray *slots = extract_pso_res_slots(localRefl);
        LOCK; objc_setAssociatedObject(pso, kPsoResSlots, slots, OBJC_ASSOCIATION_RETAIN); UNLOCK;
    } else if (desc) {
        LOCK; objc_setAssociatedObject(pso, kPsoResSlots, @[], OBJC_ASSOCIATION_RETAIN); UNLOCK;
    }
}

static void argbuf_record_write(RecArgEnc *st, NSUInteger idx, id<MTLBuffer> buf, NSUInteger baseOff,
                                NSData *before, NSUInteger encLen, id obj, BOOL isPso) {
    if (!buf || !obj || !before || !encLen || !cpu_visible(buf)) return;
    NSUInteger blen = buf.length;
    if (baseOff >= blen) return;
    NSUInteger avail = MIN(encLen, blen - baseOff);
    if (avail < 8 || before.length < avail) return;
    uint64_t rid = 0;
    @try {
        if (isPso && [obj respondsToSelector:@selector(gpuResourceID)])
            rid = [(id<MTLComputePipelineState>)obj gpuResourceID]._impl;
        else if (!isPso && [obj respondsToSelector:@selector(gpuResourceID)])
            rid = [(id<MTLIndirectCommandBuffer>)obj gpuResourceID]._impl;
    } @catch (NSException *ex) {}
    if (!rid) return;
    int gsup = guard_suppress_push();
    const uint8_t *afterP = (const uint8_t *)buf.contents + baseOff;
    const uint8_t *beforeP = (const uint8_t *)before.bytes;
    NSUInteger matchOff = NSUIntegerMax;
    NSUInteger changedCount = 0;
    for (NSUInteger o = 0; o + 8 <= avail; o += 8) {
        uint64_t v0 = 0, v1 = 0;
        memcpy(&v0, beforeP + o, 8);
        memcpy(&v1, afterP + o, 8);
        if (v0 != v1 && v1 == rid) {
            matchOff = o;
            changedCount++;
        }
    }
    if (changedCount == 0) {
        NSNumber *cached = nil;
        if (st) { LOCK; cached = st->slotOffs[@(idx)]; UNLOCK; }
        uint64_t v1 = 0;
        if (cached && cached.unsignedIntegerValue + 8 <= avail &&
            (memcpy(&v1, afterP + cached.unsignedIntegerValue, 8), v1 == rid)) {
            matchOff = cached.unsignedIntegerValue; changedCount = 1;
        } else {
            NSUInteger sameOff = NSUIntegerMax, sameCnt = 0;
            for (NSUInteger o = 0; o + 8 <= avail; o += 8) {
                memcpy(&v1, afterP + o, 8);
                if (v1 == rid) { sameOff = o; sameCnt++; }
            }
            if (sameCnt == 1) { matchOff = sameOff; changedCount = 1; }
        }
    }
    guard_suppress_pop(gsup);
    if (changedCount != 1) return;
    RecWeakObj *box = [RecWeakObj new];
    box->obj = obj;
    NSDictionary *entry = @{@"kind": isPso ? @"pso" : @"icb", @"rid": @(rid), @"box": box};
    LOCK;
    if (st) {
        if (!st->slotOffs) st->slotOffs = [NSMutableDictionary dictionary];
        st->slotOffs[@(idx)] = @(matchOff);
    }
    NSMutableDictionary *meta = objc_getAssociatedObject(buf, kArgBufMeta);
    if (!meta) {
        meta = [NSMutableDictionary dictionary];
        objc_setAssociatedObject(buf, kArgBufMeta, meta, OBJC_ASSOCIATION_RETAIN);
    }
    meta[@(baseOff + matchOff)] = entry;
    UNLOCK;
}

MTLREC_INTERNAL void hook_fn_class(Class c) {
    CLAIM_GUARD(@"function", c);
    HOOK(c, "newArgumentEncoderWithBufferIndex:", ^void *(id self, NSUInteger idx) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, idx);
        if (r) hook_argenc_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
    HOOK(c, "newArgumentEncoderWithBufferIndex:reflection:", ^void *(id self, NSUInteger idx, void *refl) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger, void *))_o)(self, _s, idx, refl);
        if (r) hook_argenc_class(object_getClass((__bridge id)r));
        LEAVE; return r;
    });
}

static RecArgEnc *argenc_state_locked(id self, BOOL create) {
    RecArgEnc *st = objc_getAssociatedObject(self, kArgEncState);
    if (!st && create) {
        st = [RecArgEnc new];
        objc_setAssociatedObject(self, kArgEncState, st, OBJC_ASSOCIATION_RETAIN);
    }
    return st;
}

static void argenc_emit_slot(id self, NSString *kind, id target, NSUInteger slot, NSUInteger offset) {
    if (!g_events_on) return;
    id<MTLBuffer> ab = nil;
    LOCK;
    RecArgEnc *st = objc_getAssociatedObject(self, kArgEncState);
    if (st) ab = st->buf;
    UNLOCK;
    long ab_uid = 0;
    if (ab) {
        register_buffer(ab);
        RecBufTag *abt = objc_getAssociatedObject(ab, kTag);
        ab_uid = abt ? abt->uid : obj_uid(ab);
    }
    long tgt_uid = 0;
    if (target) {
        if ([target conformsToProtocol:@protocol(MTLBuffer)]) {
            register_buffer(target);
            RecBufTag *tt = objc_getAssociatedObject(target, kTag);
            tgt_uid = tt ? tt->uid : obj_uid(target);
        } else {
            tgt_uid = obj_uid(target);
        }
    }
    emit(@{
        @"ev": @"argbuf_slot",
        @"argbuf_uid": @(ab_uid),
        @"slot": @(slot),
        @"kind": kind,
        @"target_uid": @(tgt_uid),
        @"offset": @(offset),
    });
}

static NSData *argenc_snap_before(id self, RecArgEnc **outSt, id<MTLBuffer> *outBuf,
                                  NSUInteger *outOff, NSUInteger *outLen) {
    id<MTLBuffer> ab = nil; NSUInteger baseOff = 0, elen = 0;
    LOCK;
    RecArgEnc *st = objc_getAssociatedObject(self, kArgEncState);
    if (st) { ab = st->buf; baseOff = st->off; }
    UNLOCK;
    @try { elen = [(id<MTLArgumentEncoder>)self encodedLength]; } @catch (NSException *ex) {}
    if (outSt) *outSt = st; if (outBuf) *outBuf = ab; if (outOff) *outOff = baseOff; if (outLen) *outLen = elen;
    if (!ab || !elen || elen > 4096 || !cpu_visible(ab) || baseOff >= ab.length) return nil;
    int gsup = guard_suppress_push();
    NSData *before = [NSData dataWithBytes:(const uint8_t *)ab.contents + baseOff length:MIN(elen, ab.length - baseOff)];
    guard_suppress_pop(gsup);
    return before;
}

MTLREC_INTERNAL void hook_argenc_class(Class c) {
    CLAIM_GUARD(@"argenc", c);
    HOOK(c, "setArgumentBuffer:offset:", ^void(id self, id<MTLBuffer> buf, NSUInteger off) {
        ENTER(_n);
        if (outer) { LOCK; RecArgEnc *st = argenc_state_locked(self, YES); st->buf = buf; st->off = off; UNLOCK; }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, buf, off);
        LEAVE;
    });
    HOOK(c, "setArgumentBuffer:startOffset:arrayElement:", ^void(id self, id<MTLBuffer> buf, NSUInteger off, NSUInteger elem) {
        ENTER(_n);
        if (outer) {
            NSUInteger elen = 0;
            @try { elen = [(id<MTLArgumentEncoder>)self encodedLength]; } @catch (NSException *ex) {}
            BOOL ok = (elen == 0 || elem <= NSUIntegerMax / elen);
            NSUInteger mul = ok ? elem * elen : 0;
            ok = ok && (off <= NSUIntegerMax - mul);
            LOCK; RecArgEnc *st = argenc_state_locked(self, YES); st->buf = ok ? buf : nil; st->off = ok ? off + mul : 0; UNLOCK;
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, elem);
        LEAVE;
    });
    static const struct { const char *one, *rng; BOOL isPso; } resHooks[] = {
        {"setIndirectCommandBuffer:atIndex:", "setIndirectCommandBuffers:withRange:", NO},
        {"setComputePipelineState:atIndex:", "setComputePipelineStates:withRange:", YES},
    };
    for (size_t k = 0; k < 2; k++) {
        BOOL isPso = resHooks[k].isPso;
        HOOK(c, resHooks[k].one, ^void(id self, id obj, NSUInteger idx) {
            ENTER(_n);
            RecArgEnc *st = nil; id<MTLBuffer> ab = nil; NSUInteger baseOff = 0, elen = 0;
            NSData *before = (outer && obj) ? argenc_snap_before(self, &st, &ab, &baseOff, &elen) : nil;
            ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, obj, idx);
            if (outer && obj && ab && before) argbuf_record_write(st, idx, ab, baseOff, before, elen, obj, isPso);
            LEAVE;
        });
        HOOK(c, resHooks[k].rng, ^void(id self, const __unsafe_unretained id *objs, NSRange rg) {
            ENTER(_n);
            BOOL track = outer && objs && rg.length && rg.location <= NSUIntegerMax - rg.length;
            RecArgEnc *st = nil; id<MTLBuffer> ab = nil; NSUInteger baseOff = 0, elen = 0;
            NSData *before = track ? argenc_snap_before(self, &st, &ab, &baseOff, &elen) : nil;
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, objs, rg);
            if (ab && before)
                for (NSUInteger i = 0; i < rg.length; i++)
                    if (objs[i]) argbuf_record_write(st, rg.location + i, ab, baseOff, before, elen, objs[i], isPso);
            LEAVE;
        });
    }
    HOOK(c, "setBuffer:offset:atIndex:", ^void(id self, id<MTLBuffer> buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        if (outer) argenc_emit_slot(self, @"buffer", buf, idx, off);
        LEAVE;
    });
    HOOK(c, "setBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *offs, NSRange rg) {
        ENTER(_n);
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, offs, rg);
        if (outer && rg.length && rg.location <= NSUIntegerMax - rg.length)
            for (NSUInteger i = 0; i < rg.length; i++)
                argenc_emit_slot(self, @"buffer", bs ? bs[i] : nil, rg.location + i, offs ? offs[i] : 0);
        LEAVE;
    });
    static const struct { const char *one, *rng; const char *kind; } slotHooks[] = {
        {"setTexture:atIndex:", "setTextures:withRange:", "texture"},
        {"setSamplerState:atIndex:", "setSamplerStates:withRange:", "sampler"},
        {"setAccelerationStructure:atIndex:", NULL, "acceleration_structure"},
    };
    for (size_t k = 0; k < 3; k++) {
        NSString *kind = @(slotHooks[k].kind);
        HOOK(c, slotHooks[k].one, ^void(id self, id obj, NSUInteger idx) {
            ENTER(_n);
            ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, obj, idx);
            if (outer) argenc_emit_slot(self, kind, obj, idx, 0);
            LEAVE;
        });
        if (slotHooks[k].rng) {
            HOOK(c, slotHooks[k].rng, ^void(id self, const __unsafe_unretained id *objs, NSRange rg) {
                ENTER(_n);
                ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, objs, rg);
                if (outer && rg.length && rg.location <= NSUIntegerMax - rg.length)
                    for (NSUInteger i = 0; i < rg.length; i++)
                        argenc_emit_slot(self, kind, objs ? objs[i] : nil, rg.location + i, 0);
                LEAVE;
            });
        }
    }
}

static NSDictionary *icb_desc_dict(RecICB *s) {
    if (!s) return @{};
    LOCK;
    NSDictionary *d = @{
        @"command_types": @(s->commandTypes),
        @"inherit_buffers": @(s->inheritBuffers),
        @"inherit_pipeline_state": @(s->inheritPSO),
        @"max_kernel_buffer_bind_count": @(s->maxKernelBufferBindCount),
        @"max_kernel_tgmem_bind_count": @(s->maxKernelTgmemBindCount),
        @"support_ray_tracing": @(s->supportRayTracing),
        @"max_count": @(s->maxCount),
        @"options": @(s->options),
    };
    UNLOCK;
    return d;
}

static NSDictionary *pso_spec_dict(id pso) {
    if (!pso) return nil;
    NSDictionary *prov = get_prov(pso);
    if (!prov) return nil;
    NSMutableDictionary *d = [NSMutableDictionary dictionary];
    d[@"kernel"] = prov[@"kernel"] ?: @"<unknown>";
    d[@"library_kind"] = prov[@"library_kind"] ?: @"unknown";
    if (prov[@"library_path"]) d[@"library_path"] = prov[@"library_path"];
    put_source(d, prov[@"source"]);
    if (prov[@"compile_options"]) d[@"compile_options"] = prov[@"compile_options"];
    if (prov[@"function_constants"]) d[@"function_constants"] = prov[@"function_constants"];
    for (NSString *k in @[@"caller_image", @"loader_image", @"linked_libraries", @"linked_blob",
                          @"linked_functions", @"linked_groups", @"binary_archives",
                          @"preloaded_libraries", @"pipeline_options", @"note"]) {
        if (prov[k]) d[k] = prov[k];
    }
    ensure_linked_blob(pso, prov, d);
    return d;
}

static void icb_mark_gpu_written(id icb, RecCB *cb, long seq) {
    RecICB *s = icb_state(icb);
    if (!s) return;
    long cbid = cb ? cb->cbid : 0;
    LOCK;
    s->gpuWritten = YES;
    s->gen++;
    if (!s->producerSeqs) s->producerSeqs = [NSMutableArray array];
    NSArray *entry = @[@(cbid), @(seq)];
    if (![s->producerSeqs containsObject:entry]) [s->producerSeqs addObject:entry];
    UNLOCK;
}

static __thread __unsafe_unretained RecICB *t_icb_exec;

MTLREC_INTERNAL void collect_icb_pso_fixups(RecEnc *e, RecCB *cb, long seq, NSArray *bound,
                                   NSDictionary *boundRaw, NSDictionary *resRaw,
                                   NSMutableDictionary *d, BOOL *anyIcbOut) {
    NSMutableArray *icbFix = [NSMutableArray array];
    NSMutableArray *psoFix = [NSMutableArray array];
    NSMutableDictionary *icbPipes = [NSMutableDictionary dictionary];
    NSMutableArray *icbRes = [NSMutableArray array];
    NSMutableSet *seenKeys = [NSMutableSet set];
    NSMutableSet *writtenIcbs = [NSMutableSet set];

    // 1) Typed reflection slots on e->pso (works for Metal 3 raw structs & MTLArgumentEncoder)
    NSArray *slots = nil;
    if (e->pso) {
        LOCK; slots = objc_getAssociatedObject(e->pso, kPsoResSlots); UNLOCK;
    }
    for (NSDictionary *sl in slots) {
        NSUInteger idx = [sl[@"buf"] unsignedIntegerValue];
        NSUInteger off = [sl[@"off"] unsignedIntegerValue];
        NSString *kind = sl[@"kind"];
        if (idx >= MAXB) continue;
        NSData *raw = e->bytes[idx] ?: boundRaw[@(idx)];
        NSString *where = e->bytes[idx] ? @"bytes" : @"buffer";
        if (!raw || off + 8 > raw.length) continue;
        uint64_t rid = 0;
        memcpy(&rid, (const uint8_t *)raw.bytes + off, 8);
        if (!rid) continue;
        NSString *dk = [NSString stringWithFormat:@"%@:%lu:%lu:%@", where, (unsigned long)idx, (unsigned long)off, kind];
        if ([seenKeys containsObject:dk]) continue;
        if ([kind isEqualToString:@"icb"]) {
            id icb = lookup_icb_rid(rid);
            RecICB *is = icb ? icb_state(icb) : nil;
            if (icb && is) {
                [seenKeys addObject:dk];
                [icbFix addObject:@{@"in": where, @"index": @(idx), @"offset": @(off),
                                    @"icb": buf_id(icb), @"descriptor": icb_desc_dict(is)}];
                [writtenIcbs addObject:icb];
            }
        } else if ([kind isEqualToString:@"pso"]) {
            id tpso = lookup_pso_rid(rid);
            if (tpso) {
                NSString *pid = buf_id(tpso);
                NSDictionary *spec = pso_spec_dict(tpso);
                if (spec) {
                    [seenKeys addObject:dk];
                    [psoFix addObject:@{@"in": where, @"index": @(idx), @"offset": @(off), @"pso": pid}];
                    icbPipes[pid] = spec;
                }
            }
        }
    }

    // 2) MTLArgumentEncoder writes recorded on bound & resource buffers (verified against snapshot bytes)
    for (NSArray *a in bound) {
        NSInteger bidx = [a[0] integerValue];
        id<MTLBuffer> b = a[1];
        NSUInteger boff = [a[2] unsignedIntegerValue];
        if (!b) continue;
        NSDictionary *meta = nil;
        LOCK;
        NSDictionary *m = objc_getAssociatedObject(b, kArgBufMeta);
        if (m.count) meta = [m copy];
        UNLOCK;
        if (!meta.count) continue;
        NSString *bid = buf_id(b);
        NSData *raw = bidx >= 0 ? boundRaw[@(bidx)] : resRaw[bid];
        if (!raw.length) continue;
        for (NSNumber *absOffNum in meta) {
            NSUInteger absOff = absOffNum.unsignedIntegerValue;
            if (absOff < boff) continue;
            NSUInteger relOff = absOff - boff;
            if (relOff + 8 > raw.length) continue;
            NSDictionary *ent = meta[absOffNum];
            uint64_t expectedRid = [ent[@"rid"] unsignedLongLongValue];
            uint64_t curVal = 0;
            memcpy(&curVal, (const uint8_t *)raw.bytes + relOff, 8);
            if (curVal != expectedRid || !expectedRid) continue;
            RecWeakObj *box = ent[@"box"];
            id obj = (box && !box->dead) ? box->obj : nil;
            if (!obj) continue;
            NSString *kind = ent[@"kind"];
            NSString *where = bidx >= 0 ? @"buffer" : @"resource";
            NSString *dk = bidx >= 0
                ? [NSString stringWithFormat:@"buffer:%ld:%lu:%@", (long)bidx, (unsigned long)relOff, kind]
                : [NSString stringWithFormat:@"resource:%@:%lu:%@", bid, (unsigned long)relOff, kind];
            if ([seenKeys containsObject:dk]) continue;
            if ([kind isEqualToString:@"icb"]) {
                RecICB *is = icb_state(obj);
                if (!is) continue;
                [seenKeys addObject:dk];
                NSMutableDictionary *fx = [@{@"in": where, @"offset": @(relOff),
                                             @"icb": buf_id(obj), @"descriptor": icb_desc_dict(is)} mutableCopy];
                if (bidx >= 0) fx[@"index"] = @(bidx);
                else fx[@"buffer"] = bid;
                [icbFix addObject:fx];
                [writtenIcbs addObject:obj];
            } else if ([kind isEqualToString:@"pso"]) {
                NSString *pid = buf_id(obj);
                NSDictionary *spec = pso_spec_dict(obj);
                if (!spec) continue;
                [seenKeys addObject:dk];
                NSMutableDictionary *fx = [@{@"in": where, @"offset": @(relOff), @"pso": pid} mutableCopy];
                if (bidx >= 0) fx[@"index"] = @(bidx);
                else fx[@"buffer"] = bid;
                [psoFix addObject:fx];
                icbPipes[pid] = spec;
            }
        }
    }

    // 3) ICB resources explicitly made resident on this encoder (useResource:)
    NSMutableSet *seenIcbRes = [NSMutableSet set];
    for (id r in e->used) {
        if (![r conformsToProtocol:@protocol(MTLIndirectCommandBuffer)]) continue;
        NSString *iid = buf_id(r);
        if ([seenIcbRes containsObject:iid]) continue;
        [seenIcbRes addObject:iid];
        RecICB *is = icb_state(r);
        NSUInteger usage = [e->usedUsage[iid] unsignedIntegerValue];
        [icbRes addObject:@{@"icb": iid, @"usage": @(usage), @"descriptor": icb_desc_dict(is)}];
        if (is != t_icb_exec && ((usage & MTLResourceUsageWrite) != 0 || [writtenIcbs containsObject:r])) {
            [writtenIcbs addObject:r];
        }
    }
    for (id icb in writtenIcbs) {
        icb_mark_gpu_written(icb, cb, seq);
    }

    if (icbFix.count) d[@"icb_fixups"] = icbFix;
    if (psoFix.count) d[@"pso_fixups"] = psoFix;
    if (icbPipes.count) d[@"icb_pipelines"] = icbPipes;
    if (icbRes.count) d[@"icb_resources"] = icbRes;
    if (anyIcbOut) *anyIcbOut = (icbFix.count || psoFix.count || icbRes.count);
}


MTLREC_INTERNAL RecICB *icb_state(id icb) { return icb ? objc_getAssociatedObject(icb, kState) : nil; }
MTLREC_INTERNAL void icb_created(id icb, MTLIndirectCommandBufferDescriptor *desc, NSUInteger n, NSUInteger opt) {
    if (!icb) return;
    RecICB *s = [RecICB new];
    s->cmds = [NSMutableDictionary dictionary];
    s->gpuChanged = [NSMutableIndexSet indexSet];
    s->regGen = -1;
    @try {
        s->commandTypes = desc.commandTypes;
        s->inheritPSO = desc.inheritPipelineState;
        s->inheritBuffers = desc.inheritBuffers;
        s->maxKernelBufferBindCount = desc.maxKernelBufferBindCount;
        if ([desc respondsToSelector:@selector(maxKernelThreadgroupMemoryBindCount)])
            s->maxKernelTgmemBindCount = desc.maxKernelThreadgroupMemoryBindCount;
        if ([desc respondsToSelector:@selector(supportRayTracing)])
            s->supportRayTracing = desc.supportRayTracing;
        s->options = opt;
        if ([icb respondsToSelector:@selector(gpuResourceID)])
            s->gpuResourceID = [(id<MTLIndirectCommandBuffer>)icb gpuResourceID]._impl;
        NSInteger hz = [icb respondsToSelector:@selector(hazardTrackingMode)]
            ? (NSInteger)[(id<MTLResource>)icb hazardTrackingMode] : -1;
        s->untracked = (hz == MTLHazardTrackingModeUntracked) ||
            ((opt & MTLResourceHazardTrackingModeUntracked) == MTLResourceHazardTrackingModeUntracked);
    } @catch (NSException *ex) {}
    s->maxCount = n;
    objc_setAssociatedObject(icb, kState, s, OBJC_ASSOCIATION_RETAIN);
    if (s->gpuResourceID) register_res_id(icb, s->gpuResourceID, NO);
    hook_icb_class(object_getClass(icb));
}
static NSArray *icb_ref(id icb) {
    if (!icb) return @[[NSNull null], @0];
    uint64_t uid = obj_uid(icb);
    NSString *bid = buf_id(icb);
    if (g_events_on) {
        RecICB *s = icb_state(icb);
        if (s) {
            LOCK;
            long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
            if (s->regGen < gen) {
                s->regGen = gen;
                emit(@{@"ev": @"buffer", @"uid": @(uid), @"buf": bid, @"len": @(s->maxCount),
                       @"storage": @0, @"hazard": s->untracked ? @"untracked" : @"tracked",
                       @"heap": @NO, @"icb": @YES});
            }
            UNLOCK;
        }
    }
    return @[bid, @(uid)];
}
MTLREC_INTERNAL void emit_indirect_read(id enc, NSString *op, id<MTLBuffer> ib, NSUInteger off, NSUInteger sz) {
    if (!g_events_on || !ib || !sz) return;
    RecEnc *e = enc_state(enc);
    if (!e) return;
    register_buffer(ib);
    emit(@{@"ev": @"indirect_read", @"op": op, @"enc": @(e->eid),
           @"cb": @(e->cb ? e->cb->cbid : 0),
           @"src": bref(ib), @"src_off": @(off), @"size": @(sz)});
}
static void emit_icb_exec_read(id enc, id icb, NSUInteger loc, NSUInteger len) {
    if (!g_events_on || !icb || !len) return;
    RecEnc *e = enc_state(enc);
    if (!e) return;
    emit(@{@"ev": @"indirect_read", @"op": @"icb_exec", @"enc": @(e->eid),
           @"cb": @(e->cb ? e->cb->cbid : 0),
           @"src": icb_ref(icb), @"src_off": @(loc), @"size": @(len)});
}
MTLREC_INTERNAL uint64_t icb_current_gen(id icb) {
    RecICB *s = icb_state(icb);
    if (!s) return 0;
    LOCK; uint64_t g = s->gen; UNLOCK;
    return g;
}
static void icmd_bump_locked(RecICmd *c) {
    if (!c) return;
    RecICB *s = (RecICB *)c->owner;
    if (s) s->gen++;
}
static RecICmd *icmd_for(RecICB *s, NSUInteger idx) {
    LOCK;
    RecICmd *c = s->cmds[@(idx)];
    if (!c) {
        c = [RecICmd new];
        c->owner = s;
        c->index = idx;
        for (int i = 0; i < MAXB; i++) c->strides[i] = NOSTRIDE;
        s->cmds[@(idx)] = c;
    }
    UNLOCK;
    return c;
}
static RecICmd *icmd_state(id cmd) { return cmd ? objc_getAssociatedObject(cmd, kICmd) : nil; }
// A blit that resets, copies over or optimizes commands changes them on the GPU: the state the
// recorder saw is stale from then on, so executing them is reported as unseen (execute_icb).
static void icb_gpu_changed(id icb, NSRange rg) {
    RecICB *s = icb_state(icb);
    if (!s || !rg.length) return;
    LOCK;
    NSUInteger lim = MIN(s->maxCount, (NSUInteger)NSNotFound);
    if (rg.location < lim) {
        NSUInteger len = MIN(rg.length, lim - rg.location);
        if (len > 0) [s->gpuChanged addIndexesInRange:NSMakeRange(rg.location, len)];
    }
    s->gen++;
    UNLOCK;
}
static BOOL icmd_has_state_locked(RecICmd *c) {
    if (!c) return NO;
    if (c->kind != 0 || c->pso != nil || c->barrier || c->stageIn) return YES;
    for (int i = 0; i < MAXB; i++) {
        if (c->bufs[i] != nil || c->buf_uids[i] != 0 || c->tgset[i]) return YES;
    }
    return NO;
}
static void icmd_reset_locked(RecICmd *c) {
    c->pso = nil;
    for (int i = 0; i < MAXB; i++) {
        c->bufs[i] = nil; c->buf_uids[i] = 0; c->offs[i] = 0; c->strides[i] = NOSTRIDE; c->tgmem[i] = 0; c->tgset[i] = NO;
    }
    c->kind = 0; c->barrier = NO; c->stageIn = NO;
}
static void icmd_reset(RecICmd *c) {
    if (!c) return;
    LOCK;
    icmd_reset_locked(c);
    RecICB *owner = c->owner;
    if (owner) {
        if (c->index < (NSUInteger)NSNotFound) [owner->gpuChanged removeIndex:c->index];
        if (owner->gpuWritten) owner->postWriteBlit = YES;
    }
    icmd_bump_locked(c);
    UNLOCK;
}

MTLREC_INTERNAL void hook_icb_class(Class c) {
    CLAIM_GUARD(@"icb", c);
    HOOK(c, "indirectComputeCommandAtIndex:", ^void *(id self, NSUInteger idx) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, NSUInteger))_o)(self, _s, idx);
        if (outer && r) {
            RecICB *s = icb_state(self);
            if (s) {
                // the returned object may be shared between indices: always re-associate
                objc_setAssociatedObject((__bridge id)r, kICmd, icmd_for(s, idx), OBJC_ASSOCIATION_RETAIN);
                hook_icmd_class(object_getClass((__bridge id)r));
            }
        }
        LEAVE; return r;
    });
    HOOK(c, "resetWithRange:", ^void(id self, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecICB *s = icb_state(self);
            if (s && rg.length) {
                LOCK;
                s->gen++;
                if (rg.location == 0 && rg.length >= s->maxCount) {
                    s->gpuWritten = NO;
                    s->postWriteBlit = NO;
                    s->hasIcbCopy = NO;
                    [s->producerSeqs removeAllObjects];
                    [s->gpuChanged removeAllIndexes];
                } else {
                    if (s->gpuWritten) s->postWriteBlit = YES;
                    if (rg.location <= NSUIntegerMax - rg.length)
                        [s->gpuChanged removeIndexesInRange:rg];
                }
                for (NSNumber *key in s->cmds) {
                    NSUInteger i = key.unsignedIntegerValue;
                    if (i >= rg.location && (i - rg.location) < rg.length) {
                        icmd_reset_locked(s->cmds[key]);
                    }
                }
                UNLOCK;
            }
        }
        ((void (*)(id, SEL, NSRange))_o)(self, _s, rg);
        LEAVE;
    });
}

MTLREC_INTERNAL void hook_icmd_class(Class c) {
    CLAIM_GUARD(@"icb_command", c);
    HOOK(c, "setComputePipelineState:", ^void(id self, id pso) {
        ENTER(_n);
        if (outer) { RecICmd *cm = icmd_state(self); if (cm) { LOCK; cm->pso = pso; icmd_bump_locked(cm); UNLOCK; } }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        LEAVE;
    });
    HOOK(c, "setKernelBuffer:offset:atIndex:", ^void(id self, id b, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer && idx < MAXB) {
            uint64_t buid = 0;
            if (b) {
                register_buffer(b);
                buid = buf_pend_key_existing(b);
            }
            RecICmd *cm = icmd_state(self);
            if (cm) { LOCK; cm->bufs[idx] = b; cm->buf_uids[idx] = buid; cm->offs[idx] = off; cm->strides[idx] = NOSTRIDE; icmd_bump_locked(cm); UNLOCK; }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, b, off, idx);
        LEAVE;
    });
    HOOK(c, "setKernelBuffer:offset:attributeStride:atIndex:", ^void(id self, id b, NSUInteger off, NSUInteger st, NSUInteger idx) {
        ENTER(_n);
        if (outer && idx < MAXB) {
            uint64_t buid = 0;
            if (b) {
                register_buffer(b);
                buid = buf_pend_key_existing(b);
            }
            RecICmd *cm = icmd_state(self);
            if (cm) { LOCK; cm->bufs[idx] = b; cm->buf_uids[idx] = buid; cm->offs[idx] = off; cm->strides[idx] = st; icmd_bump_locked(cm); UNLOCK; }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, b, off, st, idx);
        LEAVE;
    });
    HOOK(c, "setThreadgroupMemoryLength:atIndex:", ^void(id self, NSUInteger len, NSUInteger idx) {
        ENTER(_n);
        if (outer && idx < MAXB) {
            RecICmd *cm = icmd_state(self);
            if (cm) { LOCK; cm->tgmem[idx] = len; cm->tgset[idx] = YES; icmd_bump_locked(cm); UNLOCK; }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, len, idx);
        LEAVE;
    });
    HOOK(c, "concurrentDispatchThreadgroups:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENTER(_n);
        if (outer) { RecICmd *cm = icmd_state(self); if (cm) { LOCK; cm->kind = 1; cm->grid = g; cm->tpt = t; icmd_bump_locked(cm); UNLOCK; } }
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        LEAVE;
    });
    HOOK(c, "concurrentDispatchThreads:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENTER(_n);
        if (outer) { RecICmd *cm = icmd_state(self); if (cm) { LOCK; cm->kind = 2; cm->grid = g; cm->tpt = t; icmd_bump_locked(cm); UNLOCK; } }
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        LEAVE;
    });
    HOOK(c, "setBarrier", ^void(id self) {
        ENTER(_n);
        if (outer) { RecICmd *cm = icmd_state(self); if (cm) { LOCK; cm->barrier = YES; icmd_bump_locked(cm); UNLOCK; } }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "clearBarrier", ^void(id self) {
        ENTER(_n);
        if (outer) { RecICmd *cm = icmd_state(self); if (cm) { LOCK; cm->barrier = NO; icmd_bump_locked(cm); UNLOCK; } }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "reset", ^void(id self) {
        ENTER(_n);
        if (outer) icmd_reset(icmd_state(self));
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "setStageInRegion:", ^void(id self, MTLRegion r) {
        ENTER(_n);
        if (outer) {
            RecICmd *cm = icmd_state(self);
            if (cm) { LOCK; cm->stageIn = YES; icmd_bump_locked(cm); UNLOCK; }
            note_unsupported(@"indirect compute command setStageInRegion: (ignored)");
        }
        ((void (*)(id, SEL, MTLRegion))_o)(self, _s, r);
        LEAVE;
    });
}

// executeCommandsInBuffer: emit one dispatch per command of the range that dispatches.
// A command with setBarrier runs after every earlier command has completed: it is emitted as a
// barrier event of the encoder ("icb": command index, scope buffers and textures) before the
// command's dispatch, which also orders the encoder's direct dispatches (generous: errs towards
// ordered). A command we never saw (GPU-encoded) may carry a barrier: it gets one too.
// Each call gets a number, in the commands' origins ("call=K") and dispatch events ("icb_call"):
// commands of one call run concurrently even in a serial encoder unless setBarrier orders them
// (MEASURED, hazards.ordering_icb), separate calls there do not. Their bindings get GPU
// snapshots like a direct dispatch's (not in a Metal 4 encoder): the copies run in the
// application's encoder before the call, so they are unordered with the call's commands (and,
// in a concurrent encoder, with its group), whose seqs their gpu.jsonl lines list.
static long g_icb_calls;
// Record command i of `s` (its state cm, which dispatches) as run by call `call` on encoder e.
static long icb_record(id enc, RecEnc *e, RecICB *s, RecICmd *cm, NSUInteger i, long call,
                       NSMutableArray *group, NSString *how, BOOL pending) {
    RecEnc *st = [RecEnc new];
    LOCK;
    if (cm->kind == 0) { UNLOCK; return -1; }
    st->pso = s->inheritPSO ? e->pso : cm->pso;
    for (int k = 0; k < MAXB; k++) {
        if (s->inheritBuffers) {
            st->bufs[k] = e->bufs[k];
            st->buf_uids[k] = e->buf_uids[k];
            st->offs[k] = e->offs[k];
            st->strides[k] = e->strides[k];
            st->bytes[k] = e->bytes[k];
            st->nilset[k] = e->nilset[k];
            st->accelUids[k] = e->accelUids[k];
            st->accelUntracked[k] = e->accelUntracked[k];
        } else {
            st->bufs[k] = cm->bufs[k];
            st->buf_uids[k] = cm->buf_uids[k];
            st->offs[k] = cm->offs[k];
            st->strides[k] = cm->strides[k];
            st->nilset[k] = NO;
        }
        st->tgmem[k] = cm->tgmem[k];
        st->tgset[k] = cm->tgset[k];
    }
    MTLSize g = cm->grid, t = cm->tpt;
    NSString *kind = cm->kind == 2 ? @"threads" : @"threadgroups";
    BOOL cmdStageIn = cm->stageIn;
    UNLOCK;
    st->textures = e->textures;
    st->texs = e->texs;
    st->texBufs = e->texBufs;
    st->texObjs = e->texObjs;
    st->samplers = e->samplers;
    st->heaps = e->heaps;
    st->tables = e->tables;
    id vftBind = objc_getAssociatedObject(e, kVftBind);
    if (vftBind) objc_setAssociatedObject(st, kVftBind, vftBind, OBJC_ASSOCIATION_RETAIN);
    st->rtSlots = e->rtSlots;
    st->rtIftSlots = e->rtIftSlots;
    st->rtAccels = e->rtAccels;
    st->rtIft = e->rtIft;
    st->stageIn = e->stageIn || cmdStageIn;
    st->used = e->used;
    st->usedUsage = e->usedUsage;
    st->usedHeaps = e->usedHeaps;
    st->everBound = e->everBound;
    st->noneSeqs = e->noneSeqs;
    st->cb = e->cb;
    st->eid = e->eid;
    st->group = group;
    @autoreleasepool {
        __attribute__((objc_precise_lifetime)) NSMutableArray *copies = g_gpu_on && !t_m4 ? [NSMutableArray array] : nil;
        t_enc = copies ? enc : nil;
        t_copies = copies;
        t_icb_call = call;
        t_icb_group = group;
        t_icb_pend = pending;
        t_icb_cmd = i;
        t_icb_exec = s;
        record_dispatch_state(st, kind, g, t, [NSString stringWithFormat:@"icb(%@ cmd=%lu call=%ld)", how,
                                               (unsigned long)i, call]);
        t_icb_exec = nil;
        t_enc = nil;
        t_copies = nil;
        t_icb_call = 0;
        t_icb_group = nil;
        t_icb_pend = NO;
    }
    return t_seq_out;
}

// Record a GPU-written ICB executeCommandsInBuffer call as a replayable `icb_exec` dispatch
// record, capturing the ICB descriptor, execution range (or indirect range buffer), inherited
// encoder state, and resident buffers so Stage A can replay the producer(s) into a live ICB
// and execute it under Metal shader validation.
static long record_icb_exec(id enc, RecEnc *e, id icb, RecICB *s,
                            NSRange rg, id<MTLBuffer> indBuf, NSUInteger indOff, NSString *how) {
    RecCB *cb = e->cb;
    cb_active(cb);
    long seq;
    LOCK;
    seq = atomic_fetch_add_explicit(&g_seq, 1, memory_order_acq_rel);
    [e->group addObject:@(seq)];
    BOOL hasCpu = NO;
    for (NSNumber *k in s->cmds) {
        if (icmd_has_state_locked(s->cmds[k])) { hasCpu = YES; break; }
    }
    BOOL postBlit = s->postWriteBlit;
    BOOL hasCopy = s->hasIcbCopy;
    BOOL inheritPSO = s->inheritPSO;
    BOOL inheritBufs = s->inheritBuffers;
    NSArray *prods = s->producerSeqs ? [s->producerSeqs copy] : @[];
    UNLOCK;
    t_seq_out = seq;

    NSMutableDictionary *d = [NSMutableDictionary dictionary];
    NSDictionary *prov = (inheritPSO && e->pso) ? get_prov(e->pso) : nil;
    if (prov) {
        d[@"kernel"] = prov[@"kernel"] ?: @"<icb_exec>";
        d[@"library_kind"] = prov[@"library_kind"] ?: @"unknown";
        d[@"library_path"] = prov[@"library_path"] ?: [NSNull null];
        put_source(d, prov[@"source"]);
        d[@"compile_options"] = offload_compile_options(prov[@"compile_options"] ?: @{}, 8);
        d[@"function_constants"] = prov[@"function_constants"] ?: @{};
        for (NSString *k in @[@"caller_image", @"loader_image", @"linked_libraries", @"linked_blob",
                              @"linked_functions", @"linked_groups", @"binary_archives",
                              @"preloaded_libraries", @"pipeline_options"])
            if (prov[k]) d[k] = prov[k];
        if (d[@"preloaded_libraries"])
            d[@"preloaded_libraries"] = offload_dylib_list(d[@"preloaded_libraries"], 8);
        ensure_linked_blob(e->pso, prov, d);
    } else {
        d[@"kernel"] = @"<icb_exec>";
        d[@"library_kind"] = @"unknown";
        d[@"library_path"] = [NSNull null];
        d[@"source"] = [NSNull null];
        d[@"compile_options"] = @{};
        d[@"function_constants"] = @{};
    }
    d[@"dispatch_kind"] = @"icb_exec";
    d[@"grid"] = @[@(rg.length), @1, @1];
    d[@"threads_per_threadgroup"] = @[@1, @1, @1];
    d[@"threadgroup_memory"] = @{};

    NSMutableString *origin = [NSMutableString stringWithFormat:@"rec:pid=%d icb_exec(%@) icb-exec(unsupported)",
                               atomic_load_explicit(&g_pid, memory_order_relaxed), how ?: @"range"];
    if (t_m4) [origin appendFormat:@" %@", t_m4];
    else if (e->mtl4) [origin appendString:@" mtl4"];
    if (prov[@"note"]) [origin appendFormat:@" %@", prov[@"note"]];
    if (e->heaps) [origin appendString:@" useHeap(resources-not-enumerated)"];
    if (e->textures) [origin appendString:@" textures-bound(unsupported)"];
    d[@"origin"] = origin;

    NSMutableArray *bufs = [NSMutableArray array], *byts = [NSMutableArray array], *nils = [NSMutableArray array];
    NSMutableArray *res = [NSMutableArray array], *fix = [NSMutableArray array];
    NSMutableArray *bound = [NSMutableArray array];
    NSMutableSet *known = [NSMutableSet set];
    NSMutableDictionary *resUsages = [NSMutableDictionary dictionary];

    @autoreleasepool {
        __attribute__((objc_precise_lifetime)) NSMutableArray *copies = nil;
        if (g_gpu_on) {
            if (e->mtl4) {
                if (e->pso && e->cb && e->cb->obj && objc_getAssociatedObject(enc, kATObj))
                    copies = [NSMutableArray array];
            } else {
                copies = [NSMutableArray array];
            }
        }
        t_enc = copies ? enc : nil;
        t_copies = copies;
        t_nosnap = NO;
        t_waitpend = g_snapshot && (waits_pending() || enqueued_ahead(cb));

        NSMutableArray *scan = [NSMutableArray array];
        if (inheritBufs) {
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
                if (!b) continue;
                NSData *raw = nil;
                NSMutableDictionary *bd = binding_dict(b, i, e->offs[i], &raw, cb, seq);
                if (e->strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(e->strides[i]);
                [bufs addObject:bd];
                [bound addObject:@[@(i), b, @(e->offs[i])]];
                [known addObject:buf_id(b)];
                if (raw.length)
                    [scan addObject:@[@"buffer", @(i), raw.length <= SCAN_BUFFER_MAX ? raw :
                                      [raw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)]]];
            }
        }
        // Snapshot all resident buffers passed via useResource: on the consumer encoder.
        for (id r in e->used) {
            if (![r conformsToProtocol:@protocol(MTLBuffer)]) continue;
            NSString *rid = buf_id(r);
            NSUInteger u = [e->usedUsage[rid] unsignedIntegerValue];
            resUsages[rid] = @(u);
            if ([known containsObject:rid]) continue;
            [known addObject:rid];
            NSMutableDictionary *bd = binding_dict((id<MTLBuffer>)r, -1, 0, NULL, cb, seq);
            bd[@"resident"] = @"useResource";
            [res addObject:bd];
            [bound addObject:@[@(-1), r, @0]];
        }
        // Snapshot indirect range buffer if provided and not yet recorded (or if indOff + 8 exceeds g_snap_max).
        if (indBuf) {
            NSString *ibid = buf_id(indBuf);
            BOOL needIndOff = (indOff > NSUIntegerMax - 8 || indOff + 8 > g_snap_max);
            if (![known containsObject:ibid] || needIndOff) {
                [known addObject:ibid];
                NSUInteger snapOff = needIndOff ? indOff : 0;
                NSMutableDictionary *bd = binding_dict(indBuf, -1, snapOff, NULL, cb, seq);
                bd[@"resident"] = @"indirect_range";
                [res addObject:bd];
                [bound addObject:@[@(-1), indBuf, @(snapOff)]];
            }
        }
        // Scan inherited buffers/bytes for GPU pointer fixups if inheritBuffers is YES.
        for (NSArray *sc in scan) {
            NSString *skind = sc[0];
            id holder = sc[1];
            NSData *raw = sc[2];
            const uint8_t *p = raw.bytes;
            for (NSUInteger off = 0; off + 8 <= raw.length; off += 8) {
                uint64_t v; memcpy(&v, p + off, 8);
                uint64_t base = 0;
                id<MTLBuffer> t = lookup_gpu_address(v, &base);
                if (!t) continue;
                NSString *tid = buf_id(t);
                [fix addObject:@{@"in": skind, @"index": holder, @"offset": @(off),
                                 @"target": tid, @"target_offset": @(v - base)}];
                if (![known containsObject:tid]) {
                    [known addObject:tid];
                    NSMutableDictionary *bd = binding_dict(t, -1, 0, NULL, cb, seq);
                    bd[@"resident"] = residency(e, t);
                    [res addObject:bd];
                    [bound addObject:@[@(-1), t, @0]];
                }
            }
        }

        d[@"buffers"] = bufs;
        if (nils.count) d[@"nil_buffers"] = nils;
        d[@"bytes_args"] = byts;
        d[@"resources"] = res;
        d[@"pointer_fixups"] = fix;
        d[@"seq"] = @(seq);
        d[@"command_buffer"] = @(cb ? cb->cbid : 0);
        d[@"fmt"] = @(atoi(MTLREC_FORMAT_VERSION));

        NSMutableDictionary *icbMeta = [@{
            @"icb": buf_id(icb),
            @"uid": @(obj_uid(icb)),
            @"descriptor": icb_desc_dict(s),
            @"how": how ?: @"range",
            @"resource_usages": resUsages,
            @"heaps_used": @(e->heaps),
            @"has_cpu_commands": @(hasCpu),
            @"post_write_blit": @(postBlit),
            @"has_icb_copy": @(hasCopy),
            @"producer_seqs": prods,
        } mutableCopy];
        if (indBuf) {
            icbMeta[@"range"] = [NSNull null];
            icbMeta[@"indirect_range"] = @{@"buffer": buf_id(indBuf), @"offset": @(indOff)};
        } else {
            icbMeta[@"range"] = @[@(rg.location), @(rg.length)];
            icbMeta[@"indirect_range"] = [NSNull null];
        }
        d[@"icb_exec"] = icbMeta;

        if (t_copies) {
            if (e->mtl4) encode_mtl4_gpu_snapshots(enc, e, @(seq), nil);
            else encode_gpu_snapshots(enc, e, @(seq), nil);
        }
        t_enc = nil;
        t_copies = nil;
    }

    write_line(&g_out, d);
    if (g_events_on) {
        NSMutableArray *refs = [NSMutableArray array];
        for (NSArray *a in bound) [refs addObject:bref(a[1])];
        [refs addObject:icb_ref(icb)];
        emit(@{@"ev": @"dispatch", @"seq": @(seq), @"enc": @(e->eid),
               @"cb": @(cb ? cb->cbid : 0), @"bufs": refs, @"icb_exec": @YES});
    }
    if (cb) record_dispatch_state_post_touch(cb, e, bound, seq);
    return seq;
}

MTLREC_INTERNAL NSArray *execute_icb(id enc, id icb, NSRange rg, NSString *how) {
    RecEnc *e = enc_state(enc);
    RecICB *s = icb_state(icb);
    if (!e) { note_unsupported(@"executeCommandsInBuffer on an encoder created outside the hooked command buffers"); return nil; }
    if (!s) { note_unsupported(@"indirect command buffer created outside the hooked device"); return nil; }
    emit_icb_exec_read(enc, icb, rg.location, rg.length);
    LOCK;
    BOOL gpuW = s->gpuWritten;
    long call = gpuW ? 0 : ++g_icb_calls;
    uint64_t snapGen = s->gen;
    NSMutableArray *group = gpuW ? nil : (e->concurrent ? e->group : [NSMutableArray array]);
    NSUInteger maxCount = s->maxCount;
    UNLOCK;
    if (gpuW) {
        long rseq = record_icb_exec(enc, e, icb, s, rg, nil, 0, how);
        return rseq >= 0 ? @[@(rseq)] : @[];
    }
    NSMutableArray *icbSeqs = [NSMutableArray array];
    BOOL unseen = NO, fenced = NO, unseenMarked = NO;   // fenced: no dispatch since the last barrier event
    NSUInteger lim = rg.location < maxCount ? MIN(rg.length, maxCount - rg.location) : 0;
    if (rg.length > lim) unseen = YES;
    for (NSUInteger k = 0; k < lim; k++) {
        NSUInteger i = rg.location + k;
        LOCK;
        RecICmd *cm = [s->gpuChanged containsIndex:i] ? nil : s->cmds[@(i)];
        BOOL bar = !cm || cm->barrier;
        BOOL run = cm && cm->kind != 0;
        UNLOCK;
        if (bar && !fenced) {
            enc_event(enc, @"barrier", @{@"scope": @(MTLBarrierScopeBuffers | MTLBarrierScopeTextures), @"icb": @(i)});
            fenced = YES;
        }
        if (!run) {
            if (!cm) {
                unseen = YES;
                if (!unseenMarked) { unseenMarked = YES; LOCK; [group addObject:@(-1)]; UNLOCK; }
            }
            continue;
        }
        fenced = NO;
        long rseq = icb_record(enc, e, s, cm, i, call, group, how, NO);
        if (rseq >= 0) [icbSeqs addObject:@(rseq)];
    }
    if (unseen && !unseenMarked) { LOCK; [group addObject:@(-1)]; UNLOCK; }
    if (e->cb && icbSeqs.count) {
        LOCK; [e->cb->icbChecks addObject:@[icb, @(snapGen), icbSeqs]]; UNLOCK;
    }
    if (unseen) note_unsupported(@"indirect command buffer commands not encoded through MTLIndirectComputeCommand (GPU-encoded, changed by a blit, or unseen): not recorded");
    return icbSeqs;
}

// executeCommandsInBuffer:indirectBuffer:indirectBufferOffset: whose range (location, length as
// uint32 at `off` of `ib`) the GPU may still write: which commands run is known only on the GPU.
// The 8 bytes are copied on the GPU right before the call, as a binding is: in a serial encoder
// that copy runs after the encoder's earlier work and before the call's commands (DI, ID: 0 in
// hazards.ordering_icb), so it holds the range the call read; in a concurrent encoder it runs
// unordered with the dispatches since the encoder's last barrier ("unordered" on its line:
// then not valid), and nothing encoded after it overlaps it (DID). Every command the call may run is
// recorded ("icb_range_pending" {call, cmd} on its dispatch line; "icb_pending" [i, i + 1] on its
// dispatch event), each command with setBarrier and each run of commands the recorder did not
// see gets a barrier event ("icb_pending" [lo, hi): the commands it stands for), and the copy's
// gpu.jsonl line has no seq but "icb_call", "count" (the ICB's commands), "unseen" (runs [lo, hi)
// of commands not seen) and "cmds" ([index, seq] of the recorded commands). Readers keep a command only when
// the copy is valid and its range holds it, and a barrier unless the range is known and misses
// it (recording.icb_ranges). Without a copy (GPU copies off, the staging cap, no copy kernel) the
// call is not recorded, as before format 2.3. Not in a Metal 4 encoder: there the copy and the
// call's commands are not ordered.
MTLREC_INTERNAL void execute_icb_pending(id enc, id icb, id<MTLBuffer> ib, NSUInteger off) {
    RecEnc *e = enc_state(enc);
    RecICB *s = icb_state(icb);
    if (!e) { note_unsupported(@"executeCommandsInBuffer on an encoder created outside the hooked command buffers"); return; }
    if (!s) { note_unsupported(@"indirect command buffer created outside the hooked device"); return; }
    emit_icb_exec_read(enc, icb, 0, s->maxCount);
    LOCK;
    BOOL gpuW = s->gpuWritten;
    UNLOCK;
    if (gpuW) {
        (void)record_icb_exec(enc, e, icb, s, NSMakeRange(0, s->maxCount), ib, off, @"indirect-gpu-range");
        touch(e->cb, ib);
        return;
    }
    NSMutableArray *rc = [NSMutableArray array];
    BOOL planned = NO;
    uint64_t ibAddr = 0;
    if (e->mtl4) {
        if (@available(macOS 26.0, *)) {
            @try { ibAddr = ib.gpuAddress; } @catch (NSException *ex) {}
            if (g_gpu_on && g_snapshot && e->cb && e->cb->obj && ib && ibAddr && ib.length >= 8 && off <= ib.length - 8) {
                uint64_t base = 0;
                id<MTLBuffer> lb = lookup_gpu_address(ibAddr + off, &base);
                if (lb && lb.length >= 8 && (ibAddr + off - base) <= lb.length - 8) {
                    id<MTLDevice> dev = [(id<MTLComputeCommandEncoder>)enc device];
                    BOOL prev_ours = t_ours;
                    t_depth++;
                    t_ours = YES;
                    id<MTLComputePipelineState> pso = dev ? copy_pipeline_named(dev, @"mtlrec_copy4") : nil;
                    t_ours = prev_ours;
                    t_depth--;
                    if (pso) {
                        LOCK;
                        if (!g_gpu_inflight_max) g_gpu_inflight_max = inflight_cap(dev);
                        unsigned long long next_inflight = 0;
                        planned = !__builtin_add_overflow(g_gpu_inflight, 8ull, &next_inflight)
                                  && next_inflight <= g_gpu_inflight_max;
                        UNLOCK;
                    }
                }
            }
        }
    } else if (ib && ib.length >= 8 && off <= ib.length - 8) {
        t_enc = enc;
        t_copies = rc;
        planned = g_snapshot && plan_gpu_snapshot(ib, off, 8);
        t_enc = nil;
        t_copies = nil;
    }
    if (!planned) {
        note_unsupported(@"executeCommandsInBuffer with a GPU-written range (not recorded)");
        return;
    }
    LOCK;
    if (s->gpuWritten) {
        UNLOCK;
        if (!e->mtl4) {
            unsigned long long lost = 0;
            for (NSArray *p in rc) lost += [p[2] unsignedLongLongValue];
            LOCK; g_gpu_inflight -= lost; UNLOCK;
        }
        (void)record_icb_exec(enc, e, icb, s, NSMakeRange(0, s->maxCount), ib, off, @"indirect-gpu-range");
        touch(e->cb, ib);
        return;
    }
    long call = ++g_icb_calls;
    uint64_t snapGen = s->gen;
    NSMutableArray *group = e->concurrent ? e->group : [NSMutableArray array];
    NSArray *before = e->concurrent ? [e->group copy] : @[];
    NSMutableIndexSet *known = [NSMutableIndexSet indexSet];
    for (NSNumber *k in s->cmds) if (k.unsignedIntegerValue < s->maxCount) [known addIndex:k.unsignedIntegerValue];
    [known removeIndexes:s->gpuChanged];
    UNLOCK;
    NSMutableArray *unseen = [NSMutableArray array];          // @[lo, hi]
    __block NSUInteger at = 0;
    [known enumerateRangesUsingBlock:^(NSRange r, BOOL * __unused stop) {
        if (r.location > at) [unseen addObject:@[@(at), @(r.location)]];
        at = NSMaxRange(r);
    }];
    if (at < s->maxCount) [unseen addObject:@[@(at), @(s->maxCount)]];
    NSMutableArray *cmds = [NSMutableArray array];          // @[index, seq]
    NSDictionary *extra = @{@"icb_call": @(call), @"count": @(s->maxCount), @"unseen": unseen, @"cmds": cmds};
    // Encode the GPU copy before emitting candidate dispatches/barriers so a failed copy emits no orphans.
    BOOL copied = NO;
    if (e->mtl4) {
        t_icb_group = (NSMutableArray *)before;
        copied = mtl4_copy(enc, e, ibAddr + off, 2, [NSNull null], extra);
        t_icb_group = nil;
    } else {
        t_copies = rc;
        t_icb_group = (NSMutableArray *)before;
        copied = encode_gpu_snapshots(enc, e, [NSNull null], extra);
        t_icb_group = nil;
    }
    if (!copied) {
        note_unsupported(@"executeCommandsInBuffer with a GPU-written range (not recorded)");
        return;
    }
    if (unseen.count) { LOCK; [group addObject:@(-1)]; UNLOCK; }
    NSDictionary *scope = @{@"scope": @(MTLBarrierScopeBuffers | MTLBarrierScopeTextures), @"icb_call": @(call)};
    void (^bar)(NSUInteger, NSUInteger) = ^(NSUInteger lo, NSUInteger hi) {
        NSMutableDictionary *b = [scope mutableCopy];
        b[@"icb"] = @(lo);
        b[@"icb_pending"] = @[@(lo), @(hi)];
        enc_event(enc, @"barrier", b);
    };
    NSMutableArray *icbSeqs = [NSMutableArray array];
    NSUInteger u = 0;
    for (NSUInteger i = known.firstIndex; i != NSNotFound; i = [known indexGreaterThanIndex:i]) {
        for (; u < unseen.count && [unseen[u][0] unsignedLongValue] < i; u++)
            bar([unseen[u][0] unsignedLongValue], [unseen[u][1] unsignedLongValue]);
        LOCK;
        RecICmd *cm = s->cmds[@(i)];
        BOOL b = cm->barrier, run = cm->kind != 0;
        UNLOCK;
        if (b) bar(i, i + 1);
        if (!run) continue;
        long seq = icb_record(enc, e, s, cm, i, call, group, @"gpu-range", YES);
        if (seq >= 0) {
            [cmds addObject:@[@(i), @(seq)]];
            [icbSeqs addObject:@(seq)];
        }
    }
    if (icbSeqs.count && e->cb) {
        LOCK; [e->cb->icbChecks addObject:@[icb, @(snapGen), icbSeqs]]; UNLOCK;
    }
    for (; u < unseen.count; u++) bar([unseen[u][0] unsignedLongValue], [unseen[u][1] unsignedLongValue]);
    touch(e->cb, ib);
}

// --------------------------------------------------------------------------- textures
// A launch with a texture or a sampler state bound is recorded with
// "textures-bound(unsupported)" in its origin: only stage B's Lean finder models textures
// (lean/AIRLean/Sem/Texture.lean), every other stage skips it. Its dispatch line says what was
// bound: "textures" [{index, type, pixel_format, width, height, depth, mipmap_levels,
// array_length, storage, usage[, buffer, buffer_offset, bytes_per_row]}] (Metal 4 argument
// tables: {index} only) and "samplers" [index]. Texture contents are not captured. A texture made from a buffer
// (newTextureWithDescriptor:offset:bytesPerRow:, or a view of one) shares that buffer's memory:
// binding it touches the buffer (pending until the command buffer completes), and its dispatch
// is followed by a "blit" event without a destination, as is every blit that writes a texture
// or copies one into a buffer (what the encoder wrote is not named, so the GPU stage chains no
// output across it).
MTLREC_INTERNAL id<MTLTexture> texture_buffer_owner(id<MTLTexture> t) {
    @try {
        for (id<MTLTexture> r = t; r; r = r.parentTexture)
            if (r.buffer) return r;
    } @catch (NSException *ex) {}
    return nil;
}
MTLREC_INTERNAL id texture_buffer(id<MTLTexture> t) {
    id<MTLTexture> owner = texture_buffer_owner(t);
    return owner ? owner.buffer : nil;
}
MTLREC_INTERNAL id<MTLTexture> root_tex(id<MTLTexture> t) {
    if (!t) return nil;
    id<MTLTexture> root = t;
    @try {
        for (int depth = 0; depth < 32 && root.parentTexture; depth++)
            root = root.parentTexture;
    } @catch (NSException *ex) {}
    return root;
}
static const void *kTexGen = &kTexGen;
MTLREC_INTERNAL NSArray *tex_ref(id t) {
    if (!t) return @[[NSNull null], @0];
    id<MTLTexture> rt = root_tex(t);
    uint64_t uid = obj_uid(rt);
    NSString *bid = buf_id(rt);
    if (g_events_on) {
        LOCK;
        long gen = atomic_load_explicit(&g_gen, memory_order_acquire);
        NSNumber *prev = objc_getAssociatedObject(rt, kTexGen);
        if (!prev || prev.longValue < gen) {
            objc_setAssociatedObject(rt, kTexGen, @(gen), OBJC_ASSOCIATION_RETAIN);
            BOOL untracked = NO;
            NSInteger storage = 0;
            BOOL onHeap = NO;
            @try {
                id<MTLHeap> h = rt.heap;
                onHeap = h != nil;
                storage = (NSInteger)rt.storageMode;
                NSInteger hz = (NSInteger)rt.hazardTrackingMode;
                untracked = (hz == MTLHazardTrackingModeUntracked) ||
                    (hz == MTLHazardTrackingModeDefault && onHeap);
            } @catch (NSException *ex) {}
            emit(@{@"ev": @"buffer", @"uid": @(uid), @"buf": bid, @"len": @0,
                   @"storage": @(storage), @"hazard": untracked ? @"untracked" : @"tracked",
                   @"heap": @(onHeap), @"tex": @YES});
        }
        UNLOCK;
    }
    return @[bid, @(uid)];
}
MTLREC_INTERNAL NSDictionary *texture_dict(id<MTLTexture> t, NSUInteger idx) {
    NSMutableDictionary *d = [NSMutableDictionary dictionaryWithObject:@(idx) forKey:@"index"];
    @try {
        [d addEntriesFromDictionary:@{@"uid": @(obj_uid(t)), @"type": @(t.textureType),
            @"pixel_format": @(t.pixelFormat), @"width": @(t.width), @"height": @(t.height),
            @"depth": @(t.depth), @"mipmap_levels": @(t.mipmapLevelCount),
            @"array_length": @(t.arrayLength), @"storage": @(t.storageMode), @"usage": @(t.usage)}];
        if (t.sampleCount > 1) d[@"sample_count"] = @(t.sampleCount);
        if ([t respondsToSelector:@selector(isSparse)] && t.isSparse) {
            d[@"sparse"] = @YES;
            if ([t respondsToSelector:@selector(firstMipmapInTail)])
                d[@"first_mipmap_in_tail"] = @(t.firstMipmapInTail);
            if ([t respondsToSelector:@selector(tailSizeInBytes)])
                d[@"tail_size"] = @(t.tailSizeInBytes);
        }
        if ([t respondsToSelector:@selector(swizzle)]) {
            MTLTextureSwizzleChannels sw = t.swizzle;
            if (sw.red != MTLTextureSwizzleRed || sw.green != MTLTextureSwizzleGreen ||
                sw.blue != MTLTextureSwizzleBlue || sw.alpha != MTLTextureSwizzleAlpha) {
                d[@"swizzle"] = @[@(sw.red), @(sw.green), @(sw.blue), @(sw.alpha)];
            }
        }
        id<MTLTexture> parent = t.parentTexture;
        if (parent) {
            d[@"is_view"] = @YES;
            d[@"parent_uid"] = @(obj_uid(parent));
            d[@"parent_relative_level"] = @(t.parentRelativeLevel);
            d[@"parent_relative_slice"] = @(t.parentRelativeSlice);
            NSUInteger baseLevel = 0, baseSlice = 0;
            id<MTLTexture> root = t;
            for (int depth = 0; depth < 32 && root.parentTexture; depth++) {
                baseLevel += root.parentRelativeLevel;
                baseSlice += root.parentRelativeSlice;
                root = root.parentTexture;
            }
            d[@"root_uid"] = @(obj_uid(root));
            d[@"base_level"] = @(baseLevel);
            d[@"base_slice"] = @(baseSlice);
            if (root.pixelFormat != t.pixelFormat) d[@"root_pixel_format"] = @(root.pixelFormat);
            if (root.textureType != t.textureType) d[@"root_type"] = @(root.textureType);
        }
        id<MTLTexture> btex = texture_buffer_owner(t);
        if (btex && btex.buffer) {
            id<MTLBuffer> b = btex.buffer;
            register_buffer(b);
            RecBufTag *bt = objc_getAssociatedObject(b, kTag);
            d[@"buffer"] = buf_id(b);
            d[@"buffer_uid"] = @(bt ? bt->uid : 0);
            d[@"buffer_offset"] = @(btex.bufferOffset);
            d[@"bytes_per_row"] = @(btex.bufferBytesPerRow);
            d[@"buffer_length"] = @(b.length);
        } else {
            d[@"tex_id"] = buf_id(root_tex(t));
        }
        id<MTLHeap> h = t.heap;
        if (h) {
            d[@"heap"] = @(obj_uid(h));
            d[@"heap_offset"] = @(t.heapOffset);
            d[@"aliasable"] = @(t.isAliasable);
        }
        NSDictionary *ioMeta = nil;
        LOCK;
        ioMeta = objc_getAssociatedObject(t, kTexIOSurfaceMeta);
        if (!ioMeta) {
            id<MTLTexture> rt = root_tex(t);
            if (rt && rt != t) ioMeta = objc_getAssociatedObject(rt, kTexIOSurfaceMeta);
        }
        UNLOCK;
        if (ioMeta) [d addEntriesFromDictionary:ioMeta];
        NSInteger hz = (NSInteger)t.hazardTrackingMode;
        d[@"hazard"] = (hz == MTLHazardTrackingModeUntracked ||
                        (hz == MTLHazardTrackingModeDefault && h != nil)) ? @"untracked" : @"tracked";
    } @catch (NSException *ex) {}
    return d;
}
// A texture or sampler (nil: unbound) at index idx of a compute encoder.
static void bind_texture(id enc, id t, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e) return;
    if (!t) {
        [e->texs removeObjectForKey:@(idx)];
        [e->texBufs removeObjectForKey:@(idx)];
        [e->texObjs removeObjectForKey:@(idx)];
        e->textures = (e->texs.count > 0 || e->samplers.count > 0);
        return;
    }
    e->textures = YES;
    if (!e->texs) e->texs = [NSMutableDictionary dictionary];
    e->texs[@(idx)] = texture_dict(t, idx);
    id b = texture_buffer(t);
    if (b) {
        if (!e->texBufs) e->texBufs = [NSMapTable strongToWeakObjectsMapTable];
        [e->texBufs setObject:b forKey:@(idx)];
        [e->texObjs removeObjectForKey:@(idx)];
        register_buffer(b);
        if (!e->mtl4) {
            [e->everBound addObject:b];
            residency_late(e);
        }
    } else {
        [e->texBufs removeObjectForKey:@(idx)];
        id<MTLTexture> rt = root_tex(t);
        if (rt) {
            if (!e->texObjs) e->texObjs = [NSMapTable strongToWeakObjectsMapTable];
            [e->texObjs setObject:rt forKey:@(idx)];
        }
    }
}
static void bind_sampler(id enc, id s, NSUInteger idx) {
    RecEnc *e = enc_state(enc);
    if (!e || idx >= (NSUInteger)NSNotFound) return;
    if (!s) {
        [e->samplers removeIndex:idx];
        e->textures = (e->texs.count > 0 || e->samplers.count > 0);
        return;
    }
    e->textures = YES;
    if (!e->samplers) e->samplers = [NSMutableIndexSet indexSet];
    [e->samplers addIndex:idx];
}
// The bound textures and samplers on a dispatch line; YES when a texture shares a buffer's memory.
MTLREC_INTERNAL BOOL put_textures(NSMutableDictionary *d, RecEnc *e) {
    BOOL mem = NO;
    if (e->texs.count) {
        NSArray *keys = [e->texs.allKeys sortedArrayUsingSelector:@selector(compare:)];
        NSMutableArray *ts = [NSMutableArray array];
        for (NSNumber *k in keys) {
            [ts addObject:e->texs[k]];
            mem = mem || e->texs[k][@"buffer"] != nil;
        }
        d[@"textures"] = ts;
    }
    if (e->samplers.count) {
        NSMutableArray *ss = [NSMutableArray array];
        [e->samplers enumerateIndexesUsingBlock:^(NSUInteger i, BOOL * __unused stop) { [ss addObject:@(i)]; }];
        d[@"samplers"] = ss;
    }
    return mem;
}
static void hook_texture_bindings(Class c) {
    HOOK(c, "setTextures:withRange:", ^void(id self, const __unsafe_unretained id *ts, NSRange rg) {
        ENC_ENTER(_n);
        if (outer && ts) for (NSUInteger i = 0; i < rg.length && rg.location <= NSUIntegerMax - i; i++) bind_texture(self, ts[i], rg.location + i);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, ts, rg);
        ENC_LEAVE;
    });
    HOOK(c, "setSamplerState:atIndex:", ^void(id self, id s, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) bind_sampler(self, s, idx);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, s, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setSamplerState:lodMinClamp:lodMaxClamp:atIndex:", ^void(id self, id s, float lo, float hi, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) bind_sampler(self, s, idx);
        ((void (*)(id, SEL, id, float, float, NSUInteger))_o)(self, _s, s, lo, hi, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setSamplerStates:withRange:", ^void(id self, const __unsafe_unretained id *ss, NSRange rg) {
        ENC_ENTER(_n);
        if (outer && ss) for (NSUInteger i = 0; i < rg.length && rg.location <= NSUIntegerMax - i; i++) bind_sampler(self, ss[i], rg.location + i);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, ss, rg);
        ENC_LEAVE;
    });
    HOOK(c, "setSamplerStates:lodMinClamps:lodMaxClamps:withRange:", ^void(id self, const __unsafe_unretained id *ss, const float *lo, const float *hi, NSRange rg) {
        ENC_ENTER(_n);
        if (outer && ss) for (NSUInteger i = 0; i < rg.length && rg.location <= NSUIntegerMax - i; i++) bind_sampler(self, ss[i], rg.location + i);
        ((void (*)(id, SEL, const __unsafe_unretained id *, const float *, const float *, NSRange))_o)(self, _s, ss, lo, hi, rg);
        ENC_LEAVE;
    });
}
// A blit (or a Metal 4 copy or fill) writes `dst`: a buffer, or a texture whose memory may be a
// buffer's.
static NSUInteger tensor_buffer_offset(id t) {
    @try {
        if ([t respondsToSelector:@selector(bufferOffset)])
            return ((NSUInteger (*)(id, SEL))objc_msgSend)(t, @selector(bufferOffset));
    } @catch (NSException *ex) {}
    return 0;
}
MTLREC_INTERNAL id<MTLBuffer> res_backing_buf(id obj, NSUInteger *outOff) {
    if (!obj) return nil;
    if ([obj conformsToProtocol:@protocol(MTLBuffer)]) return (id<MTLBuffer>)obj;
    if ([obj conformsToProtocol:@protocol(MTLTexture)]) {
        id<MTLTexture> owner = texture_buffer_owner((id<MTLTexture>)obj);
        if (owner && owner.buffer) {
            if (outOff) *outOff = owner.bufferOffset;
            return owner.buffer;
        }
        return nil;
    }
    @try {
        if ([obj respondsToSelector:@selector(buffer)]) {
            id b = [obj buffer];
            if (b && [b conformsToProtocol:@protocol(MTLBuffer)]) {
                if (outOff) *outOff = tensor_buffer_offset(obj);
                return (id<MTLBuffer>)b;
            }
        }
    } @catch (NSException *ex) {}
    return nil;
}
static id<MTLBuffer> tensor_plane_backing_buf(id obj, NSInteger plane, NSUInteger *outOff) {
    if (!obj) return nil;
    if (plane == 0) return res_backing_buf(obj, outOff);
    @try {
        if ([obj respondsToSelector:@selector(auxiliaryPlanes)]) {
            id raw = ((id (*)(id, SEL))objc_msgSend)(obj, @selector(auxiliaryPlanes));
            if ([raw isKindOfClass:[NSArray class]]) {
                for (id ap in (NSArray *)raw) {
                    if ([ap respondsToSelector:@selector(planeType)] &&
                        ((NSInteger (*)(id, SEL))objc_msgSend)(ap, @selector(planeType)) == plane) {
                        id b = [ap respondsToSelector:@selector(buffer)]
                            ? ((id (*)(id, SEL))objc_msgSend)(ap, @selector(buffer)) : nil;
                        if (b && [b conformsToProtocol:@protocol(MTLBuffer)]) {
                            if (outOff && [ap respondsToSelector:@selector(bufferOffset)])
                                *outOff = ((NSUInteger (*)(id, SEL))objc_msgSend)(ap, @selector(bufferOffset));
                            return (id<MTLBuffer>)b;
                        }
                    }
                }
            }
        }
    } @catch (NSException *ex) {}
    return nil;
}
MTLREC_INTERNAL void register_tensor_buffers(id tensor) {
    if (!tensor) return;
    NSUInteger off = 0;
    id<MTLBuffer> b = res_backing_buf(tensor, &off);
    if (b) register_buffer(b);
    @try {
        if ([tensor respondsToSelector:@selector(auxiliaryPlanes)]) {
            id raw = ((id (*)(id, SEL))objc_msgSend)(tensor, @selector(auxiliaryPlanes));
            if ([raw isKindOfClass:[NSArray class]]) {
                for (id ap in (NSArray *)raw) {
                    id ab = [ap respondsToSelector:@selector(buffer)] ? [ap buffer] : nil;
                    if (ab && [ab conformsToProtocol:@protocol(MTLBuffer)]) register_buffer(ab);
                }
            }
        }
    } @catch (NSException *ex) {}
}
MTLREC_INTERNAL void blit_copy_tensor_planes(id enc, id src, NSInteger sp, id dst, NSInteger dp) {
    RecEnc *e = enc_state(enc);
    mtl4_blit_op(e);
    if (!e) return;
    NSUInteger srcOff = 0, dstOff = 0;
    id<MTLBuffer> sb = tensor_plane_backing_buf(src, sp, &srcOff);
    id<MTLBuffer> db = tensor_plane_backing_buf(dst, dp, &dstOff);
    if (!sb && !db) return;
    if (sb) register_buffer(sb);
    if (db) { register_buffer(db); touch(e->cb, db); }
    NSUInteger slen = (sb && sb.length > srcOff) ? (sb.length - srcOff) : 0;
    NSUInteger dlen = (db && db.length > dstOff) ? (db.length - dstOff) : 0;
    NSUInteger nbytes = (slen && dlen) ? MIN(slen, dlen) : (slen ?: dlen);
    if (!g_events_on) return;
    NSMutableDictionary *ev = [@{@"op": @"tensor_copy", @"size": @(nbytes)} mutableCopy];
    if (sb) { ev[@"src"] = bref(sb); ev[@"src_off"] = @(srcOff); }
    if (db) { ev[@"dst"] = bref(db); ev[@"dst_off"] = @(dstOff); }
    enc_event(enc, @"blit", ev);
}
static NSUInteger tex_copy_bytes(NSUInteger bpr, NSUInteger bpi, MTLSize sz, id<MTLBuffer> fallback, NSUInteger off) {
    NSUInteger n = bpi ? bpi * (sz.depth ?: 1) : (bpr * (sz.height ?: 1) * (sz.depth ?: 1));
    if (!n && fallback && fallback.length > off) n = fallback.length - off;
    return n;
}
// A texture or tensor blit copying from `src` to `dst`: resolves buffer-backed textures and
// tensors to their underlying MTLBuffers and emits a named "blit" event for hazard ordering.
MTLREC_INTERNAL void blit_copy_res(id enc, id src, NSUInteger so, id dst, NSUInteger dof, NSUInteger sz) {
    RecEnc *e = enc_state(enc);
    mtl4_blit_op(e);
    if (!e) return;
    NSUInteger srcOff = so, dstOff = dof;
    id<MTLBuffer> sb = res_backing_buf(src, &srcOff);
    id<MTLBuffer> db = res_backing_buf(dst, &dstOff);
    id st = (!sb && src && [src conformsToProtocol:@protocol(MTLTexture)]) ? root_tex(src) : nil;
    id dt = (!db && dst && [dst conformsToProtocol:@protocol(MTLTexture)]) ? root_tex(dst) : nil;
    if (!sb && !db && !st && !dt) return;
    if (sb) register_buffer(sb);
    if (db) { register_buffer(db); touch(e->cb, db); }
    NSUInteger nbytes = sz;
    if (!nbytes) {
        NSUInteger slen = (sb && sb.length > srcOff) ? (sb.length - srcOff) : 0;
        NSUInteger dlen = (db && db.length > dstOff) ? (db.length - dstOff) : 0;
        nbytes = (slen && dlen) ? MIN(slen, dlen) : (slen ?: dlen);
        if (!nbytes && (st || dt)) nbytes = 1;
    }
    if (!g_events_on) return;
    NSMutableDictionary *ev = [@{@"op": @"tex_copy", @"size": @(nbytes)} mutableCopy];
    if (sb) { ev[@"src"] = bref(sb); ev[@"src_off"] = @(srcOff); }
    else if (st) { ev[@"src"] = tex_ref(st); ev[@"src_off"] = @0; }
    if (db) { ev[@"dst"] = bref(db); ev[@"dst_off"] = @(dstOff); }
    else if (dt) { ev[@"dst"] = tex_ref(dt); ev[@"dst_off"] = @0; }
    enc_event(enc, @"blit", ev);
}
// Texture copies of a blit encoder, and of a Metal 4 compute encoder (the same selectors).
MTLREC_INTERNAL void hook_texture_blits(Class c) {
    HOOK(c, "copyFromTexture:sourceSlice:sourceLevel:sourceOrigin:sourceSize:toTexture:destinationSlice:destinationLevel:destinationOrigin:",
         ^void(id self, id src, NSUInteger ss, NSUInteger sl, MTLOrigin so, MTLSize sz, id dst, NSUInteger ds, NSUInteger dl, MTLOrigin dor) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, 0, 0);
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, MTLOrigin, MTLSize, id, NSUInteger, NSUInteger, MTLOrigin))_o)(self, _s, src, ss, sl, so, sz, dst, ds, dl, dor);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTexture:sourceSlice:sourceLevel:toTexture:destinationSlice:destinationLevel:sliceCount:levelCount:",
         ^void(id self, id src, NSUInteger ss, NSUInteger sl, id dst, NSUInteger ds, NSUInteger dl, NSUInteger sc, NSUInteger lc) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, 0, 0);
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, id, NSUInteger, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, src, ss, sl, dst, ds, dl, sc, lc);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTexture:toTexture:", ^void(id self, id src, id dst) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, 0, 0);
        ((void (*)(id, SEL, id, id))_o)(self, _s, src, dst);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromBuffer:sourceOffset:sourceBytesPerRow:sourceBytesPerImage:sourceSize:toTexture:destinationSlice:destinationLevel:destinationOrigin:",
         ^void(id self, id src, NSUInteger so, NSUInteger bpr, NSUInteger bpi, MTLSize sz, id dst, NSUInteger ds, NSUInteger dl, MTLOrigin dor) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, so, dst, 0, tex_copy_bytes(bpr, bpi, sz, src, so));
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, NSUInteger, MTLSize, id, NSUInteger, NSUInteger, MTLOrigin))_o)(self, _s, src, so, bpr, bpi, sz, dst, ds, dl, dor);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromBuffer:sourceOffset:sourceBytesPerRow:sourceBytesPerImage:sourceSize:toTexture:destinationSlice:destinationLevel:destinationOrigin:options:",
         ^void(id self, id src, NSUInteger so, NSUInteger bpr, NSUInteger bpi, MTLSize sz, id dst, NSUInteger ds, NSUInteger dl, MTLOrigin dor, NSUInteger opt) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, so, dst, 0, tex_copy_bytes(bpr, bpi, sz, src, so));
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, NSUInteger, MTLSize, id, NSUInteger, NSUInteger, MTLOrigin, NSUInteger))_o)(self, _s, src, so, bpr, bpi, sz, dst, ds, dl, dor, opt);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTexture:sourceSlice:sourceLevel:sourceOrigin:sourceSize:toBuffer:destinationOffset:destinationBytesPerRow:destinationBytesPerImage:",
         ^void(id self, id src, NSUInteger ss, NSUInteger sl, MTLOrigin so, MTLSize sz, id dst, NSUInteger dof, NSUInteger bpr, NSUInteger bpi) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, dof, tex_copy_bytes(bpr, bpi, sz, dst, dof));
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, MTLOrigin, MTLSize, id, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, src, ss, sl, so, sz, dst, dof, bpr, bpi);
        ENC_LEAVE;
    });
    HOOK(c, "copyFromTexture:sourceSlice:sourceLevel:sourceOrigin:sourceSize:toBuffer:destinationOffset:destinationBytesPerRow:destinationBytesPerImage:options:",
         ^void(id self, id src, NSUInteger ss, NSUInteger sl, MTLOrigin so, MTLSize sz, id dst, NSUInteger dof, NSUInteger bpr, NSUInteger bpi, NSUInteger opt) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, src, 0, dst, dof, tex_copy_bytes(bpr, bpi, sz, dst, dof));
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, MTLOrigin, MTLSize, id, NSUInteger, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, src, ss, sl, so, sz, dst, dof, bpr, bpi, opt);
        ENC_LEAVE;
    });
    HOOK(c, "generateMipmapsForTexture:", ^void(id self, id t) {
        ENC_ENTER(_n);
        if (outer) blit_copy_res(self, t, 0, t, 0, 0);
        ((void (*)(id, SEL, id))_o)(self, _s, t);
        ENC_LEAVE;
    });
}

// The end and the fences of a compute or blit encoder (airlean/hazard/).
static void hook_encoder_order(Class c) {
    HOOK(c, "endEncoding", ^void(id self) {
        ENC_ENTER(_n);
        if (outer) enc_event(self, @"end", nil);
        ((void (*)(id, SEL))_o)(self, _s);
        ENC_LEAVE;
    });
    HOOK(c, "updateFence:", ^void(id self, id f) {
        ENC_ENTER(_n);
        if (outer && f) enc_event(self, @"fence_update", @{@"fence": @(obj_uid(f))});
        ((void (*)(id, SEL, id))_o)(self, _s, f);
        ENC_LEAVE;
    });
    HOOK(c, "waitForFence:", ^void(id self, id f) {
        ENC_ENTER(_n);
        if (outer && f) enc_event(self, @"fence_wait", @{@"fence": @(obj_uid(f))});
        ((void (*)(id, SEL, id))_o)(self, _s, f);
        ENC_LEAVE;
    });
    HOOK(c, "barrierAfterQueueStages:beforeStages:", ^void(id self, NSUInteger afterQ, NSUInteger before) {
        ENC_ENTER(_n);
        if (outer)
            enc_event(self, @"q_barrier", @{@"kind": @"consumer", @"after": @(afterQ), @"before": @(before), @"vis": @1});
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, afterQ, before);
        ENC_LEAVE;
    });
}
// Commands of a blit encoder, and of a Metal 4 compute encoder, that change indirect commands
// on the GPU.
MTLREC_INTERNAL void hook_icb_blits(Class c) {
    HOOK(c, "resetCommandsInBuffer:withRange:", ^void(id self, id icb, NSRange rg) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            icb_gpu_changed(icb, rg);
            RecICB *is = icb_state(icb);
            if (is && rg.length) {
                LOCK;
                if (rg.location == 0 && rg.length >= is->maxCount) {
                    is->gpuWritten = NO;
                    is->postWriteBlit = NO;
                    is->hasIcbCopy = NO;
                    [is->producerSeqs removeAllObjects];
                } else if (is->gpuWritten) {
                    is->postWriteBlit = YES;
                }
                UNLOCK;
            }
            mtl4_blit_op(e);
            if (g_events_on && e && icb && rg.length) {
                emit(@{@"ev": @"blit", @"op": @"icb_reset", @"enc": @(e->eid),
                       @"cb": @(e->cb ? e->cb->cbid : 0),
                       @"dst": icb_ref(icb), @"dst_off": @(rg.location), @"size": @(rg.length)});
            }
        }
        ((void (*)(id, SEL, id, NSRange))_o)(self, _s, icb, rg);
        ENC_LEAVE;
    });
    HOOK(c, "copyIndirectCommandBuffer:sourceRange:destination:destinationIndex:", ^void(id self, id src, NSRange rg, id dst, NSUInteger di) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            icb_gpu_changed(dst, NSMakeRange(di, rg.length));
            RecICB *ds = icb_state(dst);
            if (ds && rg.length) {
                LOCK;
                ds->hasIcbCopy = YES;
                if (ds->gpuWritten) ds->postWriteBlit = YES;
                UNLOCK;
            }
            mtl4_blit_op(e);
            if (g_events_on && e && rg.length && (src || dst)) {
                NSMutableDictionary *ev = [@{@"ev": @"blit", @"op": @"icb_copy", @"enc": @(e->eid),
                                             @"cb": @(e->cb ? e->cb->cbid : 0), @"size": @(rg.length)} mutableCopy];
                if (src) { ev[@"src"] = icb_ref(src); ev[@"src_off"] = @(rg.location); }
                if (dst) { ev[@"dst"] = icb_ref(dst); ev[@"dst_off"] = @(di); }
                emit(ev);
            }
        }
        ((void (*)(id, SEL, id, NSRange, id, NSUInteger))_o)(self, _s, src, rg, dst, di);
        ENC_LEAVE;
    });
    HOOK(c, "optimizeIndirectCommandBuffer:withRange:", ^void(id self, id icb, NSRange rg) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            icb_gpu_changed(icb, rg);
            mtl4_blit_op(e);
            if (g_events_on && e && icb && rg.length) {
                emit(@{@"ev": @"blit", @"op": @"icb_optimize", @"enc": @(e->eid),
                       @"cb": @(e->cb ? e->cb->cbid : 0),
                       @"dst": icb_ref(icb), @"dst_off": @(rg.location), @"size": @(rg.length)});
            }
        }
        ((void (*)(id, SEL, id, NSRange))_o)(self, _s, icb, rg);
        ENC_LEAVE;
    });
}

// --------------------------------------------------------------------------- compute encoder
MTLREC_INTERNAL void hook_compute_encoder_class(Class c) {
    CLAIM_GUARD(@"compute_encoder", c);
    hook_texture_bindings(c);
    hook_encoder_order(c);
    HOOK(c, "setComputePipelineState:", ^void(id self, id pso) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e) e->pso = pso; }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        ENC_LEAVE;
    });
    HOOK(c, "setBuffer:offset:atIndex:", ^void(id self, id b, NSUInteger off, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) set_buf(self, b, off, NOSTRIDE, idx);
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, b, off, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setBuffer:offset:attributeStride:atIndex:", ^void(id self, id b, NSUInteger off, NSUInteger st, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) set_buf(self, b, off, st, idx);
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, b, off, st, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *offs, NSRange rg) {
        ENC_ENTER(_n);
        if (outer && rg.location < MAXB) {
            NSUInteger lim = MIN(rg.length, MAXB - rg.location);
            for (NSUInteger i = 0; i < lim; i++) set_buf(self, bs ? bs[i] : nil, offs ? offs[i] : 0, NOSTRIDE, rg.location + i);
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, offs, rg);
        ENC_LEAVE;
    });
    HOOK(c, "setBuffers:offsets:attributeStrides:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *offs, const NSUInteger *strides, NSRange rg) {
        ENC_ENTER(_n);
        if (outer && rg.location < MAXB) {
            NSUInteger lim = MIN(rg.length, MAXB - rg.location);
            for (NSUInteger i = 0; i < lim; i++) set_buf(self, bs ? bs[i] : nil, offs ? offs[i] : 0, strides ? strides[i] : NOSTRIDE, rg.location + i);
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, const NSUInteger *, NSRange))_o)(self, _s, bs, offs, strides, rg);
        ENC_LEAVE;
    });
    HOOK(c, "setBufferOffset:atIndex:", ^void(id self, NSUInteger off, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e && idx < MAXB) e->offs[idx] = off; }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, off, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setBufferOffset:attributeStride:atIndex:", ^void(id self, NSUInteger off, NSUInteger st, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e && idx < MAXB) { e->offs[idx] = off; e->strides[idx] = st; } }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, off, st, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setBytes:length:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) set_bytes(self, p, len, NOSTRIDE, idx);
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setBytes:length:attributeStride:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger st, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) set_bytes(self, p, len, st, idx);
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, p, len, st, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setThreadgroupMemoryLength:atIndex:", ^void(id self, NSUInteger len, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e && idx < MAXB) { e->tgmem[idx] = len; e->tgset[idx] = YES; } }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, len, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setTexture:atIndex:", ^void(id self, id t, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) bind_texture(self, t, idx);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, t, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setVisibleFunctionTable:atBufferIndex:", ^void(id self, id t, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) vft_bind(enc_state(self), t, idx);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, t, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setVisibleFunctionTables:withBufferRange:", ^void(id self, const __unsafe_unretained id *ts, NSRange range) {
        ENC_ENTER(_n);
        if (outer && range.location < MAXB) {
            NSUInteger lim = MIN(range.length, MAXB - range.location);
            for (NSUInteger i = 0; i < lim; i++) vft_bind(enc_state(self), ts ? ts[i] : nil, range.location + i);
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, ts, range);
        ENC_LEAVE;
    });
    HOOK(c, "setIntersectionFunctionTable:atBufferIndex:", ^void(id self, id t, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) rt_bind(self, t, idx);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, t, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setIntersectionFunctionTables:withBufferRange:", ^void(id self, const __unsafe_unretained id *ts, NSRange range) {
        ENC_ENTER(_n);
        if (outer && range.location < MAXB) {
            NSUInteger lim = MIN(range.length, MAXB - range.location);
            for (NSUInteger i = 0; i < lim; i++) rt_bind(self, ts ? ts[i] : nil, range.location + i);
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, ts, range);
        ENC_LEAVE;
    });
    HOOK(c, "setAccelerationStructure:atBufferIndex:", ^void(id self, id a, NSUInteger idx) {
        ENC_ENTER(_n);
        if (outer) rt_bind_accel(self, a, idx);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, a, idx);
        ENC_LEAVE;
    });
    HOOK(c, "setStageInRegion:", ^void(id self, MTLRegion rg) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e) e->stageIn = YES; }
        ((void (*)(id, SEL, MTLRegion))_o)(self, _s, rg);
        ENC_LEAVE;
    });
    HOOK(c, "setStageInRegionWithIndirectBuffer:indirectBufferOffset:", ^void(id self, id ib, NSUInteger off) {
        ENC_ENTER(_n);
        if (outer) { RecEnc *e = enc_state(self); if (e) e->stageIn = YES; }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, ib, off);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreadgroups:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) record_dispatch(self, @"threadgroups", g, t, nil);
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreads:threadsPerThreadgroup:", ^void(id self, MTLSize g, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) record_dispatch(self, @"threads", g, t, nil);
        ((void (*)(id, SEL, MTLSize, MTLSize))_o)(self, _s, g, t);
        ENC_LEAVE;
    });
    HOOK(c, "dispatchThreadgroupsWithIndirectBuffer:indirectBufferOffset:threadsPerThreadgroup:", ^void(id self, id<MTLBuffer> ib, NSUInteger off, MTLSize t) {
        ENC_ENTER(_n);
        if (outer) {
            emit_indirect_read(self, @"indirect_args", ib, off, 12);
            // Resolve the grid from the indirect buffer when its contents are already final.
            RecEnc *e = enc_state(self);
            BOOL dirty = is_dirty(ib) || waits_pending() || enqueued_ahead(e ? e->cb : nil);
            if (!dirty && cpu_visible(ib) && ib.length >= 12 && off <= ib.length - 12) {
                uint32_t g[3];
                int gsup = guard_suppress_push();
                memcpy(g, (const uint8_t *)ib.contents + off, 12);
                guard_suppress_pop(gsup);
                uint64_t h = snap_hash((const uint8_t *)g, 12);
                t_seq_out = -1;
                record_dispatch(self, @"threadgroups", MTLSizeMake(g[0], g[1], g[2]), t, @"indirect(resolved-at-encode)");
                if (e && e->cb && t_seq_out >= 0) {
                    NSArray *chk = @[@(t_seq_out), wbox(ib), @(off), @(12), @(h), @"*indirect*"];
                    LOCK; [e->cb->checks addObject:chk]; UNLOCK;
                }
            } else {
                t_ind = ib;
                t_ind_off = off;
                record_dispatch(self, @"indirect", MTLSizeMake(0, 0, 0), t, @"indirect(unresolved)");
                t_ind = nil;
            }
            if (e) touch(e->cb, ib);
        }
        ((void (*)(id, SEL, id, NSUInteger, MTLSize))_o)(self, _s, ib, off, t);
        ENC_LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:withRange:", ^void(id self, id icb, NSRange rg) {
        ENC_ENTER(_n);
        if (outer) (void)execute_icb(self, icb, rg, @"range");
        ((void (*)(id, SEL, id, NSRange))_o)(self, _s, icb, rg);
        ENC_LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:indirectBuffer:indirectBufferOffset:", ^void(id self, id icb, id<MTLBuffer> ib, NSUInteger off) {
        ENC_ENTER(_n);
        if (outer) {
            if (ib) emit_indirect_read(self, @"icb_range", ib, off, 8);
            // the range (location, length as uint32) comes from a GPU buffer: usable when final
            RecEnc *e = enc_state(self);
            RecICB *s = icb_state(icb);
            BOOL resolved = NO;
            if (ib && s && !is_dirty(ib) && !waits_pending() && !enqueued_ahead(e ? e->cb : nil)
                && cpu_visible(ib) && ib.length >= 8 && off <= ib.length - 8) {
                uint32_t rv[2];
                int gsup = guard_suppress_push();
                memcpy(rv, (const uint8_t *)ib.contents + off, 8);
                guard_suppress_pop(gsup);
                if (rv[0] <= s->maxCount && rv[1] <= s->maxCount - rv[0] && rv[1] > 0) {
                    uint64_t h = snap_hash((const uint8_t *)rv, 8);
                    NSArray *icbSeqs = execute_icb(self, icb, NSMakeRange(rv[0], rv[1]), @"indirect-range");
                    if (e) touch(e->cb, ib);
                    if (e && e->cb && icbSeqs.count) {
                        LOCK;
                        for (NSNumber *sq in icbSeqs)
                            [e->cb->checks addObject:@[sq, wbox(ib), @(off), @(8), @(h), @"*indirect*"]];
                        UNLOCK;
                    }
                    resolved = YES;
                }
            }
            if (!resolved) {
                if (ib) execute_icb_pending(self, icb, ib, off);
                else note_unsupported(@"executeCommandsInBuffer with a GPU-written range (not recorded)");
            }
        }
        ((void (*)(id, SEL, id, id, NSUInteger))_o)(self, _s, icb, ib, off);
        ENC_LEAVE;
    });
    HOOK(c, "useResource:usage:", ^void(id self, id r, NSUInteger u) {
        ENC_ENTER(_n);
        if (outer && r) {
            RecEnc *e = enc_state(self);
            if (e) {
                [e->used addObject:r];
                NSString *rid = buf_id(r);
                e->usedUsage[rid] = @([e->usedUsage[rid] unsignedIntegerValue] | u);
            }
            residency_late(e);
            if ([r conformsToProtocol:@protocol(MTLBuffer)]) register_buffer(r);
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, r, u);
        ENC_LEAVE;
    });
    HOOK(c, "useResources:count:usage:", ^void(id self, const __unsafe_unretained id *rs, NSUInteger n, NSUInteger u) {
        ENC_ENTER(_n);
        if (outer && rs && n) {
            RecEnc *e = enc_state(self);
            BOOL added = NO;
            for (NSUInteger i = 0; i < n; i++) {
                if (!rs[i]) continue;
                added = YES;
                if (e) {
                    [e->used addObject:rs[i]];
                    NSString *rid = buf_id(rs[i]);
                    e->usedUsage[rid] = @([e->usedUsage[rid] unsignedIntegerValue] | u);
                }
                if ([rs[i] conformsToProtocol:@protocol(MTLBuffer)]) register_buffer(rs[i]);
            }
            if (added) residency_late(e);
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger, NSUInteger))_o)(self, _s, rs, n, u);
        ENC_LEAVE;
    });
    HOOK(c, "useHeap:", ^void(id self, id h) {
        ENC_ENTER(_n);
        if (outer && h) {
            RecEnc *e = enc_state(self);
            if (e) { e->heaps = YES; [e->usedHeaps addObject:h]; }
            residency_late(e);
        }
        ((void (*)(id, SEL, id))_o)(self, _s, h);
        ENC_LEAVE;
    });
    HOOK(c, "useHeaps:count:", ^void(id self, const __unsafe_unretained id *hs, NSUInteger n) {
        ENC_ENTER(_n);
        if (outer && hs && n) {
            RecEnc *e = enc_state(self);
            BOOL added = NO;
            for (NSUInteger i = 0; i < n; i++) {
                if (!hs[i]) continue;
                added = YES;
                if (e) [e->usedHeaps addObject:hs[i]];
            }
            if (added) {
                if (e) e->heaps = YES;
                residency_late(e);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, hs, n);
        ENC_LEAVE;
    });
    // ---- ordering inside / across encoders (airlean/hazard/)
    HOOK(c, "memoryBarrierWithScope:", ^void(id self, NSUInteger scope) {
        ENC_ENTER(_n);
        if (outer) enc_event(self, @"barrier", @{@"scope": @(scope)});
        RecEnc *e = outer && (scope & MTLBarrierScopeBuffers) ? enc_state(self) : nil;
        if (e && e->concurrent) { LOCK; e->group = [NSMutableArray array]; UNLOCK; }
        ((void (*)(id, SEL, NSUInteger))_o)(self, _s, scope);
        ENC_LEAVE;
    });
    HOOK(c, "memoryBarrierWithResources:count:", ^void(id self, const __unsafe_unretained id *rs, NSUInteger n) {
        ENC_ENTER(_n);
        if (outer) {
            NSMutableArray *refs = [NSMutableArray array];
            if (rs) {
                for (NSUInteger i = 0; i < n; i++) {
                    if (!rs[i]) continue;
                    id<MTLBuffer> bb = res_backing_buf(rs[i], NULL);
                    if (bb) [refs addObject:bref(bb)];
                    else if ([rs[i] conformsToProtocol:@protocol(MTLTexture)]) [refs addObject:tex_ref(rs[i])];
                    else [refs addObject:bref(rs[i])];
                }
            }
            enc_event(self, @"barrier", @{@"resources": refs});
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, rs, n);
        ENC_LEAVE;
    });
}

// --------------------------------------------------------------------------- blit encoder
static void blit_touch(id enc, id buf) {
    RecEnc *e = enc_state(enc);
    if (e) touch(e->cb, buf);
}
MTLREC_INTERNAL void hook_blit_encoder_class(Class c) {
    CLAIM_GUARD(@"blit_encoder", c);
    hook_texture_blits(c);
    hook_icb_blits(c);
    hook_encoder_order(c);
    HOOK(c, "copyFromBuffer:sourceOffset:toBuffer:destinationOffset:size:", ^void(id self, id src, NSUInteger so, id dst, NSUInteger dof, NSUInteger sz) {
        ENC_ENTER(_n);
        if (outer) {
            RecEnc *e = enc_state(self);
            if (e && src) touch_read(e->cb, src);
            blit_touch(self, dst);
            if (g_events_on) enc_event(self, @"blit", @{@"op": @"copy", @"src": bref(src), @"src_off": @(so),
                                                        @"dst": bref(dst), @"dst_off": @(dof), @"size": @(sz)});
        }
        ((void (*)(id, SEL, id, NSUInteger, id, NSUInteger, NSUInteger))_o)(self, _s, src, so, dst, dof, sz);
        ENC_LEAVE;
    });
    HOOK(c, "fillBuffer:range:value:", ^void(id self, id buf, NSRange rg, uint8_t v) {
        ENC_ENTER(_n);
        if (outer) {
            blit_touch(self, buf);
            if (g_events_on) enc_event(self, @"blit", @{@"op": @"fill", @"dst": bref(buf), @"dst_off": @(rg.location),
                                                        @"size": @(rg.length), @"value": @(v)});
        }
        ((void (*)(id, SEL, id, NSRange, uint8_t))_o)(self, _s, buf, rg, v);
        ENC_LEAVE;
    });
    HOOK(c, "resolveCounters:inRange:destinationBuffer:destinationOffset:", ^void(id self, id sb, NSRange rg, id<MTLBuffer> dst, NSUInteger dof) {
        ENC_ENTER(_n);
        if (outer && dst) {
            register_buffer(dst);
            blit_touch(self, dst);
            NSUInteger sz = (dst.length > dof) ? (dst.length - dof) : 0;
            if (g_events_on) enc_event(self, @"blit", @{@"op": @"resolve_counters", @"dst": bref(dst),
                                                        @"dst_off": @(dof), @"size": @(sz)});
        }
        ((void (*)(id, SEL, id, NSRange, id, NSUInteger))_o)(self, _s, sb, rg, dst, dof);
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
}

// --------------------------------------------------------------------------- intersection function tables
static void hook_ift_class(Class c) {
    CLAIM_GUARD(@"ift", c);
    HOOK(c, "setFunction:atIndex:", ^void(id self, id fn, NSUInteger idx) {
        ENTER(_n);
        if (outer && g_events_on) {
            emit(@{@"ev": @"ift_set", @"uid": @(obj_uid(self)), @"slot": @(idx)});
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, fn, idx);
        LEAVE;
    });
    HOOK(c, "setFunctions:withRange:", ^void(id self, const __unsafe_unretained id *fns, NSRange rg) {
        ENTER(_n);
        if (outer && g_events_on && rg.length > 0) {
            long uid = obj_uid(self);
            NSUInteger lim = MIN(rg.length, (NSUInteger)65536);
            for (NSUInteger i = 0; i < lim; i++) {
                if (i > NSUIntegerMax - rg.location) break;
                emit(@{@"ev": @"ift_set", @"uid": @(uid), @"slot": @(rg.location + i)});
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, fns, rg);
        LEAVE;
    });
    HOOK(c, "setOpaqueTriangleIntersectionFunctionWithSignature:atIndex:", ^void(id self, NSUInteger sig, NSUInteger idx) {
        ENTER(_n);
        if (outer && g_events_on) {
            emit(@{@"ev": @"ift_set", @"uid": @(obj_uid(self)), @"slot": @(idx)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, sig, idx);
        LEAVE;
    });
    HOOK(c, "setOpaqueTriangleIntersectionFunctionWithSignature:withRange:", ^void(id self, NSUInteger sig, NSRange rg) {
        ENTER(_n);
        if (outer && g_events_on && rg.length > 0) {
            long uid = obj_uid(self);
            NSUInteger lim = MIN(rg.length, (NSUInteger)65536);
            for (NSUInteger i = 0; i < lim; i++) {
                if (i > NSUIntegerMax - rg.location) break;
                emit(@{@"ev": @"ift_set", @"uid": @(uid), @"slot": @(rg.location + i)});
            }
        }
        ((void (*)(id, SEL, NSUInteger, NSRange))_o)(self, _s, sig, rg);
        LEAVE;
    });
    HOOK(c, "setOpaqueCurveIntersectionFunctionWithSignature:atIndex:", ^void(id self, NSUInteger sig, NSUInteger idx) {
        ENTER(_n);
        if (outer && g_events_on) {
            emit(@{@"ev": @"ift_set", @"uid": @(obj_uid(self)), @"slot": @(idx)});
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, sig, idx);
        LEAVE;
    });
    HOOK(c, "setOpaqueCurveIntersectionFunctionWithSignature:withRange:", ^void(id self, NSUInteger sig, NSRange rg) {
        ENTER(_n);
        if (outer && g_events_on && rg.length > 0) {
            long uid = obj_uid(self);
            NSUInteger lim = MIN(rg.length, (NSUInteger)65536);
            for (NSUInteger i = 0; i < lim; i++) {
                if (i > NSUIntegerMax - rg.location) break;
                emit(@{@"ev": @"ift_set", @"uid": @(uid), @"slot": @(rg.location + i)});
            }
        }
        ((void (*)(id, SEL, NSUInteger, NSRange))_o)(self, _s, sig, rg);
        LEAVE;
    });
}

static void ift_created(id ift, id desc) {
    if (!ift) return;
    register_rid_kind(ift, RID_IFT);
    if (g_events_on) {
        NSUInteger cap = 0;
        BOOL gotCap = NO;
        @try {
            if (desc && [desc respondsToSelector:@selector(functionCount)]) {
                cap = [(MTLIntersectionFunctionTableDescriptor *)desc functionCount];
                gotCap = YES;
            }
        } @catch (NSException *ex) { gotCap = NO; }
        if (gotCap) {
            emit(@{@"ev": @"ift_create", @"uid": @(obj_uid(ift)), @"capacity": @(cap)});
        }
    }
    hook_ift_class(object_getClass(ift));
}

MTLREC_INTERNAL void hook_pso_ift_class(Class c) {
    CLAIM_GUARD(@"pso_ift", c);
    HOOK(c, "newIntersectionFunctionTableWithDescriptor:", ^void *(id self, id desc) {
        ENTER(_n);
        void *r = ((IMP_oo)_o)(self, _s, desc);
        if (outer && r) ift_created((__bridge id)r, desc);
        LEAVE; return r;
    });
    HOOK(c, "newIntersectionFunctionTableWithDescriptor:stage:", ^void *(id self, id desc, NSUInteger stage) {
        ENTER(_n);
        void *r = ((void *(*)(id, SEL, id, NSUInteger))_o)(self, _s, desc, stage);
        if (outer && r) ift_created((__bridge id)r, desc);
        LEAVE; return r;
    });
}

