// render_io.m — Render command encoder and IO command queue hooks
#import "internal.h"

// --------------------------------------------------------------------------- render command encoder

@implementation RecRenderEnc
@end

static const void *kRenderEnc = &kRenderEnc;

MTLREC_INTERNAL RecRenderEnc *render_enc_state(id enc) {
    return enc ? objc_getAssociatedObject(enc, kRenderEnc) : nil;
}

MTLREC_INTERNAL void render_enc_set_state(id enc, RecRenderEnc *e) {
    if (enc && e) objc_setAssociatedObject(enc, kRenderEnc, e, OBJC_ASSOCIATION_RETAIN);
}

MTLREC_INTERNAL RecTexSubres resolve_tex_subres(id<MTLTexture> tex) {
    RecTexSubres r = {0, 0, 0, 0, 0};
    if (!tex) return r;
    NSUInteger baseLevel = 0, baseSlice = 0;
    NSUInteger levelCount = 1, sliceCount = 1;
    id<MTLTexture> cur = tex;
    @try {
        if ([tex respondsToSelector:@selector(mipmapLevelCount)]) {
            NSUInteger mc = tex.mipmapLevelCount;
            if (mc > 0) levelCount = mc;
        }
        if ([tex respondsToSelector:@selector(arrayLength)]) {
            NSUInteger al = tex.arrayLength;
            if (al > 0) sliceCount = al;
        }
        if ([tex respondsToSelector:@selector(textureType)]) {
            MTLTextureType tt = tex.textureType;
            if (tt == MTLTextureTypeCube || tt == MTLTextureTypeCubeArray) {
                sliceCount *= 6;
            }
        }
        for (int depth = 0; depth < 32; depth++) {
            if (![cur respondsToSelector:@selector(parentTexture)]) break;
            id<MTLTexture> parent = cur.parentTexture;
            if (!parent) break;
            if ([cur respondsToSelector:@selector(parentRelativeLevel)]) {
                baseLevel += cur.parentRelativeLevel;
            }
            if ([cur respondsToSelector:@selector(parentRelativeSlice)]) {
                baseSlice += cur.parentRelativeSlice;
            }
            cur = parent;
        }
    } @catch (NSException *ex) {}
    // Keep the root MTLTexture's own UID rather than collapsing buffer-backed textures to their
    // backing MTLBuffer UID so disjoint textures sub-allocated from one buffer never alias.
    r.uid = (uint64_t)obj_uid(cur);
    r.levelLo = (uint32_t)baseLevel;
    r.levelHi = (uint32_t)(baseLevel + levelCount);
    r.sliceLo = (uint32_t)baseSlice;
    r.sliceHi = (uint32_t)(baseSlice + sliceCount);
    return r;
}

MTLREC_INTERNAL NSDictionary *render_pass_att_dict(MTLRenderPassAttachmentDescriptor *att, NSString *slot) {
    if (!att) return nil;
    id<MTLTexture> tex = nil;
    id<MTLTexture> rtex = nil;
    NSUInteger loadAct = 0, storeAct = 0, storageMode = 0, sampleCount = 1, level = 0, slice = 0;
    @try {
        tex = att.texture;
        if (!tex) return nil;
        loadAct = (NSUInteger)att.loadAction;
        storeAct = (NSUInteger)att.storeAction;
        storageMode = (NSUInteger)tex.storageMode;
        rtex = att.resolveTexture;
        sampleCount = tex.sampleCount ?: 1;
        level = att.level;
        slice = att.slice;
    } @catch (NSException *ex) {
        return nil;
    }
    RecTexSubres sr = resolve_tex_subres(tex);
    RecTexSubres rsr = rtex ? resolve_tex_subres(rtex) : (RecTexSubres){0};
    return @{
        @"uid": @(sr.uid),
        @"slot": slot,
        @"load_action": @(loadAct),
        @"store_action": @(storeAct),
        @"storage_mode": @(storageMode),
        @"resolve_uid": @(rsr.uid),
        @"sample_count": @(sampleCount),
        @"level": @((NSUInteger)sr.levelLo + level),
        @"slice": @((NSUInteger)sr.sliceLo + slice),
    };
}

MTLREC_INTERNAL NSDictionary *render_pass_info(id descObj) {
    NSMutableDictionary *info = [NSMutableDictionary dictionary];
    NSMutableArray *colors = [NSMutableArray array];
    NSUInteger w = 0, h = 0;
    @try {
        if ([descObj respondsToSelector:@selector(renderTargetWidth)]) w = [(MTLRenderPassDescriptor *)descObj renderTargetWidth];
        if ([descObj respondsToSelector:@selector(renderTargetHeight)]) h = [(MTLRenderPassDescriptor *)descObj renderTargetHeight];
        MTLRenderPassColorAttachmentDescriptorArray *cas = [descObj respondsToSelector:@selector(colorAttachments)]
            ? [(MTLRenderPassDescriptor *)descObj colorAttachments] : nil;
        for (NSUInteger i = 0; cas && i < 8; i++) {
            MTLRenderPassColorAttachmentDescriptor *ca = cas[i];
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
        MTLRenderPassDepthAttachmentDescriptor *da = [descObj respondsToSelector:@selector(depthAttachment)]
            ? [(MTLRenderPassDescriptor *)descObj depthAttachment] : nil;
        id<MTLTexture> dtex = da ? da.texture : nil;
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
        MTLRenderPassStencilAttachmentDescriptor *sa = [descObj respondsToSelector:@selector(stencilAttachment)]
            ? [(MTLRenderPassDescriptor *)descObj stencilAttachment] : nil;
        id<MTLTexture> stex = sa ? sa.texture : nil;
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

MTLREC_INTERNAL void render_set_color_store_action(id enc, NSUInteger storeAction, NSUInteger idx) {
    RecRenderEnc *e = render_enc_state(enc);
    if (!e || idx >= 8) return;
    NSDictionary *upd = nil;
    long cbid = 0, eid = 0;
    BOOL emitUpd = NO;
    os_unfair_lock_lock(&e->lock);
    NSDictionary *cur = e->colorAtts[idx];
    if (cur) {
        NSUInteger prev = [cur[@"store_action"] unsignedIntegerValue];
        NSMutableDictionary *m = [cur mutableCopy];
        m[@"store_action"] = @(storeAction);
        e->colorAtts[idx] = m;
        if (prev == (NSUInteger)MTLStoreActionUnknown && storeAction != (NSUInteger)MTLStoreActionUnknown) {
            upd = m;
            cbid = e->cb ? e->cb->cbid : 0;
            eid = e->eid;
            emitUpd = YES;
        }
    }
    os_unfair_lock_unlock(&e->lock);
    if (emitUpd && g_events_on && upd) {
        emit(@{@"ev": @"render_pass", @"cb": @(cbid), @"enc": @(eid), @"attachments": @[upd]});
    }
}

MTLREC_INTERNAL void render_set_depth_store_action(id enc, NSUInteger storeAction) {
    RecRenderEnc *e = render_enc_state(enc);
    if (!e) return;
    NSDictionary *upd = nil;
    long cbid = 0, eid = 0;
    BOOL emitUpd = NO;
    os_unfair_lock_lock(&e->lock);
    NSDictionary *cur = e->depthAtt;
    if (cur) {
        NSUInteger prev = [cur[@"store_action"] unsignedIntegerValue];
        NSMutableDictionary *m = [cur mutableCopy];
        m[@"store_action"] = @(storeAction);
        e->depthAtt = m;
        if (prev == (NSUInteger)MTLStoreActionUnknown && storeAction != (NSUInteger)MTLStoreActionUnknown) {
            upd = m;
            cbid = e->cb ? e->cb->cbid : 0;
            eid = e->eid;
            emitUpd = YES;
        }
    }
    os_unfair_lock_unlock(&e->lock);
    if (emitUpd && g_events_on && upd) {
        emit(@{@"ev": @"render_pass", @"cb": @(cbid), @"enc": @(eid), @"attachments": @[upd]});
    }
}

MTLREC_INTERNAL void render_set_stencil_store_action(id enc, NSUInteger storeAction) {
    RecRenderEnc *e = render_enc_state(enc);
    if (!e) return;
    NSDictionary *upd = nil;
    long cbid = 0, eid = 0;
    BOOL emitUpd = NO;
    os_unfair_lock_lock(&e->lock);
    NSDictionary *cur = e->stencilAtt;
    if (cur) {
        NSUInteger prev = [cur[@"store_action"] unsignedIntegerValue];
        NSMutableDictionary *m = [cur mutableCopy];
        m[@"store_action"] = @(storeAction);
        e->stencilAtt = m;
        if (prev == (NSUInteger)MTLStoreActionUnknown && storeAction != (NSUInteger)MTLStoreActionUnknown) {
            upd = m;
            cbid = e->cb ? e->cb->cbid : 0;
            eid = e->eid;
            emitUpd = YES;
        }
    }
    os_unfair_lock_unlock(&e->lock);
    if (emitUpd && g_events_on && upd) {
        emit(@{@"ev": @"render_pass", @"cb": @(cbid), @"enc": @(eid), @"attachments": @[upd]});
    }
}

MTLREC_INTERNAL void render_set_color_attachment_map(id enc, id mapping) {
    RecRenderEnc *e = render_enc_state(enc);
    if (!e) return;
    BOOL hasMap = (mapping != nil);
    int8_t map[8];
    for (int i = 0; i < 8; i++) map[i] = -1;
    if (hasMap) {
#if defined(__MAC_26_0)
        if (@available(macOS 26.0, *)) {
            @try {
                if ([mapping respondsToSelector:@selector(getPhysicalIndexForLogicalIndex:)]) {
                    MTLLogicalToPhysicalColorAttachmentMap *m = (MTLLogicalToPhysicalColorAttachmentMap *)mapping;
                    for (NSUInteger i = 0; i < 8; i++) {
                        NSUInteger phys = [m getPhysicalIndexForLogicalIndex:i];
                        map[i] = (phys < 8) ? (int8_t)phys : -1;
                    }
                }
            } @catch (NSException *ex) {
                for (int i = 0; i < 8; i++) map[i] = -1;
            }
        }
#endif
    }
    os_unfair_lock_lock(&e->lock);
    e->hasColorAttMap = hasMap;
    memcpy(e->colorAttMap, map, sizeof(e->colorAttMap));
    os_unfair_lock_unlock(&e->lock);
}

static uint8_t render_remap_color_write_mask(BOOL hasMap, const int8_t map[8], uint8_t logicalMask) {
    if (!hasMap) return logicalMask;
    uint8_t out = 0;
    for (int i = 0; i < 8; i++) {
        if (logicalMask & (uint8_t)(1u << i)) {
            int8_t phys = map[i];
            if (phys >= 0 && phys < 8) out |= (uint8_t)(1u << phys);
        }
    }
    return out;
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

static void render_snapshot_stage(NSString *stageName, BOOL isPrimary,
                                  id __strong *bufs, const uint64_t *bufUids,
                                  const NSUInteger *offs, const NSUInteger *strides,
                                  NSData *__strong *bytes, const BOOL *nils,
                                  RecCB *cb, long seq,
                                  NSMutableArray *outBufs, NSMutableArray *outBytes,
                                  NSMutableArray *outNils, NSMutableArray *touchedBufs,
                                  NSMutableArray *freedUids,
                                  NSMutableArray *stageBounds, NSMutableDictionary *stageRaw,
                                  NSMutableSet *known, NSMutableArray *scan,
                                  NSMutableArray *extraRes, NSMutableDictionary *resDicts) {
    for (int i = 0; i < MAXB; i++) {
        if (bytes[i]) {
            NSMutableDictionary *bd = [@{
                @"index": @(i),
                @"data": [bytes[i] base64EncodedStringWithOptions:0],
            } mutableCopy];
            if (strides && strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(strides[i]);
            [outBytes addObject:bd];
            if (stageRaw) {
                NSString *sk = [NSString stringWithFormat:@"%@:%d", stageName, i];
                stageRaw[sk] = bytes[i];
            }
            if (stageBounds) [stageBounds addObject:@[stageName, @(i), [NSNull null], @0, @YES]];
            if (scan) [scan addObject:@[isPrimary ? @"bytes" : @"aux_bytes", @(i), bytes[i], @0, stageName]];
            continue;
        }
        if (nils[i]) {
            if (outNils) [outNils addObject:@(i)];
            continue;
        }
        id<MTLBuffer> b = bufs[i];
        if (!b) {
            if (bufUids && bufUids[i] != 0 && freedUids) {
                [freedUids addObject:@[stageName, @(i), @(bufUids[i])]];
            }
            continue;
        }
        NSData *raw = nil;
        NSMutableDictionary *bd = binding_dict(b, i, offs[i], &raw, cb, seq);
        if (strides && strides[i] != NOSTRIDE) bd[@"attribute_stride"] = @(strides[i]);
        [outBufs addObject:bd];
        [touchedBufs addObject:b];
        NSString *bid = buf_id(b);
        if (stageBounds) [stageBounds addObject:@[stageName, @(i), b, @(offs[i]), @NO]];
        if (raw.length && stageRaw) {
            NSData *slice = raw.length <= SCAN_BUFFER_MAX ? raw :
                            [raw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)];
            NSString *sk = [NSString stringWithFormat:@"%@:%d", stageName, i];
            stageRaw[sk] = slice;
        }
        if (isPrimary) {
            if (known) [known addObject:bid];
            if (raw.length && scan) {
                NSData *slice = raw.length <= SCAN_BUFFER_MAX ? raw :
                                [raw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)];
                [scan addObject:@[@"buffer", @(i), slice, @0, stageName]];
            }
        } else {
            // Non-primary stage buffers are not in top-level d["buffers"]; register in d["resources"]
            // from offset 0 (matching compute's binding_dict(r, -1, 0, ...) convention) if not already
            // known, and ONLY push a resource scan entry when bid was actually added to resDicts/extraRes.
            if (known && ![known containsObject:bid]) {
                [known addObject:bid];
                if (extraRes) [extraRes addObject:b];
                NSData *rraw = nil;
                NSMutableDictionary *rbd = nil;
                if (offs[i] == 0) {
                    rbd = [bd mutableCopy];
                    rbd[@"index"] = @(-1);
                    rraw = raw;
                } else {
                    rbd = binding_dict(b, -1, 0, &rraw, cb, seq);
                }
                rbd[@"resident"] = @"bound";
                if (resDicts) resDicts[bid] = rbd;
                if (rraw.length && scan) {
                    NSData *rslice = rraw.length <= SCAN_BUFFER_MAX ? rraw :
                                     [rraw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)];
                    [scan addObject:@[@"resource", bid, rslice, @0, stageName]];
                }
            }
        }
    }
}

static NSString *render_residency(NSArray *usedArr, NSArray *usedHeapsArr, RecCB *cb, id<MTLBuffer> r) {
    if ([usedArr indexOfObjectIdenticalTo:r] != NSNotFound) return @"use";
    id h = nil;
    @try { h = r.heap; } @catch (NSException *ex) {}
    if (h && [usedHeapsArr indexOfObjectIdenticalTo:h] != NSNotFound) return @"heap";
    BOOL inSet = NO;
    LOCK;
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
            inSet = YES;
            break;
        }
    }
    UNLOCK;
    return inSet ? @"set" : @"none";
}

static void render_collect_resources_and_fixups(id pso, NSString *primaryStage, RecCB *cb, long seq,
                                                NSArray *usedArr, NSArray *usedHeapsArr,
                                                NSArray *stageBounds, NSDictionary *stageRaw,
                                                NSMutableSet *known, NSMutableArray *scan,
                                                NSMutableArray *extra, NSMutableDictionary *resDicts,
                                                NSMutableArray *touched, NSMutableDictionary *d) {
    static const int MAX_PTR_DEPTH = 3;
    static const NSUInteger MAX_PTR_EXTRA = 256;
    NSMutableArray *res = [NSMutableArray array];
    NSMutableArray *fix = [NSMutableArray array];
    NSMutableDictionary *resRaw = [NSMutableDictionary dictionary];
    NSMutableArray *queue = [NSMutableArray arrayWithArray:scan];
    NSUInteger ptrExtra = 0;
    for (NSArray *sc in scan) {
        if ([sc[0] isEqualToString:@"resource"] && [sc[1] isKindOfClass:[NSString class]] && !resRaw[sc[1]]) {
            resRaw[sc[1]] = sc[2];
        }
    }

    // Only MTLBuffers from useResource: go into `resources` (Zero-FP ZFP-5: never dump textures into read_tex_ranges).
    for (id r in usedArr) {
        if (![r conformsToProtocol:@protocol(MTLBuffer)]) continue;
        NSString *rid = buf_id(r);
        if ([known containsObject:rid]) continue;
        [known addObject:rid];
        [extra addObject:r];
        NSData *rraw = nil;
        NSMutableDictionary *bd = binding_dict((id<MTLBuffer>)r, -1, 0, &rraw, cb, seq);
        resDicts[rid] = bd;
        if (rraw.length) {
            NSData *slice = rraw.length <= SCAN_BUFFER_MAX ? rraw :
                            [rraw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)];
            resRaw[rid] = slice;
            [queue addObject:@[@"resource", rid, slice, @1, [NSNull null]]];
        }
    }

    for (NSUInteger qi = 0; qi < queue.count; qi++) {
        NSArray *sc = queue[qi];
        NSString *skind = sc[0];
        id holder = sc[1];
        NSData *raw = sc[2];
        int depth = [sc[3] intValue];
        id stageObj = sc[4];
        const uint8_t *p = raw.bytes;
        for (NSUInteger off = 0; off + 8 <= raw.length; off += 8) {
            uint64_t v = 0;
            memcpy(&v, p + off, 8);
            NSMutableArray *matches = [NSMutableArray arrayWithCapacity:4];
            uint64_t bases[16];
            long uids[16];
            size_t nm = lookup_gpu_addresses(v, matches, bases, uids, 16);
            if (!nm) continue;
            size_t best = 0;
            if (nm > 1) {
                int bestScore = -1;
                long bestUid = -1;
                for (size_t mi = 0; mi < nm; mi++) {
                    id<MTLBuffer> mb = matches[mi];
                    BOOL isRes = ![render_residency(usedArr, usedHeapsArr, cb, mb) isEqualToString:@"none"];
                    BOOL aliasable = NO;
                    @try { aliasable = mb.isAliasable; } @catch (NSException *ex) {}
                    int score = (isRes ? 4 : 0) + (aliasable ? 0 : 2);
                    if (score > bestScore || (score == bestScore && uids[mi] > bestUid)) {
                        best = mi; bestScore = score; bestUid = uids[mi];
                    }
                }
            }
            id<MTLBuffer> t = matches[best];
            uint64_t base = bases[best];
            NSString *tid = buf_id(t);
            if (![known containsObject:tid] && ptrExtra < MAX_PTR_EXTRA) {
                [known addObject:tid];
                [extra addObject:t];
                ptrExtra++;
                if (depth + 1 < MAX_PTR_DEPTH) {
                    NSData *traw = nil;
                    NSMutableDictionary *bd = binding_dict(t, -1, 0, &traw, cb, seq);
                    resDicts[tid] = bd;
                    if (traw.length) {
                        NSData *slice = traw.length <= SCAN_BUFFER_MAX ? traw :
                                        [traw subdataWithRange:NSMakeRange(0, SCAN_BUFFER_MAX)];
                        resRaw[tid] = slice;
                        [queue addObject:@[@"resource", tid, slice, @(depth + 1), [NSNull null]]];
                    }
                }
            }
            if (![known containsObject:tid]) continue;
            if ([skind isEqualToString:@"aux_bytes"]) continue;
            NSMutableDictionary *fx;
            if ([skind isEqualToString:@"resource"]) {
                fx = [@{@"in": @"resource", @"buffer": holder, @"offset": @(off),
                        @"target": tid, @"target_offset": @(v - base)} mutableCopy];
                if ([stageObj isKindOfClass:[NSString class]]) fx[@"stage"] = stageObj;
            } else {
                fx = [@{@"in": skind, @"index": holder, @"offset": @(off),
                        @"target": tid, @"target_offset": @(v - base)} mutableCopy];
                if ([stageObj isKindOfClass:[NSString class]]) fx[@"stage"] = stageObj;
            }
            [fix addObject:fx];
        }
    }

    for (id<MTLBuffer> r in extra) {
        NSString *rid = buf_id(r);
        NSMutableDictionary *bd = resDicts[rid] ?: binding_dict(r, -1, 0, NULL, cb, seq);
        if (!bd[@"resident"]) bd[@"resident"] = render_residency(usedArr, usedHeapsArr, cb, r);
        [res addObject:bd];
        [touched addObject:r];
    }

    d[@"resources"] = res;
    d[@"pointer_fixups"] = fix;
    collect_render_bindless_fixups(pso, primaryStage, stageBounds, stageRaw, resRaw, extra, d);
}

static uint8_t prov_color_write_mask(NSDictionary *prov) {
    if (!prov) return 0;
    NSNumber *m = prov[@"color_write_mask"];
    if ([m isKindOfClass:[NSNumber class]]) {
        return (uint8_t)(m.unsignedIntegerValue & 0xFFu);
    }
    return 0;
}

static NSUInteger render_collect_read_texs_locked(RecRenderEnc *e,
                                                  uint32_t activeStages,
                                                  uint64_t outUids[5 * MAXT],
                                                  NSUInteger *outUidCount,
                                                  RecTexSubres outRanges[5 * MAXT]) {
    if (outUidCount) *outUidCount = 0;
    if (!e || !e->hasTextures) return 0;
    NSUInteger uidCnt = 0;
    NSUInteger rngCnt = 0;
    for (int st = 0; st < 5; st++) {
        if (!(activeStages & (1u << st))) continue;
        for (int i = 0; i < MAXT; i++) {
            if (!e->rtexFresh[st][i]) continue;
            RecTexSubres sr = e->rtexSubres[st][i];
            if (!sr.uid) continue;
            BOOL uidDup = NO;
            for (NSUInteger k = 0; k < uidCnt; k++) {
                if (outUids[k] == sr.uid) { uidDup = YES; break; }
            }
            if (!uidDup) outUids[uidCnt++] = sr.uid;
            BOOL rngDup = NO;
            for (NSUInteger k = 0; k < rngCnt; k++) {
                if (outRanges[k].uid == sr.uid &&
                    outRanges[k].levelLo == sr.levelLo &&
                    outRanges[k].levelHi == sr.levelHi &&
                    outRanges[k].sliceLo == sr.sliceLo &&
                    outRanges[k].sliceHi == sr.sliceHi) {
                    rngDup = YES;
                    break;
                }
            }
            if (!rngDup) outRanges[rngCnt++] = sr;
        }
    }
    if (outUidCount) *outUidCount = uidCnt;
    return rngCnt;
}

static void render_collect_accels_locked(RecRenderEnc *e,
                                         uint32_t activeStages,
                                         uint64_t outUids[5 * MAXB], NSUInteger *outUidCount,
                                         uint64_t outUntracked[5 * MAXB], NSUInteger *outUntrackedCount) {
    NSUInteger uCnt = 0, unCnt = 0;
    if (e) {
        for (int st = 0; st < 5; st++) {
            if (!(activeStages & (1u << st))) continue;
            for (int i = 0; i < MAXB; i++) {
                uint64_t u = e->accelUids[st][i];
                if (!u) continue;
                BOOL dup = NO;
                for (NSUInteger k = 0; k < uCnt; k++) if (outUids[k] == u) { dup = YES; break; }
                if (!dup) outUids[uCnt++] = u;
                if (e->accelUntracked[st][i]) {
                    BOOL udup = NO;
                    for (NSUInteger k = 0; k < unCnt; k++) if (outUntracked[k] == u) { udup = YES; break; }
                    if (!udup) outUntracked[unCnt++] = u;
                }
            }
        }
    }
    if (outUidCount) *outUidCount = uCnt;
    if (outUntrackedCount) *outUntrackedCount = unCnt;
}

static void render_collect_buf_uids_locked(RecRenderEnc *e, uint32_t activeStages,
                                           uint64_t *outUids, NSUInteger *outCount, NSUInteger maxUids) {
    NSUInteger cnt = outCount ? *outCount : 0;
    if (!e || !outUids || !outCount) return;
    for (int st = 0; st < 5; st++) {
        if (!(activeStages & (1u << st))) continue;
        const uint64_t *uids = (st == 0) ? e->vbuf_uids : (st == 1) ? e->fbuf_uids :
                               (st == 2) ? e->obuf_uids : (st == 3) ? e->mbuf_uids : e->tbuf_uids;
        const BOOL *nils = (st == 0) ? e->vnil : (st == 1) ? e->fnil :
                           (st == 2) ? e->onil : (st == 3) ? e->mnil : e->tnil;
        for (int i = 0; i < MAXB; i++) {
            if (nils[i]) continue;
            uint64_t u = uids[i];
            if (!u) continue;
            BOOL dup = NO;
            for (NSUInteger k = 0; k < cnt; k++) if (outUids[k] == u) { dup = YES; break; }
            if (!dup && cnt < maxUids) outUids[cnt++] = u;
        }
    }
    *outCount = cnt;
}

static void render_append_buf_uid(uint64_t u, uint64_t *outUids, NSUInteger *outCount, NSUInteger maxUids) {
    if (!u || !outUids || !outCount) return;
    for (NSUInteger k = 0; k < *outCount; k++) if (outUids[k] == u) return;
    if (*outCount < maxUids) outUids[(*outCount)++] = u;
}

static void emit_render_draw_event(long cbid, long eid, BOOL hasSeq, long seq,
                                   NSString *kname,
                                   const uint64_t *readTexBuf, NSUInteger readTexCount,
                                   const RecTexSubres *readTexRanges, NSUInteger readTexRangeCount,
                                   uint8_t colorWriteMask,
                                   const uint64_t *bufUids, NSUInteger bufUidCount,
                                   const uint64_t *accelUids, NSUInteger accelUidCount,
                                   const uint64_t *untrackedAccelUids, NSUInteger untrackedAccelCount) {
    if (!g_events_on) return;
    NSMutableArray *readTexUidArray = [NSMutableArray arrayWithCapacity:readTexCount];
    for (NSUInteger k = 0; k < readTexCount; k++) [readTexUidArray addObject:@(readTexBuf[k])];
    NSMutableArray *readTexRangeArray = [NSMutableArray arrayWithCapacity:readTexRangeCount];
    for (NSUInteger k = 0; k < readTexRangeCount; k++) {
        RecTexSubres sr = readTexRanges[k];
        [readTexRangeArray addObject:@{
            @"uid": @(sr.uid),
            @"level_lo": @(sr.levelLo),
            @"level_hi": @(sr.levelHi),
            @"slice_lo": @(sr.sliceLo),
            @"slice_hi": @(sr.sliceHi),
        }];
    }
    NSMutableDictionary *ev = [@{
        @"ev": @"render_draw",
        @"cb": @(cbid),
        @"enc": @(eid),
        @"kernel": kname ?: @"",
        @"read_texs": readTexUidArray,
        @"read_tex_ranges": readTexRangeArray,
        @"color_write_mask": @(colorWriteMask),
    } mutableCopy];
    if (hasSeq) ev[@"seq"] = @(seq);
    if (bufUids && bufUidCount > 0) {
        NSMutableArray *bu = [NSMutableArray arrayWithCapacity:bufUidCount];
        for (NSUInteger k = 0; k < bufUidCount; k++) [bu addObject:@(bufUids[k])];
        ev[@"bufs"] = bu;
    }
    if (accelUidCount > 0) {
        NSMutableArray *au = [NSMutableArray arrayWithCapacity:accelUidCount];
        for (NSUInteger k = 0; k < accelUidCount; k++) [au addObject:@(accelUids[k])];
        NSMutableArray *uu = [NSMutableArray arrayWithCapacity:untrackedAccelCount];
        for (NSUInteger k = 0; k < untrackedAccelCount; k++) [uu addObject:@(untrackedAccelUids[k])];
        ev[@"accel_uids"] = au;
        ev[@"untracked_accel_uids"] = uu;
    }
    emit(ev);
}

enum { kMaxRenderReadTexs = 5 * MAXT + 128 };
enum { kMaxRenderBufUids = 5 * MAXB + 256 };

static long record_render_draw_state(RecRenderEnc *e, NSString *drawKind, NSUInteger primType,
                                     NSUInteger vStart, NSUInteger vCount, NSUInteger instCount,
                                     NSInteger baseVertex, NSUInteger baseInstance,
                                     NSUInteger indexCount, NSUInteger indexType,
                                     id<MTLBuffer> indexBuffer, uint64_t indexBufferUid,
                                     NSUInteger indexOffset, NSUInteger indexLength,
                                     MTLSize meshGrid, MTLSize objectTpt, MTLSize meshTpt,
                                     NSString *originNote) {
    if (!e) return -1;
    __block long outSeq = -1;
    @autoreleasepool {
        BOOL isMesh = [drawKind isEqualToString:@"mesh_threadgroups"] || [drawKind isEqualToString:@"mesh_threads"];
        uint32_t activeStages = isMesh ? REC_STAGES_MESH : REC_STAGES_REGULAR;
        BOOL isZeroDraw = ([drawKind isEqualToString:@"indexed"] && indexCount == 0)
            || (![drawKind isEqualToString:@"indexed"] && !isMesh && vCount == 0)
            || (!isMesh && instCount == 0)
            || (isMesh && (meshGrid.width == 0 || meshGrid.height == 0 || meshGrid.depth == 0 ||
                           meshTpt.width == 0 || meshTpt.height == 0 || meshTpt.depth == 0));
        id pso = nil;
        RecCB *cb = nil;
        NSDictionary *passInfo = nil;
        NSDictionary *rtAccelsSnap = nil;
        NSArray *usedArr = nil, *usedHeapsArr = nil;
        BOOL hasViewport = NO, hasCullMode = NO, hasWinding = NO, hasTextures = NO, firstDraw = NO, isMtl4 = NO;
        BOOL hasColorAttMap = NO;
        int8_t colorAttMap[8] = {-1, -1, -1, -1, -1, -1, -1, -1};
        MTLViewport viewport = {0};
        NSUInteger cullMode = 0, frontFacingWinding = 0;
        id vbufs[MAXB] = {0}, fbufs[MAXB] = {0}, obufs[MAXB] = {0}, mbufs[MAXB] = {0};
        uint64_t vbuf_uids[MAXB] = {0}, fbuf_uids[MAXB] = {0}, obuf_uids[MAXB] = {0}, mbuf_uids[MAXB] = {0};
        NSUInteger voffs[MAXB] = {0}, vstrides[MAXB], foffs[MAXB] = {0}, ooffs[MAXB] = {0}, moffs[MAXB] = {0};
        NSData *vbytes[MAXB] = {0}, *fbytes[MAXB] = {0}, *obytes[MAXB] = {0}, *mbytes[MAXB] = {0};
        BOOL vnil[MAXB] = {0}, fnil[MAXB] = {0}, onil[MAXB] = {0}, mnil[MAXB] = {0};
        long eid = 0;
        uint64_t readTexBuf[kMaxRenderReadTexs];
        RecTexSubres readTexRanges[kMaxRenderReadTexs];
        NSUInteger readTexCount = 0;
        NSUInteger readTexRangeCount = 0;
        uint64_t bufUids[kMaxRenderBufUids];
        NSUInteger bufUidCount = 0;
        uint64_t accelUidsBuf[5 * MAXB];
        uint64_t untrackedAccelBuf[5 * MAXB];
        NSUInteger accelUidCount = 0, untrackedAccelCount = 0;

        os_unfair_lock_lock(&e->lock);
        pso = e->pso;
        cb = e->cb;
        eid = e->eid;
        isMtl4 = e->mtl4;
        hasTextures = e->hasTextures;
        hasColorAttMap = e->hasColorAttMap;
        memcpy(colorAttMap, e->colorAttMap, sizeof(colorAttMap));
        readTexRangeCount = render_collect_read_texs_locked(e, activeStages, readTexBuf, &readTexCount, readTexRanges);
        render_collect_accels_locked(e, activeStages, accelUidsBuf, &accelUidCount, untrackedAccelBuf, &untrackedAccelCount);
        render_collect_buf_uids_locked(e, activeStages, bufUids, &bufUidCount, kMaxRenderBufUids);
        if ([drawKind isEqualToString:@"indexed"]) {
            uint64_t ibUid = indexBuffer ? buf_pend_key_existing(indexBuffer) : indexBufferUid;
            render_append_buf_uid(ibUid, bufUids, &bufUidCount, kMaxRenderBufUids);
        }
        NSDictionary *prov = get_prov(pso);
        if (!prov) {
            if (!isZeroDraw) e->drawCount++;
            os_unfair_lock_unlock(&e->lock);
            if (!isZeroDraw) {
                emit_render_draw_event(cb ? cb->cbid : 0, eid, NO, 0, @"",
                                       readTexBuf, readTexCount, readTexRanges, readTexRangeCount, 0,
                                       bufUids, bufUidCount,
                                       accelUidsBuf, accelUidCount, untrackedAccelBuf, untrackedAccelCount);
            }
            return -1;
        }
        firstDraw = (e->drawCount == 0 && e->firstDrawClean);
        if (!isZeroDraw) e->drawCount++;
        passInfo = e->passInfo;
        hasViewport = e->hasViewport;
        viewport = e->viewport;
        hasCullMode = e->hasCullMode;
        cullMode = e->cullMode;
        hasWinding = e->hasWinding;
        frontFacingWinding = e->frontFacingWinding;
        if (e->used.count) usedArr = [e->used.allObjects copy];
        if (e->usedHeaps.count) usedHeapsArr = [e->usedHeaps.allObjects copy];
        if (e->rtAccels.count) rtAccelsSnap = [e->rtAccels copy];
        for (int i = 0; i < MAXB; i++) {
            vbufs[i] = e->vbufs[i]; vbuf_uids[i] = e->vbuf_uids[i]; voffs[i] = e->voffs[i]; vstrides[i] = e->vstrides[i];
            vbytes[i] = e->vbytes[i]; vnil[i] = e->vnil[i];
            fbufs[i] = e->fbufs[i]; fbuf_uids[i] = e->fbuf_uids[i]; foffs[i] = e->foffs[i]; fbytes[i] = e->fbytes[i]; fnil[i] = e->fnil[i];
            obufs[i] = e->obufs[i]; obuf_uids[i] = e->obuf_uids[i]; ooffs[i] = e->ooffs[i]; obytes[i] = e->obytes[i]; onil[i] = e->onil[i];
            mbufs[i] = e->mbufs[i]; mbuf_uids[i] = e->mbuf_uids[i]; moffs[i] = e->moffs[i]; mbytes[i] = e->mbytes[i]; mnil[i] = e->mnil[i];
        }
        os_unfair_lock_unlock(&e->lock);

        cb_active(cb);
        long seq = atomic_fetch_add_explicit(&g_seq, 1, memory_order_acq_rel);
        outSeq = seq;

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
        NSMutableArray *freedUids = [NSMutableArray array];
        NSMutableArray *stageBounds = [NSMutableArray array];
        NSMutableDictionary *stageRaw = [NSMutableDictionary dictionary];
        NSMutableSet *known = [NSMutableSet set];
        NSMutableArray *scan = [NSMutableArray array];
        NSMutableArray *extraRes = [NSMutableArray array];
        NSMutableDictionary *resDicts = [NSMutableDictionary dictionary];

        if (isMesh) {
            render_snapshot_stage(@"mesh", YES, mbufs, mbuf_uids, moffs, NULL, mbytes, mnil, cb, seq,
                                  mBufs, mByts, mNils, touched, freedUids, stageBounds, stageRaw, known, scan, extraRes, resDicts);
            render_snapshot_stage(@"object", NO, obufs, obuf_uids, ooffs, NULL, obytes, onil, cb, seq,
                                  oBufs, oByts, nil, touched, freedUids, stageBounds, stageRaw, known, scan, extraRes, resDicts);
            render_snapshot_stage(@"fragment", NO, fbufs, fbuf_uids, foffs, NULL, fbytes, fnil, cb, seq,
                                  fBufs, fByts, nil, touched, freedUids, stageBounds, stageRaw, known, scan, extraRes, resDicts);
            render_snapshot_stage(@"vertex", NO, vbufs, vbuf_uids, voffs, vstrides, vbytes, vnil, cb, seq,
                                  vBufs, vByts, vNils, touched, freedUids, stageBounds, stageRaw, known, scan, extraRes, resDicts);
        } else {
            render_snapshot_stage(@"vertex", YES, vbufs, vbuf_uids, voffs, vstrides, vbytes, vnil, cb, seq,
                                  vBufs, vByts, vNils, touched, freedUids, stageBounds, stageRaw, known, scan, extraRes, resDicts);
            render_snapshot_stage(@"fragment", NO, fbufs, fbuf_uids, foffs, NULL, fbytes, fnil, cb, seq,
                                  fBufs, fByts, nil, touched, freedUids, stageBounds, stageRaw, known, scan, extraRes, resDicts);
            render_snapshot_stage(@"object", NO, obufs, obuf_uids, ooffs, NULL, obytes, onil, cb, seq,
                                  oBufs, oByts, nil, touched, freedUids, stageBounds, stageRaw, known, scan, extraRes, resDicts);
            render_snapshot_stage(@"mesh", NO, mbufs, mbuf_uids, moffs, NULL, mbytes, mnil, cb, seq,
                                  mBufs, mByts, mNils, touched, freedUids, stageBounds, stageRaw, known, scan, extraRes, resDicts);
        }

        NSMutableDictionary *idxBufDict = nil;
        if (indexBuffer) {
            idxBufDict = binding_dict(indexBuffer, -1, indexOffset, NULL, cb, seq);
            if (indexLength != NSUIntegerMax) {
                NSUInteger alloc = indexBuffer.length;
                NSUInteger avail = alloc > indexOffset ? alloc - indexOffset : 0;
                NSUInteger clamped = MIN(indexLength, avail);
                idxBufDict[@"length"] = @(clamped);
                idxBufDict[@"logical_length"] = @(clamped);
                if (clamped == 0) {
                    [idxBufDict removeObjectForKey:@"data"];
                    [idxBufDict removeObjectForKey:@"blob"];
                    idxBufDict[@"data_valid"] = @NO;
                } else if (clamped < avail && [idxBufDict[@"data"] isKindOfClass:[NSString class]]) {
                    NSData *decoded = [[NSData alloc] initWithBase64EncodedString:(NSString *)idxBufDict[@"data"] options:0];
                    if (decoded && decoded.length > clamped) {
                        idxBufDict[@"data"] = [[decoded subdataWithRange:NSMakeRange(0, clamped)] base64EncodedStringWithOptions:0];
                    }
                }
            }
            [touched addObject:indexBuffer];
            [known addObject:buf_id(indexBuffer)];
        } else if ([drawKind isEqualToString:@"indexed"] && indexBufferUid != 0) {
            [freedUids addObject:@[@"index", @(-1), @(indexBufferUid)]];
        }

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

        render_collect_resources_and_fixups(pso, isMesh ? @"mesh" : @"vertex", cb, seq, usedArr, usedHeapsArr,
                                            stageBounds, stageRaw, known, scan, extraRes, resDicts, touched, d);
        t_ignore_self_opaque = prev_ignore_opaque;

        for (id<MTLBuffer> tb in touched) {
            render_append_buf_uid(buf_pend_key_existing(tb), bufUids, &bufUidCount, kMaxRenderBufUids);
        }
        if (freedUids.count) {
            d[@"freed_buffers"] = freedUids;
            for (NSArray *fu in freedUids) {
                render_append_buf_uid([fu[2] unsignedLongLongValue], bufUids, &bufUidCount, kMaxRenderBufUids);
            }
        }
        if (rtAccelsSnap.count) {
            NSMutableArray *accelsOut = [NSMutableArray array];
            for (NSString *k in [rtAccelsSnap.allKeys sortedArrayUsingSelector:@selector(compare:)]) {
                [accelsOut addObject:@{@"slot": k, @"descriptor": rtAccelsSnap[k]}];
            }
            d[@"acceleration_structures"] = accelsOut;
        }
        NSMutableString *origin = [NSMutableString stringWithFormat:@"rec:pid=%d render",
                                   atomic_load_explicit(&g_pid, memory_order_relaxed)];
        if (isMtl4) [origin appendString:@" mtl4"];
        if (originNote.length) [origin appendFormat:@" %@", originNote];
        d[@"origin"] = origin;
        d[@"render"] = render;
        d[@"seq"] = @(seq);
        d[@"command_buffer"] = @(cb ? cb->cbid : 0);
        d[@"fmt"] = @(atoi(MTLREC_FORMAT_VERSION));

        write_line(&g_out, d);
        if (!isZeroDraw) {
            NSString *kname = [prov[@"kernel"] isKindOfClass:[NSString class]] ? prov[@"kernel"] : @"";
            uint8_t cwm = render_remap_color_write_mask(
                hasColorAttMap && ![prov[@"color_attachment_mapping_identity"] boolValue],
                colorAttMap, prov_color_write_mask(prov));
            emit_render_draw_event(cb ? cb->cbid : 0, eid, YES, seq, kname,
                                   readTexBuf, readTexCount, readTexRanges, readTexRangeCount,
                                   cwm, bufUids, bufUidCount,
                                   accelUidsBuf, accelUidCount, untrackedAccelBuf, untrackedAccelCount);
        }
        if (cb) {
            for (id<MTLBuffer> b in touched) touch(cb, b);
        }
    }
    return outSeq;
}

MTLREC_INTERNAL void record_render_draw_ex(id enc, NSString *drawKind, NSUInteger primType,
                                           NSUInteger vStart, NSUInteger vCount, NSUInteger instCount,
                                           NSInteger baseVertex, NSUInteger baseInstance,
                                           NSUInteger indexCount, NSUInteger indexType,
                                           id<MTLBuffer> indexBuffer, NSUInteger indexOffset,
                                           NSUInteger indexLength,
                                           MTLSize meshGrid, MTLSize objectTpt, MTLSize meshTpt,
                                           NSString *originNote) {
    RecRenderEnc *e = render_enc_state(enc);
    if (!e) return;
    uint64_t ibUid = indexBuffer ? buf_pend_key_existing(indexBuffer) : 0;
    (void)record_render_draw_state(e, drawKind, primType, vStart, vCount, instCount,
                                   baseVertex, baseInstance, indexCount, indexType,
                                   indexBuffer, ibUid, indexOffset, indexLength,
                                   meshGrid, objectTpt, meshTpt, originNote);
}

MTLREC_INTERNAL void record_render_draw(id enc, NSString *drawKind, NSUInteger primType,
                                        NSUInteger vStart, NSUInteger vCount, NSUInteger instCount,
                                        NSInteger baseVertex, NSUInteger baseInstance,
                                        NSUInteger indexCount, NSUInteger indexType,
                                        id<MTLBuffer> indexBuffer, NSUInteger indexOffset,
                                        MTLSize meshGrid, MTLSize objectTpt, MTLSize meshTpt) {
    record_render_draw_ex(enc, drawKind, primType, vStart, vCount, instCount,
                          baseVertex, baseInstance, indexCount, indexType,
                          indexBuffer, indexOffset, NSUIntegerMax,
                          meshGrid, objectTpt, meshTpt, nil);
}

MTLREC_INTERNAL void record_tile_dispatch_ex(id enc, MTLSize sz, NSString *originNote) {
    RecRenderEnc *e = render_enc_state(enc);
    if (!e) return;
    BOOL isZero = (sz.width == 0 || sz.height == 0 || sz.depth == 0);
    if (isZero) return;
    @autoreleasepool {
        id pso = nil;
        RecCB *cb = nil;
        NSDictionary *passInfo = nil;
        NSDictionary *rtAccelsSnap = nil;
        NSArray *usedArr = nil, *usedHeapsArr = nil;
        BOOL hasTextures = NO, firstDraw = NO, isMtl4 = NO, hasColorAttMap = NO;
        int8_t colorAttMap[8] = {-1, -1, -1, -1, -1, -1, -1, -1};
        NSUInteger ibW = 0, ibH = 0, ibSampleLen = 0, passTileW = 0, passTileH = 0;
        id tbufs[MAXB] = {0};
        uint64_t tbuf_uids[MAXB] = {0};
        NSUInteger toffs[MAXB] = {0}, tgmem[MAXB] = {0}, tgoff[MAXB] = {0};
        NSData *tbytes[MAXB] = {0};
        BOOL tnil[MAXB] = {0}, tgset[MAXB] = {0};
        long eid = 0;
        uint64_t readTexBuf[kMaxRenderReadTexs];
        RecTexSubres readTexRanges[kMaxRenderReadTexs];
        NSUInteger readTexCount = 0, readTexRangeCount = 0;
        uint64_t bufUids[kMaxRenderBufUids];
        NSUInteger bufUidCount = 0;
        uint64_t accelUidsBuf[5 * MAXB], untrackedAccelBuf[5 * MAXB];
        NSUInteger accelUidCount = 0, untrackedAccelCount = 0;

        os_unfair_lock_lock(&e->lock);
        pso = e->pso;
        cb = e->cb;
        eid = e->eid;
        isMtl4 = e->mtl4;
        hasTextures = e->hasTextures;
        hasColorAttMap = e->hasColorAttMap;
        memcpy(colorAttMap, e->colorAttMap, sizeof(colorAttMap));
        ibW = e->hasImageblockSize ? e->imageblockWidth : 0;
        ibH = e->hasImageblockSize ? e->imageblockHeight : 0;
        ibSampleLen = e->imageblockSampleLength;
        passTileW = e->passTileWidth;
        passTileH = e->passTileHeight;
        readTexRangeCount = render_collect_read_texs_locked(e, REC_STAGES_TILE, readTexBuf, &readTexCount, readTexRanges);
        render_collect_accels_locked(e, REC_STAGES_TILE, accelUidsBuf, &accelUidCount, untrackedAccelBuf, &untrackedAccelCount);
        render_collect_buf_uids_locked(e, REC_STAGES_TILE, bufUids, &bufUidCount, kMaxRenderBufUids);
        NSDictionary *prov = get_prov(pso);
        firstDraw = (e->drawCount == 0 && e->firstDrawClean);
        e->drawCount++;
        if (!prov) {
            os_unfair_lock_unlock(&e->lock);
            emit_render_draw_event(cb ? cb->cbid : 0, eid, NO, 0, @"",
                                   readTexBuf, readTexCount, readTexRanges, readTexRangeCount, 0,
                                   bufUids, bufUidCount,
                                   accelUidsBuf, accelUidCount, untrackedAccelBuf, untrackedAccelCount);
            return;
        }
        passInfo = e->passInfo;
        if (e->used.count) usedArr = [e->used.allObjects copy];
        if (e->usedHeaps.count) usedHeapsArr = [e->usedHeaps.allObjects copy];
        if (e->rtAccels.count) rtAccelsSnap = [e->rtAccels copy];
        for (int i = 0; i < MAXB; i++) {
            tbufs[i] = e->tbufs[i]; tbuf_uids[i] = e->tbuf_uids[i]; toffs[i] = e->toffs[i]; tbytes[i] = e->tbytes[i]; tnil[i] = e->tnil[i];
            tgmem[i] = e->tgmem[i]; tgoff[i] = e->tgoff[i]; tgset[i] = e->tgset[i];
        }
        os_unfair_lock_unlock(&e->lock);

        NSUInteger encTileW = 0, encTileH = 0;
        @try {
            if ([enc respondsToSelector:@selector(tileWidth)]) encTileW = [(id<MTLRenderCommandEncoder>)enc tileWidth];
            if ([enc respondsToSelector:@selector(tileHeight)]) encTileH = [(id<MTLRenderCommandEncoder>)enc tileHeight];
        } @catch (NSException *ex) {}

        cb_active(cb);
        long seq = atomic_fetch_add_explicit(&g_seq, 1, memory_order_acq_rel);

        t_nosnap = NO;
        t_waitpend = g_snapshot && (waits_pending() || enqueued_ahead(cb));
        t_enc = nil;
        t_copies = nil;
        BOOL prev_ignore_opaque = t_ignore_self_opaque;
        if (firstDraw && cb && cb->opaque) t_ignore_self_opaque = YES;

        NSMutableArray *tBufs = [NSMutableArray array], *tByts = [NSMutableArray array], *tNils = [NSMutableArray array];
        NSMutableArray *touched = [NSMutableArray array];
        NSMutableArray *freedUids = [NSMutableArray array];
        NSMutableArray *stageBounds = [NSMutableArray array];
        NSMutableDictionary *stageRaw = [NSMutableDictionary dictionary];
        NSMutableSet *known = [NSMutableSet set];
        NSMutableArray *scan = [NSMutableArray array];
        NSMutableArray *extraRes = [NSMutableArray array];
        NSMutableDictionary *resDicts = [NSMutableDictionary dictionary];

        render_snapshot_stage(@"tile", YES, tbufs, tbuf_uids, toffs, NULL, tbytes, tnil, cb, seq,
                              tBufs, tByts, tNils, touched, freedUids, stageBounds, stageRaw, known, scan, extraRes, resDicts);

        NSMutableDictionary *tg = [NSMutableDictionary dictionary];
        NSMutableDictionary *tgOffs = [NSMutableDictionary dictionary];
        for (int i = 0; i < MAXB; i++) {
            if (!tgset[i]) continue;
            NSString *ik = [NSString stringWithFormat:@"%d", i];
            tg[ik] = @(tgmem[i]);
            if (tgoff[i]) tgOffs[ik] = @(tgoff[i]);
        }

        NSUInteger passW = [passInfo[@"width"] unsignedIntegerValue];
        NSUInteger passH = [passInfo[@"height"] unsignedIntegerValue];
        NSUInteger tw = encTileW ?: (passTileW ?: sz.width);
        NSUInteger th = encTileH ?: (passTileH ?: sz.height);
        NSUInteger gx = (passW > 0 && tw > 0) ? ((passW - 1) / tw + 1) : 1;
        NSUInteger gy = (passH > 0 && th > 0) ? ((passH - 1) / th + 1) : 1;

        NSMutableDictionary *d = [NSMutableDictionary dictionary];
        d[@"stage"] = @"tile";
        d[@"dispatch_kind"] = @"tile";
        d[@"kernel"] = prov[@"kernel"] ?: @"<unknown>";
        d[@"library_kind"] = prov[@"library_kind"] ?: @"unknown";
        d[@"library_path"] = prov[@"library_path"] ?: [NSNull null];
        put_source(d, prov[@"source"]);
        d[@"compile_options"] = prov[@"compile_options"] ?: @{};
        d[@"function_constants"] = prov[@"function_constants"] ?: @{};
        if (prov[@"caller_image"]) d[@"caller_image"] = prov[@"caller_image"];
        if (prov[@"loader_image"]) d[@"loader_image"] = prov[@"loader_image"];
        d[@"grid"] = @[@(gx), @(gy), @1];
        d[@"threads_per_threadgroup"] = size3(sz);
        d[@"threadgroup_memory"] = tg;
        if (tgOffs.count) d[@"threadgroup_memory_offsets"] = tgOffs;
        d[@"buffers"] = tBufs;
        d[@"bytes_args"] = tByts;
        if (tNils.count) d[@"nil_buffers"] = tNils;
        d[@"imageblock_width"] = @(ibW);
        d[@"imageblock_height"] = @(ibH);
        if (ibSampleLen > 0) d[@"imageblock_sample_length"] = @(ibSampleLen);
        if (passInfo) d[@"pass"] = passInfo;

        render_collect_resources_and_fixups(pso, @"tile", cb, seq, usedArr, usedHeapsArr,
                                            stageBounds, stageRaw, known, scan, extraRes, resDicts, touched, d);
        t_ignore_self_opaque = prev_ignore_opaque;

        for (id<MTLBuffer> tb in touched) {
            render_append_buf_uid(buf_pend_key_existing(tb), bufUids, &bufUidCount, kMaxRenderBufUids);
        }
        if (freedUids.count) {
            d[@"freed_buffers"] = freedUids;
            for (NSArray *fu in freedUids) {
                render_append_buf_uid([fu[2] unsignedLongLongValue], bufUids, &bufUidCount, kMaxRenderBufUids);
            }
        }

        NSMutableDictionary *tileInfo = [NSMutableDictionary dictionary];
        NSDictionary *tf = render_fn_for_json(prov[@"tile_function"]);
        if (tf) tileInfo[@"tile_function"] = tf;
        if (prov[@"pipeline"]) tileInfo[@"pipeline"] = prov[@"pipeline"];
        if (passInfo) tileInfo[@"pass"] = passInfo;
        tileInfo[@"threads_per_tile"] = size3(sz);
        tileInfo[@"imageblock_width"] = @(ibW);
        tileInfo[@"imageblock_height"] = @(ibH);
        if (ibSampleLen > 0) tileInfo[@"imageblock_sample_length"] = @(ibSampleLen);
        if (hasTextures) tileInfo[@"has_textures"] = @YES;
        d[@"tile"] = tileInfo;

        if (rtAccelsSnap.count) {
            NSMutableArray *accelsOut = [NSMutableArray array];
            for (NSString *k in [rtAccelsSnap.allKeys sortedArrayUsingSelector:@selector(compare:)]) {
                [accelsOut addObject:@{@"slot": k, @"descriptor": rtAccelsSnap[k]}];
            }
            d[@"acceleration_structures"] = accelsOut;
        }
        NSMutableString *origin = [NSMutableString stringWithFormat:@"rec:pid=%d tile",
                                   atomic_load_explicit(&g_pid, memory_order_relaxed)];
        if (isMtl4) [origin appendString:@" mtl4"];
        if (originNote.length) [origin appendFormat:@" %@", originNote];
        d[@"origin"] = origin;
        d[@"seq"] = @(seq);
        d[@"command_buffer"] = @(cb ? cb->cbid : 0);
        d[@"fmt"] = @(atoi(MTLREC_FORMAT_VERSION));

        write_line(&g_out, d);
        NSString *kname = [prov[@"kernel"] isKindOfClass:[NSString class]] ? prov[@"kernel"] : @"";
        uint8_t cwm = render_remap_color_write_mask(
            hasColorAttMap && ![prov[@"color_attachment_mapping_identity"] boolValue],
            colorAttMap, prov_color_write_mask(prov));
        emit_render_draw_event(cb ? cb->cbid : 0, eid, YES, seq, kname,
                               readTexBuf, readTexCount, readTexRanges, readTexRangeCount,
                               cwm, bufUids, bufUidCount,
                               accelUidsBuf, accelUidCount, untrackedAccelBuf, untrackedAccelCount);
        if (cb) {
            for (id<MTLBuffer> b in touched) touch(cb, b);
        }
    }
}

MTLREC_INTERNAL void record_tile_dispatch(id enc, MTLSize sz) {
    record_tile_dispatch_ex(enc, sz, nil);
}

MTLREC_INTERNAL void render_bump_draw_stages(id self, uint32_t stageMask) {
    RecRenderEnc *e = render_enc_state(self);
    if (!e) return;
    id pso = nil;
    RecCB *cb = nil;
    long eid = 0;
    BOOL hasColorAttMap = NO;
    int8_t colorAttMap[8] = {-1, -1, -1, -1, -1, -1, -1, -1};
    uint64_t readTexBuf[5 * MAXT];
    RecTexSubres readTexRanges[5 * MAXT];
    NSUInteger readTexCount = 0;
    NSUInteger readTexRangeCount = 0;
    uint64_t bufUids[kMaxRenderBufUids];
    NSUInteger bufUidCount = 0;
    uint64_t accelUidsBuf[5 * MAXB], untrackedAccelBuf[5 * MAXB];
    NSUInteger accelUidCount = 0, untrackedAccelCount = 0;
    os_unfair_lock_lock(&e->lock);
    e->drawCount++;
    if (g_events_on) {
        pso = e->pso;
        cb = e->cb;
        eid = e->eid;
        hasColorAttMap = e->hasColorAttMap;
        memcpy(colorAttMap, e->colorAttMap, sizeof(colorAttMap));
        readTexRangeCount = render_collect_read_texs_locked(e, stageMask, readTexBuf, &readTexCount, readTexRanges);
        render_collect_accels_locked(e, stageMask, accelUidsBuf, &accelUidCount, untrackedAccelBuf, &untrackedAccelCount);
        render_collect_buf_uids_locked(e, stageMask, bufUids, &bufUidCount, kMaxRenderBufUids);
    }
    os_unfair_lock_unlock(&e->lock);
    if (g_events_on) {
        NSDictionary *prov = get_prov(pso);
        NSString *kname = [prov[@"kernel"] isKindOfClass:[NSString class]] ? prov[@"kernel"] : @"";
        uint8_t cwm = render_remap_color_write_mask(
            hasColorAttMap && ![prov[@"color_attachment_mapping_identity"] boolValue],
            colorAttMap, prov_color_write_mask(prov));
        emit_render_draw_event(cb ? cb->cbid : 0, eid, NO, 0, kname,
                               readTexBuf, readTexCount, readTexRanges, readTexRangeCount,
                               cwm, bufUids, bufUidCount,
                               accelUidsBuf, accelUidCount, untrackedAccelBuf, untrackedAccelCount);
    }
}

MTLREC_INTERNAL void render_bump_draw(id self) {
    render_bump_draw_stages(self, REC_STAGES_REGULAR);
}
MTLREC_INTERNAL void render_bump_opaque_draw(id self) {
    RecRenderEnc *e = render_enc_state(self);
    if (!e) return;
    os_unfair_lock_lock(&e->lock);
    e->drawCount++;
    os_unfair_lock_unlock(&e->lock);
}

static long record_render_icb_exec(RecRenderEnc *e, id icb, RecICB *s, NSRange rg,
                                   id<MTLBuffer> indBuf, NSUInteger indOff, NSString *how) {
    if (!e || !icb || !s) return -1;
    RecCB *cb = nil;
    id pso = nil;
    NSDictionary *passInfo = nil;
    NSArray *usedArr = nil;
    NSDictionary *usedUsageSnap = nil;
    BOOL heaps = NO, isMtl4 = NO;
    long eid = 0;
    os_unfair_lock_lock(&e->lock);
    cb = e->cb; pso = e->pso; passInfo = e->passInfo; eid = e->eid;
    heaps = e->heaps; isMtl4 = e->mtl4;
    if (e->used.count) usedArr = [e->used.allObjects copy];
    if (e->usedUsage.count) usedUsageSnap = [e->usedUsage copy];
    os_unfair_lock_unlock(&e->lock);

    cb_active(cb);
    long seq = atomic_fetch_add_explicit(&g_seq, 1, memory_order_acq_rel);
    LOCK;
    BOOL postBlit = s->postWriteBlit;
    BOOL hasCopy = s->hasIcbCopy;
    BOOL hasCpu = (s->renderCmds.count > 0 || s->cmds.count > 0);
    NSArray *prods = s->producerSeqs ? [s->producerSeqs copy] : @[];
    UNLOCK;

    NSDictionary *prov = (s->inheritPSO && pso) ? get_prov(pso) : nil;
    NSMutableDictionary *d = [NSMutableDictionary dictionary];
    d[@"stage"] = @"render";
    d[@"kernel"] = prov[@"kernel"] ?: @"<icb_exec>";
    d[@"library_kind"] = prov[@"library_kind"] ?: @"unknown";
    d[@"library_path"] = prov[@"library_path"] ?: [NSNull null];
    put_source(d, prov[@"source"]);
    d[@"compile_options"] = prov[@"compile_options"] ?: @{};
    d[@"function_constants"] = prov[@"function_constants"] ?: @{};
    d[@"dispatch_kind"] = @"icb_exec";
    d[@"grid"] = @[@(rg.length), @1, @1];
    d[@"threads_per_threadgroup"] = @[@1, @1, @1];
    d[@"threadgroup_memory"] = @{};
    d[@"buffers"] = @[];
    d[@"bytes_args"] = @[];
    d[@"resources"] = @[];
    d[@"pointer_fixups"] = @[];
    if (passInfo) d[@"pass"] = passInfo;

    NSMutableString *origin = [NSMutableString stringWithFormat:@"rec:pid=%d render icb_exec(%@) icb-exec(unsupported)",
                               atomic_load_explicit(&g_pid, memory_order_relaxed), how ?: @"range"];
    if (isMtl4) [origin appendString:@" mtl4"];
    d[@"origin"] = origin;
    d[@"seq"] = @(seq);
    d[@"command_buffer"] = @(cb ? cb->cbid : 0);
    d[@"fmt"] = @(atoi(MTLREC_FORMAT_VERSION));

    NSMutableDictionary *icbMeta = [@{
        @"icb": buf_id(icb),
        @"uid": @(obj_uid(icb)),
        @"descriptor": icb_desc_dict(s),
        @"how": how ?: @"range",
        @"resource_usages": usedUsageSnap ?: @{},
        @"heaps_used": @(heaps),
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
    write_line(&g_out, d);
    if (g_events_on) {
        NSMutableArray *refs = [NSMutableArray array];
        for (id r in usedArr) if ([r conformsToProtocol:@protocol(MTLBuffer)]) [refs addObject:bref(r)];
        emit(@{@"ev": @"dispatch", @"seq": @(seq), @"enc": @(eid),
               @"cb": @(cb ? cb->cbid : 0), @"bufs": refs, @"icb_exec": @YES, @"render": @YES});
    }
    if (cb && indBuf) touch(cb, indBuf);
    return seq;
}

static NSArray *render_execute_icb_core(id enc, RecRenderEnc *e, id icb, RecICB *s, NSRange rg, NSString *how) {
    LOCK;
    BOOL gpuW = s->gpuWritten;
    uint64_t snapGen = s->gen;
    NSUInteger maxCount = s->maxCount;
    BOOL inheritPSO = s->inheritPSO;
    BOOL inheritBuffers = s->inheritBuffers;
    UNLOCK;
    if (gpuW) {
        render_bump_opaque_draw(enc);
        long rseq = record_render_icb_exec(e, icb, s, rg, nil, 0, how);
        return rseq >= 0 ? @[@(rseq)] : @[];
    }

    // Snapshot encoder state once before iterating commands.
    RecRenderEnc *base = [RecRenderEnc new];
    base->lock = OS_UNFAIR_LOCK_INIT;
    os_unfair_lock_lock(&e->lock);
    base->pso = e->pso;
    base->cb = e->cb;
    base->cbObj = e->cbObj;
    base->eid = e->eid;
    base->mtl4 = e->mtl4;
    base->passInfo = e->passInfo;
    base->hasViewport = e->hasViewport;
    base->viewport = e->viewport;
    base->hasCullMode = e->hasCullMode;
    base->cullMode = e->cullMode;
    base->hasWinding = e->hasWinding;
    base->frontFacingWinding = e->frontFacingWinding;
    base->hasTextures = e->hasTextures;
    memcpy(base->rtexSubres, e->rtexSubres, sizeof(base->rtexSubres));
    memcpy(base->rtexFresh, e->rtexFresh, sizeof(base->rtexFresh));
    memcpy(base->accelUids, e->accelUids, sizeof(base->accelUids));
    memcpy(base->accelUntracked, e->accelUntracked, sizeof(base->accelUntracked));
    base->rtAccels = e->rtAccels ? [e->rtAccels mutableCopy] : nil;
    base->used = e->used ? [e->used copy] : nil;
    base->usedUsage = e->usedUsage ? [e->usedUsage mutableCopy] : nil;
    base->usedHeaps = e->usedHeaps ? [e->usedHeaps copy] : nil;
    base->heaps = e->heaps;
    base->hasColorAttMap = e->hasColorAttMap;
    memcpy(base->colorAttMap, e->colorAttMap, sizeof(base->colorAttMap));
    base->firstDrawClean = (e->drawCount == 0 && e->firstDrawClean);
    for (int k = 0; k < MAXB; k++) {
        base->vbufs[k] = e->vbufs[k]; base->vbuf_uids[k] = e->vbuf_uids[k]; base->voffs[k] = e->voffs[k]; base->vstrides[k] = e->vstrides[k];
        base->vbytes[k] = e->vbytes[k]; base->vnil[k] = e->vnil[k];
        base->fbufs[k] = e->fbufs[k]; base->fbuf_uids[k] = e->fbuf_uids[k]; base->foffs[k] = e->foffs[k]; base->fbytes[k] = e->fbytes[k]; base->fnil[k] = e->fnil[k];
        base->obufs[k] = e->obufs[k]; base->obuf_uids[k] = e->obuf_uids[k]; base->ooffs[k] = e->ooffs[k]; base->obytes[k] = e->obytes[k]; base->onil[k] = e->onil[k];
        base->mbufs[k] = e->mbufs[k]; base->mbuf_uids[k] = e->mbuf_uids[k]; base->moffs[k] = e->moffs[k]; base->mbytes[k] = e->mbytes[k]; base->mnil[k] = e->mnil[k];
    }
    os_unfair_lock_unlock(&e->lock);

    NSMutableArray *icbSeqs = [NSMutableArray array];
    BOOL unseen = NO, fenced = NO, sawDraw = NO;
    NSUInteger lim = rg.location < maxCount ? MIN(rg.length, maxCount - rg.location) : 0;
    if (rg.length > lim) unseen = YES;
    long cbid = base->cb ? base->cb->cbid : 0;
    id prevPso = base->pso;
    for (NSUInteger k = 0; k < lim; k++) {
        NSUInteger i = rg.location + k;
        LOCK;
        RecIRenderCmd *cm = [s->gpuChanged containsIndex:i] ? nil : s->renderCmds[@(i)];
        BOOL bar = !cm || cm->barrier;
        int dkind = cm ? cm->drawKind : 0;
        id cmPso = cm ? cm->pso : nil;
        NSUInteger primType = cm ? cm->primType : 0;
        NSUInteger vStart = cm ? cm->vStart : 0, vCount = cm ? cm->vCount : 0;
        NSUInteger instCount = cm ? cm->instCount : 0, baseInst = cm ? cm->baseInstance : 0;
        NSInteger baseVert = cm ? cm->baseVertex : 0;
        NSUInteger idxCount = cm ? cm->indexCount : 0, idxType = cm ? cm->indexType : 0;
        id<MTLBuffer> idxBuf = cm ? cm->indexBuffer : nil;
        uint64_t idxBufUid = cm ? cm->indexBufferUid : 0;
        NSUInteger idxOff = cm ? cm->indexOffset : 0;
        MTLSize mg = cm ? cm->meshGrid : MTLSizeMake(0, 0, 0);
        MTLSize ot = cm ? cm->objectTpt : MTLSizeMake(0, 0, 0);
        MTLSize mt = cm ? cm->meshTpt : MTLSizeMake(0, 0, 0);
        id cvbufs[MAXB] = {0}, cfbufs[MAXB] = {0}, cobufs[MAXB] = {0}, cmbufs[MAXB] = {0};
        uint64_t cvuids[MAXB] = {0}, cfuids[MAXB] = {0}, couids[MAXB] = {0}, cmuids[MAXB] = {0};
        NSUInteger cvoffs[MAXB] = {0}, cvstrides[MAXB], cfoffs[MAXB] = {0}, cooffs[MAXB] = {0}, cmoffs[MAXB] = {0};
        BOOL cvnil[MAXB] = {0}, cfnil[MAXB] = {0}, conil[MAXB] = {0}, cmnil[MAXB] = {0};
        for (int b = 0; b < MAXB; b++) cvstrides[b] = NOSTRIDE;
        if (cm && dkind > 0 && !inheritBuffers) {
            for (int b = 0; b < MAXB; b++) {
                cvbufs[b] = cm->vbufs[b]; cvuids[b] = cm->vbuf_uids[b]; cvoffs[b] = cm->voffs[b]; cvstrides[b] = cm->vstrides[b]; cvnil[b] = cm->vnil[b];
                cfbufs[b] = cm->fbufs[b]; cfuids[b] = cm->fbuf_uids[b]; cfoffs[b] = cm->foffs[b]; cfnil[b] = cm->fnil[b];
                cobufs[b] = cm->obufs[b]; couids[b] = cm->obuf_uids[b]; cooffs[b] = cm->ooffs[b]; conil[b] = cm->onil[b];
                cmbufs[b] = cm->mbufs[b]; cmuids[b] = cm->mbuf_uids[b]; cmoffs[b] = cm->moffs[b]; cmnil[b] = cm->mnil[b];
            }
        }
        UNLOCK;

        if (bar && !fenced && g_events_on) {
            emit(@{@"ev": @"render_barrier", @"cb": @(cbid), @"enc": @(base->eid),
                   @"scope": @((NSUInteger)(MTLBarrierScopeBuffers | MTLBarrierScopeTextures | MTLBarrierScopeRenderTargets)),
                   @"res": @[], @"icb": @(i)});
            fenced = YES;
        }
        if (!cm || dkind < 0) {
            unseen = YES;
            sawDraw = YES;
            render_bump_opaque_draw(enc);
            continue;
        }
        if (dkind == 0) continue;
        fenced = NO;

        BOOL isMeshCmd = (dkind == 3 || dkind == 4);
        BOOL isZeroCmd = (dkind == 1 && (vCount == 0 || instCount == 0))
            || (dkind == 2 && (idxCount == 0 || instCount == 0))
            || (isMeshCmd && (mg.width == 0 || mg.height == 0 || mg.depth == 0 ||
                              mt.width == 0 || mt.height == 0 || mt.depth == 0));

        RecRenderEnc *st = [RecRenderEnc new];
        st->lock = OS_UNFAIR_LOCK_INIT;
        st->pso = inheritPSO ? base->pso : cmPso;
        if (!inheritPSO && prevPso && st->pso != prevPso) {
            memset(base->rtexFresh, 0, sizeof(base->rtexFresh));
        }
        if (!inheritPSO && st->pso) prevPso = st->pso;
        st->cb = base->cb;
        st->cbObj = base->cbObj;
        st->eid = base->eid;
        st->mtl4 = base->mtl4;
        st->passInfo = base->passInfo;
        st->hasViewport = base->hasViewport; st->viewport = base->viewport;
        st->hasCullMode = base->hasCullMode; st->cullMode = base->cullMode;
        st->hasWinding = base->hasWinding; st->frontFacingWinding = base->frontFacingWinding;
        st->hasTextures = base->hasTextures;
        st->hasColorAttMap = base->hasColorAttMap;
        memcpy(st->colorAttMap, base->colorAttMap, sizeof(st->colorAttMap));
        memcpy(st->rtexSubres, base->rtexSubres, sizeof(st->rtexSubres));
        memcpy(st->rtexFresh, base->rtexFresh, sizeof(st->rtexFresh));
        memcpy(st->accelUids, base->accelUids, sizeof(st->accelUids));
        memcpy(st->accelUntracked, base->accelUntracked, sizeof(st->accelUntracked));
        st->rtAccels = base->rtAccels;
        st->used = base->used;
        st->usedUsage = base->usedUsage;
        st->usedHeaps = base->usedHeaps;
        st->heaps = base->heaps;
        st->firstDrawClean = (!sawDraw && base->firstDrawClean);
        for (int b = 0; b < MAXB; b++) {
            if (inheritBuffers) {
                st->vbufs[b] = base->vbufs[b]; st->vbuf_uids[b] = base->vbuf_uids[b]; st->voffs[b] = base->voffs[b]; st->vstrides[b] = base->vstrides[b];
                st->vbytes[b] = base->vbytes[b]; st->vnil[b] = base->vnil[b];
                st->fbufs[b] = base->fbufs[b]; st->fbuf_uids[b] = base->fbuf_uids[b]; st->foffs[b] = base->foffs[b]; st->fbytes[b] = base->fbytes[b]; st->fnil[b] = base->fnil[b];
                st->obufs[b] = base->obufs[b]; st->obuf_uids[b] = base->obuf_uids[b]; st->ooffs[b] = base->ooffs[b]; st->obytes[b] = base->obytes[b]; st->onil[b] = base->onil[b];
                st->mbufs[b] = base->mbufs[b]; st->mbuf_uids[b] = base->mbuf_uids[b]; st->moffs[b] = base->moffs[b]; st->mbytes[b] = base->mbytes[b]; st->mnil[b] = base->mnil[b];
            } else {
                st->vbufs[b] = cvbufs[b]; st->vbuf_uids[b] = cvuids[b]; st->voffs[b] = cvoffs[b]; st->vstrides[b] = cvstrides[b]; st->vnil[b] = cvnil[b];
                st->fbufs[b] = cfbufs[b]; st->fbuf_uids[b] = cfuids[b]; st->foffs[b] = cfoffs[b]; st->fnil[b] = cfnil[b];
                st->obufs[b] = cobufs[b]; st->obuf_uids[b] = couids[b]; st->ooffs[b] = cooffs[b]; st->onil[b] = conil[b];
                st->mbufs[b] = cmbufs[b]; st->mbuf_uids[b] = cmuids[b]; st->moffs[b] = cmoffs[b]; st->mnil[b] = cmnil[b];
            }
        }

        NSString *dkStr = dkind == 1 ? @"primitives" : dkind == 2 ? @"indexed" : dkind == 3 ? @"mesh_threadgroups" : @"mesh_threads";
        NSString *note = [NSString stringWithFormat:@"icb(%@ cmd=%lu)", how ?: @"range", (unsigned long)i];
        long rseq = record_render_draw_state(st, dkStr, primType, vStart, vCount, instCount,
                                             baseVert, baseInst, idxCount, idxType, idxBuf, idxBufUid, idxOff, NSUIntegerMax,
                                             mg, ot, mt, note);
        if (rseq >= 0) [icbSeqs addObject:@(rseq)];
        if (!isZeroCmd) {
            sawDraw = YES;
            os_unfair_lock_lock(&e->lock);
            e->drawCount++;
            os_unfair_lock_unlock(&e->lock);
        }
    }
    if (base->cb && icbSeqs.count) {
        LOCK; [base->cb->icbChecks addObject:@[icb, @(snapGen), icbSeqs]]; UNLOCK;
    }
    if (unseen) note_unsupported(@"indirect render command buffer commands not encoded through supported MTLIndirectRenderCommand draws: not recorded");
    return icbSeqs;
}

MTLREC_INTERNAL void render_execute_icb(id enc, id icb, NSRange rg, NSString *how) {
    RecRenderEnc *e = render_enc_state(enc);
    RecICB *s = icb_state(icb);
    if (!e || !rg.length) return;
    emit_icb_exec_read(enc, icb, rg.location, rg.length);
    if (!s) {
        render_bump_opaque_draw(enc);
        return;
    }
    (void)render_execute_icb_core(enc, e, icb, s, rg, how);
}

MTLREC_INTERNAL void render_execute_icb_indirect(id enc, id icb, id<MTLBuffer> ib, NSUInteger off) {
    RecRenderEnc *e = render_enc_state(enc);
    RecICB *s = icb_state(icb);
    if (!e) return;
    if (ib) emit_indirect_read(enc, @"icb_range", ib, off, 8);
    if (!s) {
        render_bump_opaque_draw(enc);
        return;
    }
    emit_icb_exec_read(enc, icb, 0, s->maxCount);
    LOCK;
    BOOL gpuW = s->gpuWritten;
    UNLOCK;
    if (gpuW) {
        render_bump_opaque_draw(enc);
        (void)record_render_icb_exec(e, icb, s, NSMakeRange(0, s->maxCount), ib, off, @"indirect-gpu-range");
        return;
    }
    RecCB *cb = nil;
    BOOL firstDraw = NO;
    os_unfair_lock_lock(&e->lock);
    cb = e->cb;
    firstDraw = (e->drawCount == 0 && e->firstDrawClean);
    os_unfair_lock_unlock(&e->lock);
    BOOL prev_ignore_opaque = t_ignore_self_opaque;
    if (firstDraw && cb && cb->opaque) t_ignore_self_opaque = YES;
    BOOL ibDirty = ib ? is_dirty(ib) : YES;
    t_ignore_self_opaque = prev_ignore_opaque;
    if (ib && !ibDirty && !waits_pending() && !enqueued_ahead(cb) &&
        cpu_visible(ib) && ib.length >= 8 && off <= ib.length - 8) {
        const uint8_t *ibp = (const uint8_t *)ib.contents;
        if (ibp) {
            uint32_t rv[2];
            int gsup = guard_suppress_push();
            memcpy(rv, ibp + off, 8);
            guard_suppress_pop(gsup);
            if (rv[0] <= s->maxCount && rv[1] <= s->maxCount - rv[0] && rv[1] > 0) {
                uint64_t h = snap_hash((const uint8_t *)rv, 8);
                NSArray *icbSeqs = render_execute_icb_core(enc, e, icb, s, NSMakeRange(rv[0], rv[1]), @"indirect-range");
                if (cb) touch(cb, ib);
                if (cb && icbSeqs.count) {
                    LOCK;
                    for (NSNumber *sq in icbSeqs)
                        [cb->checks addObject:@[sq, wbox(ib), @(off), @(8), @(h), @"*indirect*"]];
                    UNLOCK;
                }
                return;
            }
        }
    }
    render_bump_opaque_draw(enc);
    (void)record_render_icb_exec(e, icb, s, NSMakeRange(0, s->maxCount), ib, off, @"indirect-gpu-range");
}

static void render_clear_slot_locked(RecRenderEnc *e, NSUInteger stage, NSUInteger idx) {
    if (!e || stage >= 5 || idx >= MAXB) return;
    switch (stage) {
        case 0:
            e->vbufs[idx] = nil; e->vbuf_uids[idx] = 0; e->voffs[idx] = 0; e->vstrides[idx] = NOSTRIDE;
            e->vbytes[idx] = nil; e->vnil[idx] = NO;
            break;
        case 1:
            e->fbufs[idx] = nil; e->fbuf_uids[idx] = 0; e->foffs[idx] = 0;
            e->fbytes[idx] = nil; e->fnil[idx] = NO;
            break;
        case 2:
            e->obufs[idx] = nil; e->obuf_uids[idx] = 0; e->ooffs[idx] = 0;
            e->obytes[idx] = nil; e->onil[idx] = NO;
            break;
        case 3:
            e->mbufs[idx] = nil; e->mbuf_uids[idx] = 0; e->moffs[idx] = 0;
            e->mbytes[idx] = nil; e->mnil[idx] = NO;
            break;
        case 4:
            e->tbufs[idx] = nil; e->tbuf_uids[idx] = 0; e->toffs[idx] = 0;
            e->tbytes[idx] = nil; e->tnil[idx] = NO;
            break;
        default: break;
    }
    e->accelUids[stage][idx] = 0;
    e->accelUntracked[stage][idx] = NO;
    if (e->rtAccels.count) {
        NSString *slotKey = [NSString stringWithFormat:@"%lu:%lu", (unsigned long)stage, (unsigned long)idx];
        [e->rtAccels removeObjectForKey:slotKey];
    }
}

static void render_set_accel(id self, id accel, NSUInteger stage, NSUInteger idx) {
    RecRenderEnc *e = render_enc_state(self);
    if (!e || stage >= 5 || idx >= MAXB) return;
    uint64_t auid = accel ? (uint64_t)obj_uid(accel) : 0;
    BOOL auntracked = accel ? is_res_untracked(accel) : NO;
    NSDictionary *cd = nil;
    if (accel) {
        register_rid_kind(accel, RID_ACCEL);
        LOCK;
        cd = objc_getAssociatedObject(accel, kAccelDesc);
        UNLOCK;
    }
    NSString *slotKey = [NSString stringWithFormat:@"%lu:%lu", (unsigned long)stage, (unsigned long)idx];
    os_unfair_lock_lock(&e->lock);
    render_clear_slot_locked(e, stage, idx);
    e->accelUids[stage][idx] = auid;
    e->accelUntracked[stage][idx] = auntracked;
    if (accel) {
        if (!e->rtAccels) e->rtAccels = [NSMutableDictionary dictionary];
        e->rtAccels[slotKey] = cd ?: @{@"kind": @"unknown"};
    }
    os_unfair_lock_unlock(&e->lock);
}

static void hook_render_encoder_class(Class c) {
    CLAIM_GUARD(@"renderencoder", c);
    HOOK(c, "setRenderPipelineState:", ^void(id self, id pso) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                os_unfair_lock_lock(&e->lock);
                if (e->pso && pso != e->pso) {
                    memset(e->rtexFresh, 0, sizeof(e->rtexFresh));
                }
                e->pso = pso;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id))_o)(self, _s, pso);
        LEAVE;
    });
    // ---- vertex buffers / bytes
    HOOK(c, "setVertexBuffer:offset:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            uint64_t buid = 0;
            if (buf) { register_buffer(buf); buid = buf_pend_key_existing(buf); }
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                render_clear_slot_locked(e, 0, idx);
                e->vbufs[idx] = buf; e->vbuf_uids[idx] = buid; e->voffs[idx] = off; e->vstrides[idx] = NOSTRIDE;
                e->vnil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        LEAVE;
    });
    HOOK(c, "setVertexBuffer:offset:attributeStride:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger st, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            uint64_t buid = 0;
            if (buf) { register_buffer(buf); buid = buf_pend_key_existing(buf); }
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                render_clear_slot_locked(e, 0, idx);
                e->vbufs[idx] = buf; e->vbuf_uids[idx] = buid; e->voffs[idx] = off; e->vstrides[idx] = st;
                e->vnil[idx] = (buf == nil);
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
                uint64_t uids[MAXB] = {0};
                if (bs) {
                    for (NSUInteger i = 0; i < lim; i++) {
                        if (bs[i]) { register_buffer(bs[i]); uids[i] = buf_pend_key_existing(bs[i]); }
                    }
                }
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    render_clear_slot_locked(e, 0, idx);
                    e->vbufs[idx] = b; e->vbuf_uids[idx] = uids[i]; e->voffs[idx] = os ? os[i] : 0; e->vstrides[idx] = NOSTRIDE;
                    e->vnil[idx] = (b == nil);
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
                uint64_t uids[MAXB] = {0};
                if (bs) {
                    for (NSUInteger i = 0; i < lim; i++) {
                        if (bs[i]) { register_buffer(bs[i]); uids[i] = buf_pend_key_existing(bs[i]); }
                    }
                }
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    render_clear_slot_locked(e, 0, idx);
                    e->vbufs[idx] = b; e->vbuf_uids[idx] = uids[i]; e->voffs[idx] = os ? os[i] : 0; e->vstrides[idx] = ss ? ss[i] : NOSTRIDE;
                    e->vnil[idx] = (b == nil);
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
                render_clear_slot_locked(e, 0, idx);
                e->vbytes[idx] = data;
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
                render_clear_slot_locked(e, 0, idx);
                e->vstrides[idx] = st;
                e->vbytes[idx] = data;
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
            uint64_t buid = 0;
            if (buf) { register_buffer(buf); buid = buf_pend_key_existing(buf); }
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                render_clear_slot_locked(e, 1, idx);
                e->fbufs[idx] = buf; e->fbuf_uids[idx] = buid; e->foffs[idx] = off;
                e->fnil[idx] = (buf == nil);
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
                uint64_t uids[MAXB] = {0};
                if (bs) {
                    for (NSUInteger i = 0; i < lim; i++) {
                        if (bs[i]) { register_buffer(bs[i]); uids[i] = buf_pend_key_existing(bs[i]); }
                    }
                }
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    render_clear_slot_locked(e, 1, idx);
                    e->fbufs[idx] = b; e->fbuf_uids[idx] = uids[i]; e->foffs[idx] = os ? os[i] : 0;
                    e->fnil[idx] = (b == nil);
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
                render_clear_slot_locked(e, 1, idx);
                e->fbytes[idx] = data;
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
            uint64_t buid = 0;
            if (buf) { register_buffer(buf); buid = buf_pend_key_existing(buf); }
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                render_clear_slot_locked(e, 2, idx);
                e->obufs[idx] = buf; e->obuf_uids[idx] = buid; e->ooffs[idx] = off;
                e->onil[idx] = (buf == nil);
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
                uint64_t uids[MAXB] = {0};
                if (bs) {
                    for (NSUInteger i = 0; i < lim; i++) {
                        if (bs[i]) { register_buffer(bs[i]); uids[i] = buf_pend_key_existing(bs[i]); }
                    }
                }
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    render_clear_slot_locked(e, 2, idx);
                    e->obufs[idx] = b; e->obuf_uids[idx] = uids[i]; e->ooffs[idx] = os ? os[i] : 0;
                    e->onil[idx] = (b == nil);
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
                render_clear_slot_locked(e, 2, idx);
                e->obytes[idx] = data;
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
            uint64_t buid = 0;
            if (buf) { register_buffer(buf); buid = buf_pend_key_existing(buf); }
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                render_clear_slot_locked(e, 3, idx);
                e->mbufs[idx] = buf; e->mbuf_uids[idx] = buid; e->moffs[idx] = off;
                e->mnil[idx] = (buf == nil);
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
                uint64_t uids[MAXB] = {0};
                if (bs) {
                    for (NSUInteger i = 0; i < lim; i++) {
                        if (bs[i]) { register_buffer(bs[i]); uids[i] = buf_pend_key_existing(bs[i]); }
                    }
                }
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    render_clear_slot_locked(e, 3, idx);
                    e->mbufs[idx] = b; e->mbuf_uids[idx] = uids[i]; e->moffs[idx] = os ? os[i] : 0;
                    e->mnil[idx] = (b == nil);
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
                render_clear_slot_locked(e, 3, idx);
                e->mbytes[idx] = data;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
        LEAVE;
    });
    // ---- tile buffers / bytes / threadgroup memory / imageblock
    HOOK(c, "setTileBuffer:offset:atIndex:", ^void(id self, id buf, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            uint64_t buid = 0;
            if (buf) { register_buffer(buf); buid = buf_pend_key_existing(buf); }
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                os_unfair_lock_lock(&e->lock);
                render_clear_slot_locked(e, 4, idx);
                e->tbufs[idx] = buf; e->tbuf_uids[idx] = buid; e->toffs[idx] = off;
                e->tnil[idx] = (buf == nil);
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, buf, off, idx);
        LEAVE;
    });
    HOOK(c, "setTileBufferOffset:atIndex:", ^void(id self, NSUInteger off, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) { os_unfair_lock_lock(&e->lock); e->toffs[idx] = off; os_unfair_lock_unlock(&e->lock); }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, off, idx);
        LEAVE;
    });
    HOOK(c, "setTileBuffers:offsets:withRange:", ^void(id self, const __unsafe_unretained id *bs, const NSUInteger *os, NSRange rg) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && rg.location < MAXB) {
                NSUInteger lim = MIN(rg.length, MAXB - rg.location);
                uint64_t uids[MAXB] = {0};
                if (bs) {
                    for (NSUInteger i = 0; i < lim; i++) {
                        if (bs[i]) { register_buffer(bs[i]); uids[i] = buf_pend_key_existing(bs[i]); }
                    }
                }
                os_unfair_lock_lock(&e->lock);
                for (NSUInteger i = 0; i < lim; i++) {
                    NSUInteger idx = rg.location + i;
                    id b = bs ? bs[i] : nil;
                    render_clear_slot_locked(e, 4, idx);
                    e->tbufs[idx] = b; e->tbuf_uids[idx] = uids[i]; e->toffs[idx] = os ? os[i] : 0;
                    e->tnil[idx] = (b == nil);
                }
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, const NSUInteger *, NSRange))_o)(self, _s, bs, os, rg);
        LEAVE;
    });
    HOOK(c, "setTileBytes:length:atIndex:", ^void(id self, const void *p, NSUInteger len, NSUInteger idx) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e && idx < MAXB) {
                NSData *data = (p && len) ? [NSData dataWithBytes:p length:len] : [NSData data];
                os_unfair_lock_lock(&e->lock);
                render_clear_slot_locked(e, 4, idx);
                e->tbytes[idx] = data;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, const void *, NSUInteger, NSUInteger))_o)(self, _s, p, len, idx);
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
    HOOK(c, "setImageblockWidth:height:", ^void(id self, NSUInteger w, NSUInteger h) {
        ENTER(_n);
        if (outer) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                os_unfair_lock_lock(&e->lock);
                e->imageblockWidth = w; e->imageblockHeight = h; e->hasImageblockSize = YES;
                os_unfair_lock_unlock(&e->lock);
            }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger))_o)(self, _s, w, h);
        LEAVE;
    });
    // ---- acceleration structures (raytracing from render/tile shaders)
    static const char *const accelSels[] = {
        "setVertexAccelerationStructure:atBufferIndex:",
        "setFragmentAccelerationStructure:atBufferIndex:",
        "setObjectAccelerationStructure:atBufferIndex:",
        "setMeshAccelerationStructure:atBufferIndex:",
        "setTileAccelerationStructure:atBufferIndex:",
    };
    for (size_t i = 0; i < 5; i++) {
        NSUInteger stage = i;
        HOOK(c, accelSels[i], ^void(id self, id accel, NSUInteger idx) {
            ENTER(_n);
            if (outer) render_set_accel(self, accel, stage, idx);
            ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, accel, idx);
            LEAVE;
        });
    }
    // ---- residency (Zero-FP ZFP-5: record into used/usedHeaps only, NEVER into rtexSubres/read_tex_ranges)
    void (^renderUseRes)(id, id, NSUInteger) = ^(id encObj, id r, NSUInteger u) {
        if (!r) return;
        if ([r conformsToProtocol:@protocol(MTLBuffer)]) register_buffer(r);
        RecRenderEnc *e = render_enc_state(encObj);
        if (!e) return;
        NSString *rid = buf_id(r);
        os_unfair_lock_lock(&e->lock);
        [e->used addObject:r];
        e->usedUsage[rid] = @([e->usedUsage[rid] unsignedIntegerValue] | u);
        os_unfair_lock_unlock(&e->lock);
    };
    HOOK(c, "useResource:usage:stages:", ^void(id self, id r, NSUInteger u, NSUInteger stages) {
        ENTER(_n);
        if (outer) renderUseRes(self, r, u);
        ((void (*)(id, SEL, id, NSUInteger, NSUInteger))_o)(self, _s, r, u, stages);
        LEAVE;
    });
    HOOK(c, "useResources:count:usage:stages:", ^void(id self, const __unsafe_unretained id *rs, NSUInteger n, NSUInteger u, NSUInteger stages) {
        ENTER(_n);
        if (outer && rs && n) for (NSUInteger i = 0; i < n; i++) renderUseRes(self, rs[i], u);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, rs, n, u, stages);
        LEAVE;
    });
    HOOK(c, "useResource:usage:", ^void(id self, id r, NSUInteger u) {
        ENTER(_n);
        if (outer) renderUseRes(self, r, u);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, r, u);
        LEAVE;
    });
    HOOK(c, "useResources:count:usage:", ^void(id self, const __unsafe_unretained id *rs, NSUInteger n, NSUInteger u) {
        ENTER(_n);
        if (outer && rs && n) for (NSUInteger i = 0; i < n; i++) renderUseRes(self, rs[i], u);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger, NSUInteger))_o)(self, _s, rs, n, u);
        LEAVE;
    });
    void (^renderUseHeap)(id, id) = ^(id encObj, id h) {
        if (!h) return;
        RecRenderEnc *e = render_enc_state(encObj);
        if (!e) return;
        os_unfair_lock_lock(&e->lock);
        e->heaps = YES;
        [e->usedHeaps addObject:h];
        os_unfair_lock_unlock(&e->lock);
    };
    HOOK(c, "useHeap:stages:", ^void(id self, id h, NSUInteger stages) {
        ENTER(_n);
        if (outer) renderUseHeap(self, h);
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, h, stages);
        LEAVE;
    });
    HOOK(c, "useHeaps:count:stages:", ^void(id self, const __unsafe_unretained id *hs, NSUInteger n, NSUInteger stages) {
        ENTER(_n);
        if (outer && hs && n) for (NSUInteger i = 0; i < n; i++) renderUseHeap(self, hs[i]);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger, NSUInteger))_o)(self, _s, hs, n, stages);
        LEAVE;
    });
    HOOK(c, "useHeap:", ^void(id self, id h) {
        ENTER(_n);
        if (outer) renderUseHeap(self, h);
        ((void (*)(id, SEL, id))_o)(self, _s, h);
        LEAVE;
    });
    HOOK(c, "useHeaps:count:", ^void(id self, const __unsafe_unretained id *hs, NSUInteger n) {
        ENTER(_n);
        if (outer && hs && n) for (NSUInteger i = 0; i < n; i++) renderUseHeap(self, hs[i]);
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger))_o)(self, _s, hs, n);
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
    // ---- textures (marks render draw inexact if unrecorded textures are bound, and tracks UIDs for hazard tracing)
    static const char *const texSels[] = {
        "setVertexTexture:atIndex:", "setFragmentTexture:atIndex:",
        "setObjectTexture:atIndex:", "setMeshTexture:atIndex:",
        "setTileTexture:atIndex:",
    };
    for (size_t i = 0; i < 5; i++) {
        size_t stage = i;
        HOOK(c, texSels[i], ^void(id self, id tex, NSUInteger idx) {
            ENTER(_n);
            if (outer) {
                RecRenderEnc *e = render_enc_state(self);
                if (e) {
                    RecTexSubres sr = tex ? resolve_tex_subres((id<MTLTexture>)tex) : (RecTexSubres){0};
                    os_unfair_lock_lock(&e->lock);
                    if (tex) e->hasTextures = YES;
                    if (idx < MAXT) {
                        e->rtexSubres[stage][idx] = sr;
                        e->rtexFresh[stage][idx] = (sr.uid != 0);
                    }
                    os_unfair_lock_unlock(&e->lock);
                }
            }
            ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, tex, idx);
            LEAVE;
        });
    }
    static const char *const texRangeSels[] = {
        "setVertexTextures:withRange:", "setFragmentTextures:withRange:",
        "setObjectTextures:withRange:", "setMeshTextures:withRange:",
        "setTileTextures:withRange:",
    };
    for (size_t i = 0; i < 5; i++) {
        size_t stage = i;
        HOOK(c, texRangeSels[i], ^void(id self, const __unsafe_unretained id *ts, NSRange rg) {
            ENTER(_n);
            if (outer && rg.length > 0) {
                RecRenderEnc *e = render_enc_state(self);
                if (e) {
                    BOOL anyTex = NO;
                    RecTexSubres srs[MAXT];
                    NSUInteger trackLim = (rg.location < MAXT) ? MIN(rg.length, (NSUInteger)(MAXT - rg.location)) : 0;
                    NSUInteger scanLim = MIN(rg.length, (NSUInteger)256);
                    for (NSUInteger k = 0; k < trackLim; k++) {
                        id t = ts ? ts[k] : nil;
                        if (t) {
                            anyTex = YES;
                            srs[k] = resolve_tex_subres((id<MTLTexture>)t);
                        } else {
                            srs[k] = (RecTexSubres){0};
                        }
                    }
                    if (!anyTex && ts) {
                        for (NSUInteger k = trackLim; k < scanLim; k++) {
                            if (ts[k]) { anyTex = YES; break; }
                        }
                    }
                    os_unfair_lock_lock(&e->lock);
                    if (anyTex) e->hasTextures = YES;
                    for (NSUInteger k = 0; k < trackLim; k++) {
                        e->rtexSubres[stage][rg.location + k] = srs[k];
                        e->rtexFresh[stage][rg.location + k] = (srs[k].uid != 0);
                    }
                    os_unfair_lock_unlock(&e->lock);
                }
            }
            ((void (*)(id, SEL, const __unsafe_unretained id *, NSRange))_o)(self, _s, ts, rg);
            LEAVE;
        });
    }
    // ---- barriers & fences (ordering trace)
    HOOK(c, "textureBarrier", ^void(id self) {
        ENTER(_n);
        if (outer && g_events_on) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                long cbid = e->cb ? e->cb->cbid : 0;
                emit(@{@"ev": @"render_barrier", @"cb": @(cbid), @"enc": @(e->eid),
                       @"scope": @((NSUInteger)MTLBarrierScopeRenderTargets), @"res": @[]});
            }
        }
        ((void (*)(id, SEL))_o)(self, _s);
        LEAVE;
    });
    HOOK(c, "memoryBarrierWithScope:afterStages:beforeStages:", ^void(id self, NSUInteger scope, NSUInteger afterSt, NSUInteger beforeSt) {
        ENTER(_n);
        if (outer && g_events_on) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                long cbid = e->cb ? e->cb->cbid : 0;
                emit(@{@"ev": @"render_barrier", @"cb": @(cbid), @"enc": @(e->eid),
                       @"scope": @(scope), @"res": @[]});
            }
        }
        ((void (*)(id, SEL, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, scope, afterSt, beforeSt);
        LEAVE;
    });
    HOOK(c, "memoryBarrierWithResources:count:afterStages:beforeStages:", ^void(id self, const __unsafe_unretained id *rs, NSUInteger cnt, NSUInteger afterSt, NSUInteger beforeSt) {
        ENTER(_n);
        if (outer && g_events_on) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                long cbid = e->cb ? e->cb->cbid : 0;
                NSMutableArray *resUids = [NSMutableArray array];
                if (rs) {
                    NSUInteger lim = MIN(cnt, (NSUInteger)4096);
                    for (NSUInteger i = 0; i < lim; i++) {
                        id r = rs[i];
                        if (!r) continue;
                        if ([r conformsToProtocol:@protocol(MTLTexture)]) {
                            RecTexSubres sr = resolve_tex_subres((id<MTLTexture>)r);
                            [resUids addObject:@(sr.uid)];
                        } else if ([r conformsToProtocol:@protocol(MTLBuffer)]) {
                            register_buffer((id<MTLBuffer>)r);
                            RecBufTag *tag = objc_getAssociatedObject(r, kTag);
                            [resUids addObject:@(tag ? tag->uid : obj_uid(r))];
                        } else {
                            [resUids addObject:@(obj_uid(r))];
                        }
                    }
                }
                emit(@{@"ev": @"render_barrier", @"cb": @(cbid), @"enc": @(e->eid),
                       @"scope": @0, @"res": resUids});
            }
        }
        ((void (*)(id, SEL, const __unsafe_unretained id *, NSUInteger, NSUInteger, NSUInteger))_o)(self, _s, rs, cnt, afterSt, beforeSt);
        LEAVE;
    });
    HOOK(c, "updateFence:afterStages:", ^void(id self, id f, NSUInteger afterSt) {
        ENTER(_n);
        if (outer && g_events_on && f) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                long cbid = e->cb ? e->cb->cbid : 0;
                emit(@{@"ev": @"fence_update", @"cb": @(cbid), @"enc": @(e->eid), @"fence": @(obj_uid(f))});
            }
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, afterSt);
        LEAVE;
    });
    HOOK(c, "waitForFence:beforeStages:", ^void(id self, id f, NSUInteger beforeSt) {
        ENTER(_n);
        if (outer && g_events_on && f) {
            RecRenderEnc *e = render_enc_state(self);
            if (e) {
                long cbid = e->cb ? e->cb->cbid : 0;
                emit(@{@"ev": @"fence_wait", @"cb": @(cbid), @"enc": @(e->eid), @"fence": @(obj_uid(f))});
            }
        }
        ((void (*)(id, SEL, id, NSUInteger))_o)(self, _s, f, beforeSt);
        LEAVE;
    });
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
#define HOOK_RENDER_BUMP_COND(SELSTR, SIG, ARGS, COND, STAGES, CALL) \
    HOOK(c, SELSTR, ^void ARGS { ENTER(_n); if (outer && (COND)) render_bump_draw_stages(self, STAGES); ((void (*)SIG)_o) CALL; LEAVE; })
    HOOK_RENDER_BUMP_COND("drawPrimitives:indirectBuffer:indirectBufferOffset:",
        (id, SEL, NSUInteger, id, NSUInteger), (id self, NSUInteger pt, id ib, NSUInteger off),
        YES, REC_STAGES_REGULAR, (self, _s, pt, ib, off));
    HOOK_RENDER_BUMP_COND("drawIndexedPrimitives:indexType:indexBuffer:indexBufferOffset:indirectBuffer:indirectBufferOffset:",
        (id, SEL, NSUInteger, NSUInteger, id, NSUInteger, id, NSUInteger),
        (id self, NSUInteger pt, NSUInteger it, id ibuf, NSUInteger ioff, id ind, NSUInteger indOff),
        YES, REC_STAGES_REGULAR, (self, _s, pt, it, ibuf, ioff, ind, indOff));
    HOOK_RENDER_BUMP_COND("drawMeshThreadgroupsWithIndirectBuffer:indirectBufferOffset:threadsPerObjectThreadgroup:threadsPerMeshThreadgroup:",
        (id, SEL, id, NSUInteger, MTLSize, MTLSize), (id self, id ind, NSUInteger indOff, MTLSize ot, MTLSize mt),
        (mt.width > 0 && mt.height > 0 && mt.depth > 0), REC_STAGES_MESH, (self, _s, ind, indOff, ot, mt));
    HOOK(c, "dispatchThreadsPerTile:", ^void(id self, MTLSize sz) {
        ENTER(_n);
        if (outer) record_tile_dispatch(self, sz);
        ((void (*)(id, SEL, MTLSize))_o)(self, _s, sz);
        LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:withRange:", ^void(id self, id icb, NSRange rg) {
        ENTER(_n);
        if (outer) render_execute_icb(self, icb, rg, @"range");
        ((void (*)(id, SEL, id, NSRange))_o)(self, _s, icb, rg);
        LEAVE;
    });
    HOOK(c, "executeCommandsInBuffer:indirectBuffer:indirectBufferOffset:", ^void(id self, id icb, id ib, NSUInteger off) {
        ENTER(_n);
        if (outer) render_execute_icb_indirect(self, icb, ib, off);
        ((void (*)(id, SEL, id, id, NSUInteger))_o)(self, _s, icb, ib, off);
        LEAVE;
    });
    HOOK_RENDER_BUMP_COND("drawPatches:patchStart:patchCount:patchIndexBuffer:patchIndexBufferOffset:instanceCount:baseInstance:",
        (id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger, NSUInteger, NSUInteger),
        (id self, NSUInteger ncp, NSUInteger ps, NSUInteger pc, id pib, NSUInteger pio, NSUInteger ic, NSUInteger bi),
        (pc > 0 && ic > 0), REC_STAGES_REGULAR, (self, _s, ncp, ps, pc, pib, pio, ic, bi));
    HOOK_RENDER_BUMP_COND("drawIndexedPatches:patchStart:patchCount:patchIndexBuffer:patchIndexBufferOffset:controlPointIndexBuffer:controlPointIndexBufferOffset:instanceCount:baseInstance:",
        (id, SEL, NSUInteger, NSUInteger, NSUInteger, id, NSUInteger, id, NSUInteger, NSUInteger, NSUInteger),
        (id self, NSUInteger ncp, NSUInteger ps, NSUInteger pc, id pib, NSUInteger pio, id cib, NSUInteger cio, NSUInteger ic, NSUInteger bi),
        (pc > 0 && ic > 0), REC_STAGES_REGULAR, (self, _s, ncp, ps, pc, pib, pio, cib, cio, ic, bi));
#undef HOOK_RENDER_BUMP_COND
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
    e->used = [NSHashTable hashTableWithOptions:NSPointerFunctionsWeakMemory | NSPointerFunctionsObjectPointerPersonality];
    e->usedUsage = [NSMutableDictionary dictionary];
    e->usedHeaps = [NSHashTable hashTableWithOptions:NSPointerFunctionsWeakMemory | NSPointerFunctionsObjectPointerPersonality];
    for (int i = 0; i < MAXB; i++) e->vstrides[i] = NOSTRIDE;
    NSMutableArray *atts = g_events_on ? [NSMutableArray array] : nil;
    if ([desc isKindOfClass:[MTLRenderPassDescriptor class]]) {
        MTLRenderPassDescriptor *rpd = (MTLRenderPassDescriptor *)desc;
        e->passInfo = render_pass_info(rpd);
        @try {
            if ([rpd respondsToSelector:@selector(tileWidth)]) e->passTileWidth = rpd.tileWidth;
            if ([rpd respondsToSelector:@selector(tileHeight)]) e->passTileHeight = rpd.tileHeight;
            if ([rpd respondsToSelector:@selector(imageblockSampleLength)]) e->imageblockSampleLength = rpd.imageblockSampleLength;
            for (NSUInteger i = 0; i < 8; i++) {
                MTLRenderPassColorAttachmentDescriptor *ca = rpd.colorAttachments[i];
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
            MTLRenderPassDepthAttachmentDescriptor *da = rpd.depthAttachment;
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
            MTLRenderPassStencilAttachmentDescriptor *sa = rpd.stencilAttachment;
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
    if (g_events_on) {
        long cbid = e->cb ? e->cb->cbid : 0;
        emit(@{@"ev": @"render_pass", @"cb": @(cbid), @"enc": @(e->eid), @"attachments": atts ?: @[]});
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
                if ([kind isEqualToString:@"accel"]) accel_encoder_created((__bridge id)r, self);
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
                if ([kind isEqualToString:@"accel"]) accel_encoder_created((__bridge id)r, self);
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

