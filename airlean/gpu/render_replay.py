"""Stage A offscreen render replay for Metal Graphics pipelines (Vertex / Fragment / Mesh / Object).

Reconstructs an offscreen `MTLRenderPassDescriptor` (matching recorded attachment pixel formats and
render target dimensions), `MTLRenderPipelineState` (including `MTLVertexDescriptor` for `stage_in`
layouts, or `MTLMeshRenderPipelineDescriptor` for object/mesh pipelines), all stage buffer/bytes
bindings (preserving `buffer_id` aliasing across stages), and any index buffer, and executes the
recorded draw call on the GPU under Metal Shader Validation.
"""
from __future__ import annotations

import base64
import json
from typing import Any

from airlean.dispatch import Dispatch, LazyBytes

_RENDER_DRAW_KINDS = frozenset({"primitives", "indexed", "mesh_threadgroups", "mesh_threads"})
_STAGE_BUF_KEYS = ("vertex_buffers", "fragment_buffers", "object_buffers", "mesh_buffers")
_STAGE_FN_KEYS = ("vertex_function", "fragment_function", "object_function", "mesh_function")
# Combined depth+stencil pixel formats (MTLPixelFormatDepth24Unorm_Stencil8 = 255,
# MTLPixelFormatDepth32Float_Stencil8 = 260, MTLPixelFormatX32_Stencil8 = 261,
# MTLPixelFormatX24_Stencil8 = 262).
_COMBINED_DS_FORMATS = frozenset({255, 260, 261, 262})
_MAX_RT_DIM = 4096


def is_render_dispatch(d: Dispatch) -> bool:
    """Whether `d` is a recorded Metal render draw call."""
    return d.dispatch_kind == "render" or (d.extra or {}).get("stage") == "render"


def render_function_names(d: Dispatch) -> list[str]:
    """Every shader function name belonging to render draw `d` (deduplicated, in order)."""
    names: list[str] = []
    if d.kernel:
        names.append(d.kernel)
    render = (d.extra or {}).get("render")
    if isinstance(render, dict):
        for k in _STAGE_FN_KEYS:
            fn = render.get(k)
            if isinstance(fn, dict):
                nm = fn.get("kernel")
                if isinstance(nm, str) and nm and nm not in names:
                    names.append(nm)
    return names


def render_not_replayable(d: Dispatch) -> str:
    """Why stage A cannot replay render draw `d` ("": it can)."""
    render = (d.extra or {}).get("render")
    if not isinstance(render, dict):
        return "missing render draw metadata"
    draw_kind = render.get("draw_kind")
    if draw_kind not in _RENDER_DRAW_KINDS:
        return f"unsupported render draw_kind {draw_kind!r}"
    if "(unsupported)" in (d.origin or ""):
        unsup = [w for w in d.origin.split() if w.endswith("(unsupported)")]
        if unsup:
            return ", ".join(unsup)
    if draw_kind == "indexed" and not isinstance(render.get("index_buffer"), dict):
        return "indexed draw missing index_buffer"
    has_fn = False
    for k in _STAGE_FN_KEYS:
        fn = render.get(k)
        if fn is None:
            continue
        if not isinstance(fn, dict):
            return f"malformed {k}"
        has_fn = True
        if not (fn.get("source") or fn.get("library_path")):
            return f"no code recorded for {k} ({fn.get('kernel')!r})"
    if not has_fn:
        return "no shader functions recorded"
    return ""


def _decode_bytes(val: Any) -> bytes | None:
    if val is None:
        return None
    if isinstance(val, LazyBytes):
        return val.get()
    if isinstance(val, (bytes, bytearray, memoryview)):
        return bytes(val)
    if isinstance(val, str):
        return base64.b64decode(val)
    return None


def _b64_decoded_len(val: Any) -> int:
    if val is None:
        return 0
    if isinstance(val, (bytes, bytearray, memoryview, LazyBytes)):
        return len(val)
    if isinstance(val, str):
        if not val:
            return 0
        return len(val) * 3 // 4 - val[-2:].count("=")
    return 0


def _all_render_buf_dicts(render: dict) -> list[dict]:
    out: list[dict] = []
    for k in _STAGE_BUF_KEYS:
        for b in render.get(k) or ():
            if isinstance(b, dict):
                out.append(b)
    ib = render.get("index_buffer")
    if isinstance(ib, dict):
        out.append(ib)
    return out


def render_inputs_exact(d: Dispatch) -> bool:
    """Whether every buffer/index input of render draw `d` has a valid, complete snapshot."""
    render = (d.extra or {}).get("render")
    if not isinstance(render, dict):
        return False
    if render.get("has_textures"):
        return False
    bufs = _all_render_buf_dicts(render)
    exact_prefix: dict[str, int] = {}
    for b in bufs:
        if not b.get("data_valid"):
            return False
        length = int(b.get("length") or 0)
        if length > 0 and _b64_decoded_len(b.get("data")) < length:
            return False
        bid = str(b.get("buffer_id") or "")
        off = int(b.get("offset") or 0)
        if bid:
            cov = 0
            if off == 0:
                cov = length
            elif _b64_decoded_len(b.get("data_before")) >= off:
                cov = off + length
            if cov > exact_prefix.get(bid, 0):
                exact_prefix[bid] = cov
    for b in bufs:
        off = int(b.get("offset") or 0)
        if off <= 0:
            continue
        if _b64_decoded_len(b.get("data_before")) >= off:
            continue
        bid = str(b.get("buffer_id") or "")
        if not bid or exact_prefix.get(bid, 0) < off:
            return False
    return True


def _load_stage_fn(st: dict, fn_spec: dict | None):
    if not isinstance(fn_spec, dict):
        return None
    from airlean.gpu import runner
    if fn_spec.get("source"):
        kind, payload = "source", str(fn_spec["source"])
    elif fn_spec.get("library_path"):
        from airlean.engine import sandbox
        lp = str(fn_spec["library_path"])
        kind, payload = "metallib", (str(sandbox.library(lp)) if sandbox.untrusted() else lp)
    else:
        raise RuntimeError(f"render function {fn_spec.get('kernel')!r} has no source or library_path")
    lib = runner._library(st, kind, payload, fn_spec.get("compile_options") or {})
    return runner._function(st, lib, str(fn_spec.get("kernel") or ""), fn_spec.get("function_constants") or {})


def _build_vertex_descriptor(Metal, vd_spec: dict | None):
    if not isinstance(vd_spec, dict):
        return None
    vd = Metal.MTLVertexDescriptor.vertexDescriptor()
    for attr in vd_spec.get("attributes") or ():
        idx = int(attr["index"])
        a = vd.attributes().objectAtIndexedSubscript_(idx)
        a.setFormat_(int(attr["format"]))
        a.setOffset_(int(attr["offset"]))
        a.setBufferIndex_(int(attr["buffer_index"]))
    for lay in vd_spec.get("layouts") or ():
        bidx = int(lay["buffer_index"])
        l = vd.layouts().objectAtIndexedSubscript_(bidx)
        l.setStride_(int(lay["stride"]))
        if lay.get("step_function") is not None:
            l.setStepFunction_(int(lay["step_function"]))
        if lay.get("step_rate") is not None:
            l.setStepRate_(int(lay["step_rate"]))
    return vd


def _build_render_pso(st: dict, render: dict):
    Metal, dev = st["Metal"], st["dev"]
    is_mesh = render.get("draw_kind") in ("mesh_threadgroups", "mesh_threads")
    cache_key = json.dumps({
        "is_mesh": is_mesh,
        "vf": render.get("vertex_function"),
        "ff": render.get("fragment_function"),
        "of": render.get("object_function"),
        "mf": render.get("mesh_function"),
        "vd": render.get("vertex_descriptor"),
        "pipe": render.get("pipeline"),
    }, sort_keys=True, default=str)
    psos = st.setdefault("render_psos", {})
    if cache_key in psos:
        return psos[cache_key]

    pipe = render.get("pipeline") or {}
    colors = pipe.get("color_attachments") or []
    depth_fmt = int(pipe.get("depth_attachment_pixel_format") or 0)
    stencil_fmt = int(pipe.get("stencil_attachment_pixel_format") or 0)
    samples = max(1, int(pipe.get("raster_sample_count") or 1))

    if is_mesh:
        desc = Metal.MTLMeshRenderPipelineDescriptor.new()
        ofn = _load_stage_fn(st, render.get("object_function"))
        mfn = _load_stage_fn(st, render.get("mesh_function"))
        ffn = _load_stage_fn(st, render.get("fragment_function"))
        if ofn is not None:
            desc.setObjectFunction_(ofn)
        if mfn is not None:
            desc.setMeshFunction_(mfn)
        if ffn is not None:
            desc.setFragmentFunction_(ffn)
        if pipe.get("payload_memory_length"):
            desc.setPayloadMemoryLength_(int(pipe["payload_memory_length"]))
        if pipe.get("max_total_threads_per_object_threadgroup"):
            desc.setMaxTotalThreadsPerObjectThreadgroup_(int(pipe["max_total_threads_per_object_threadgroup"]))
        if pipe.get("max_total_threads_per_mesh_threadgroup"):
            desc.setMaxTotalThreadsPerMeshThreadgroup_(int(pipe["max_total_threads_per_mesh_threadgroup"]))
        desc.setRasterSampleCount_(samples)
        for ca in colors:
            idx = int(ca["index"])
            desc.colorAttachments().objectAtIndexedSubscript_(idx).setPixelFormat_(int(ca["pixel_format"]))
        if depth_fmt:
            desc.setDepthAttachmentPixelFormat_(depth_fmt)
        if stencil_fmt:
            desc.setStencilAttachmentPixelFormat_(stencil_fmt)
        pso, err = dev.newRenderPipelineStateWithMeshDescriptor_options_reflection_error_(desc, 0, None, None)
    else:
        desc = Metal.MTLRenderPipelineDescriptor.new()
        vfn = _load_stage_fn(st, render.get("vertex_function"))
        ffn = _load_stage_fn(st, render.get("fragment_function"))
        if vfn is not None:
            desc.setVertexFunction_(vfn)
        if ffn is not None:
            desc.setFragmentFunction_(ffn)
        vd = _build_vertex_descriptor(Metal, render.get("vertex_descriptor"))
        if vd is not None:
            desc.setVertexDescriptor_(vd)
        desc.setRasterSampleCount_(samples)
        if pipe.get("rasterization_enabled") is not None:
            desc.setRasterizationEnabled_(bool(pipe["rasterization_enabled"]))
        if pipe.get("input_primitive_topology"):
            desc.setInputPrimitiveTopology_(int(pipe["input_primitive_topology"]))
        for ca in colors:
            idx = int(ca["index"])
            desc.colorAttachments().objectAtIndexedSubscript_(idx).setPixelFormat_(int(ca["pixel_format"]))
        if depth_fmt:
            desc.setDepthAttachmentPixelFormat_(depth_fmt)
        if stencil_fmt:
            desc.setStencilAttachmentPixelFormat_(stencil_fmt)
        pso, err = dev.newRenderPipelineStateWithDescriptor_error_(desc, None)

    if pso is None:
        raise RuntimeError(f"render pipeline creation failed: {err}")
    psos[cache_key] = pso
    return pso


def _make_rt_texture(Metal, dev, pixel_format: int, width: int, height: int, samples: int):
    td = Metal.MTLTextureDescriptor.texture2DDescriptorWithPixelFormat_width_height_mipmapped_(
        pixel_format, width, height, False)
    if samples > 1:
        td.setTextureType_(Metal.MTLTextureType2DMultisample)
        td.setSampleCount_(samples)
    td.setUsage_(Metal.MTLTextureUsageRenderTarget)
    td.setStorageMode_(Metal.MTLStorageModePrivate)
    tex = dev.newTextureWithDescriptor_(td)
    if tex is None:
        raise RuntimeError(f"cannot allocate offscreen render target ({width}x{height}, fmt={pixel_format})")
    return tex


def _build_render_pass(Metal, dev, render: dict) -> tuple[object, list, int, int]:
    """Build an offscreen `MTLRenderPassDescriptor` matching the recorded pixel formats & size."""
    rpass = render.get("pass") or {}
    pipe = render.get("pipeline") or {}
    w = max(1, min(_MAX_RT_DIM, int(rpass.get("width") or 64)))
    h = max(1, min(_MAX_RT_DIM, int(rpass.get("height") or 64)))
    samples = max(1, int(pipe.get("raster_sample_count") or 1))
    rpd = Metal.MTLRenderPassDescriptor.renderPassDescriptor()
    keep: list = []

    pass_colors = {int(c["index"]): c for c in (rpass.get("color_attachments") or ()) if isinstance(c, dict)}
    pipe_colors = {int(c["index"]): c for c in (pipe.get("color_attachments") or ()) if isinstance(c, dict)}
    all_color_indices = sorted(set(pass_colors) | set(pipe_colors))
    for idx in all_color_indices:
        spec = pass_colors.get(idx) or pipe_colors[idx]
        pfmt = int((pipe_colors.get(idx) or spec).get("pixel_format") or 0)
        if not pfmt:
            continue
        cw = max(1, min(_MAX_RT_DIM, int(spec.get("width") or w)))
        ch = max(1, min(_MAX_RT_DIM, int(spec.get("height") or h)))
        csamp = max(1, int(spec.get("sample_count") or samples))
        tex = _make_rt_texture(Metal, dev, pfmt, cw, ch, csamp)
        keep.append(tex)
        att = rpd.colorAttachments().objectAtIndexedSubscript_(idx)
        att.setTexture_(tex)
        att.setLoadAction_(Metal.MTLLoadActionClear)
        att.setStoreAction_(Metal.MTLStoreActionDontCare)

    depth_fmt = int(pipe.get("depth_attachment_pixel_format") or 0)
    if not depth_fmt and isinstance(rpass.get("depth_attachment"), dict):
        depth_fmt = int(rpass["depth_attachment"].get("pixel_format") or 0)
    stencil_fmt = int(pipe.get("stencil_attachment_pixel_format") or 0)
    if not stencil_fmt and isinstance(rpass.get("stencil_attachment"), dict):
        stencil_fmt = int(rpass["stencil_attachment"].get("pixel_format") or 0)

    depth_tex = None
    if depth_fmt:
        dspec = rpass.get("depth_attachment") if isinstance(rpass.get("depth_attachment"), dict) else {}
        dw = max(1, min(_MAX_RT_DIM, int(dspec.get("width") or w)))
        dh = max(1, min(_MAX_RT_DIM, int(dspec.get("height") or h)))
        dsamp = max(1, int(dspec.get("sample_count") or samples))
        depth_tex = _make_rt_texture(Metal, dev, depth_fmt, dw, dh, dsamp)
        keep.append(depth_tex)
        rpd.depthAttachment().setTexture_(depth_tex)
        rpd.depthAttachment().setLoadAction_(Metal.MTLLoadActionClear)
        rpd.depthAttachment().setStoreAction_(Metal.MTLStoreActionDontCare)

    if stencil_fmt:
        if depth_tex is not None and (stencil_fmt == depth_fmt or depth_fmt in _COMBINED_DS_FORMATS):
            stex = depth_tex
        else:
            sspec = rpass.get("stencil_attachment") if isinstance(rpass.get("stencil_attachment"), dict) else {}
            sw = max(1, min(_MAX_RT_DIM, int(sspec.get("width") or w)))
            sh = max(1, min(_MAX_RT_DIM, int(sspec.get("height") or h)))
            ssamp = max(1, int(sspec.get("sample_count") or samples))
            stex = _make_rt_texture(Metal, dev, stencil_fmt, sw, sh, ssamp)
            keep.append(stex)
        rpd.stencilAttachment().setTexture_(stex)
        rpd.stencilAttachment().setLoadAction_(Metal.MTLLoadActionClear)
        rpd.stencilAttachment().setStoreAction_(Metal.MTLStoreActionDontCare)

    if not keep:
        if hasattr(rpd, "setRenderTargetWidth_"):
            rpd.setRenderTargetWidth_(w)
        if hasattr(rpd, "setRenderTargetHeight_"):
            rpd.setRenderTargetHeight_(h)
        if hasattr(rpd, "setDefaultRasterSampleCount_"):
            rpd.setDefaultRasterSampleCount_(samples)
    return rpd, keep, w, h


def execute_render(st: dict, d: Dispatch, inputs: dict | None, timeout_s: float):
    """Execute one recorded render draw on the Metal GPU and return a `GpuResult`."""
    from airlean.gpu import runner
    from airlean.gpu.runner import GpuResult

    render = (d.extra or {}).get("render")
    if not isinstance(render, dict):
        return GpuResult(status="error", error="missing render draw metadata")

    Metal, dev = st["Metal"], st["dev"]
    try:
        pso = _build_render_pso(st, render)
        rpd, keep_tex, rt_w, rt_h = _build_render_pass(Metal, dev, render)
    except Exception as e:  # noqa: BLE001
        return GpuResult(status="error", error=str(e))

    # Group all stage buffers + index buffer by `buffer_id` to preserve cross-stage aliasing.
    # Each entry: (stage_tag, binding_dict)
    stage_entries: list[tuple[str, dict]] = []
    for sk in _STAGE_BUF_KEYS:
        for b in render.get(sk) or ():
            if isinstance(b, dict):
                stage_entries.append((sk, b))
    ib_dict = render.get("index_buffer")
    if isinstance(ib_dict, dict):
        stage_entries.append(("index_buffer", ib_dict))

    groups: dict[str, list[tuple[str, dict]]] = {}
    for pos, (sk, b) in enumerate(stage_entries):
        key = str(b.get("buffer_id") or "") or f"__r{sk}_{b.get('index', pos)}_{pos}"
        groups.setdefault(key, []).append((sk, b))

    mtlbufs: dict[str, tuple[object, memoryview]] = {}
    key_of_entry: dict[int, str] = {}
    try:
        for key, items in groups.items():
            size = 16
            for _sk, b in items:
                off = int(b.get("offset") or 0)
                length = int(b.get("length") or 0)
                alloc_len = int(b.get("alloc_length") or 0)
                size = max(size, off + length, alloc_len)
            buf = dev.newBufferWithLength_options_(size, Metal.MTLResourceStorageModeShared)
            if buf is None:
                return GpuResult(status="error", error=f"cannot allocate render buffer of {size} bytes")
            mv = buf.contents().as_buffer(size)
            runner._zero_buffer(mv, size)
            # Pre-offset bytes first, then recorded snapshots, then caller overrides.
            for _sk, b in items:
                off = int(b.get("offset") or 0)
                pre = _decode_bytes(b.get("data_before"))
                if pre and off > 0:
                    n = min(len(pre), off, size)
                    mv[0:n] = pre[:n]
            for _sk, b in items:
                off = int(b.get("offset") or 0)
                raw = _decode_bytes(b.get("data"))
                if raw:
                    n = min(len(raw), size - off)
                    if n > 0:
                        mv[off:off + n] = raw[:n]
            if inputs:
                for _sk, b in items:
                    off = int(b.get("offset") or 0)
                    bid = str(b.get("buffer_id") or "")
                    idx = int(b.get("index", -1))
                    src = inputs.get(bid) if bid else None
                    if src is None and idx >= 0 and _sk in ("vertex_buffers", "mesh_buffers"):
                        src = inputs.get(idx)
                    if src is not None:
                        raw_src = src.get() if isinstance(src, LazyBytes) else bytes(src)
                        n = min(len(raw_src), size - off)
                        if n > 0:
                            mv[off:off + n] = raw_src[:n]
            mtlbufs[key] = (buf, mv)
            for _sk, b in items:
                key_of_entry[id(b)] = key

        cb_desc = Metal.MTLCommandBufferDescriptor.new()
        cb_desc.setErrorOptions_(Metal.MTLCommandBufferErrorOptionEncoderExecutionStatus)
        cb = runner._queue(st).commandBufferWithDescriptor_(cb_desc)
        enc = cb.renderCommandEncoderWithDescriptor_(rpd)
        enc.setRenderPipelineState_(pso)

        vp = render.get("viewport")
        if isinstance(vp, dict):
            enc.setViewport_(Metal.MTLViewport(
                originX=float(vp.get("originX", 0.0)),
                originY=float(vp.get("originY", 0.0)),
                width=float(vp.get("width", rt_w)),
                height=float(vp.get("height", rt_h)),
                znear=float(vp.get("znear", 0.0)),
                zfar=float(vp.get("zfar", 1.0)),
            ))
        if render.get("cull_mode") is not None:
            enc.setCullMode_(int(render["cull_mode"]))
        if render.get("front_facing_winding") is not None:
            enc.setFrontFacingWinding_(int(render["front_facing_winding"]))

        # Bind vertex / fragment / object / mesh buffers and inline bytes.
        for b in render.get("vertex_buffers") or ():
            if not isinstance(b, dict):
                continue
            buf = mtlbufs[key_of_entry[id(b)]][0]
            off, idx = int(b.get("offset") or 0), int(b["index"])
            stride = b.get("attribute_stride")
            if stride is not None and hasattr(enc, "setVertexBuffer_offset_attributeStride_atIndex_"):
                enc.setVertexBuffer_offset_attributeStride_atIndex_(buf, off, int(stride), idx)
            else:
                enc.setVertexBuffer_offset_atIndex_(buf, off, idx)
        for ba in render.get("vertex_bytes") or ():
            if not isinstance(ba, dict):
                continue
            raw = _decode_bytes(ba.get("data")) or b""
            idx = int(ba["index"])
            stride = ba.get("attribute_stride")
            if stride is not None and hasattr(enc, "setVertexBytes_length_attributeStride_atIndex_"):
                enc.setVertexBytes_length_attributeStride_atIndex_(raw, len(raw), int(stride), idx)
            else:
                enc.setVertexBytes_length_atIndex_(raw, len(raw), idx)

        for b in render.get("fragment_buffers") or ():
            if not isinstance(b, dict):
                continue
            buf = mtlbufs[key_of_entry[id(b)]][0]
            enc.setFragmentBuffer_offset_atIndex_(buf, int(b.get("offset") or 0), int(b["index"]))
        for ba in render.get("fragment_bytes") or ():
            if not isinstance(ba, dict):
                continue
            raw = _decode_bytes(ba.get("data")) or b""
            enc.setFragmentBytes_length_atIndex_(raw, len(raw), int(ba["index"]))

        for b in render.get("object_buffers") or ():
            if not isinstance(b, dict):
                continue
            buf = mtlbufs[key_of_entry[id(b)]][0]
            enc.setObjectBuffer_offset_atIndex_(buf, int(b.get("offset") or 0), int(b["index"]))
        for ba in render.get("object_bytes") or ():
            if not isinstance(ba, dict):
                continue
            raw = _decode_bytes(ba.get("data")) or b""
            enc.setObjectBytes_length_atIndex_(raw, len(raw), int(ba["index"]))

        for b in render.get("mesh_buffers") or ():
            if not isinstance(b, dict):
                continue
            buf = mtlbufs[key_of_entry[id(b)]][0]
            enc.setMeshBuffer_offset_atIndex_(buf, int(b.get("offset") or 0), int(b["index"]))
        for ba in render.get("mesh_bytes") or ():
            if not isinstance(ba, dict):
                continue
            raw = _decode_bytes(ba.get("data")) or b""
            enc.setMeshBytes_length_atIndex_(raw, len(raw), int(ba["index"]))

        draw_kind = render.get("draw_kind")
        ptype = int(render.get("primitive_type") or 0)
        vstart = int(render.get("vertex_start") or 0)
        vcount = int(render.get("vertex_count") or 0)
        raw_ic = render.get("instance_count")
        icount = 1 if raw_ic is None else int(raw_ic)
        bvert = int(render.get("base_vertex") or 0)
        binst = int(render.get("base_instance") or 0)

        if draw_kind in ("primitives", "indexed"):
            if icount < 0:
                enc.endEncoding()
                return GpuResult(status="error", error=f"invalid render instance_count {icount}")
            if icount == 0:
                enc.endEncoding()
                return GpuResult(status="ok")

        if draw_kind == "primitives":
            if binst != 0 and hasattr(
                enc, "drawPrimitives_vertexStart_vertexCount_instanceCount_baseInstance_"
            ):
                enc.drawPrimitives_vertexStart_vertexCount_instanceCount_baseInstance_(
                    ptype, vstart, vcount, icount, binst)
            elif icount != 1:
                enc.drawPrimitives_vertexStart_vertexCount_instanceCount_(ptype, vstart, vcount, icount)
            else:
                enc.drawPrimitives_vertexStart_vertexCount_(ptype, vstart, vcount)
        elif draw_kind == "indexed":
            if not isinstance(ib_dict, dict):
                enc.endEncoding()
                return GpuResult(status="error", error="indexed draw missing index_buffer")
            ibuf = mtlbufs[key_of_entry[id(ib_dict)]][0]
            ioff = int(ib_dict.get("offset") or 0)
            idx_count = int(render.get("index_count") or 0)
            idx_type = int(render.get("index_type") or 0)
            if (bvert != 0 or binst != 0) and hasattr(
                enc,
                "drawIndexedPrimitives_indexCount_indexType_indexBuffer_indexBufferOffset_instanceCount_baseVertex_baseInstance_",
            ):
                enc.drawIndexedPrimitives_indexCount_indexType_indexBuffer_indexBufferOffset_instanceCount_baseVertex_baseInstance_(
                    ptype, idx_count, idx_type, ibuf, ioff, icount, bvert, binst)
            elif icount != 1:
                enc.drawIndexedPrimitives_indexCount_indexType_indexBuffer_indexBufferOffset_instanceCount_(
                    ptype, idx_count, idx_type, ibuf, ioff, icount)
            else:
                enc.drawIndexedPrimitives_indexCount_indexType_indexBuffer_indexBufferOffset_(
                    ptype, idx_count, idx_type, ibuf, ioff)
        elif draw_kind in ("mesh_threadgroups", "mesh_threads"):
            mg = Metal.MTLSizeMake(*[int(x) for x in (render.get("mesh_grid") or [1, 1, 1])])
            ot = Metal.MTLSizeMake(*[int(x) for x in (render.get("object_tpt") or [1, 1, 1])])
            mt = Metal.MTLSizeMake(*[int(x) for x in (render.get("mesh_tpt") or [1, 1, 1])])
            if draw_kind == "mesh_threadgroups":
                enc.drawMeshThreadgroups_threadsPerObjectThreadgroup_threadsPerMeshThreadgroup_(mg, ot, mt)
            else:
                enc.drawMeshThreads_threadsPerObjectThreadgroup_threadsPerMeshThreadgroup_(mg, ot, mt)
        else:
            enc.endEncoding()
            return GpuResult(status="error", error=f"unsupported render draw_kind {draw_kind!r}")

        enc.endEncoding()
        if not runner._wait_completed(cb, Metal, timeout_s):
            runner._reset_queue(st)
            return GpuResult(status="timeout", error=f"render command buffer not complete after {timeout_s}s")

        msgs = []
        logs = cb.logs()
        if logs is not None:
            for lg in logs:
                msgs.append(str(lg))
        err = cb.error()
        errtxt = ""
        if err is not None:
            errtxt = str(err.localizedDescription())
            ui = err.userInfo() or {}
            for info in ui.get(Metal.MTLCommandBufferEncoderInfoErrorKey, None) or []:
                errtxt += f" [encoder {info.label()} state={info.errorState()}]"
        gpu_t = max(0.0, float(cb.GPUEndTime() - cb.GPUStartTime()))
        if msgs:
            status = "validation"
        elif cb.status() == Metal.MTLCommandBufferStatusError or err is not None:
            status = "error"
            low = errtxt.lower()
            if "timeout" in low or "timed out" in low:
                status = "timeout"
                runner._reset_queue(st)
            elif runner._is_validation_error(low):
                status = "validation"
        else:
            status = "ok"
        # Read back primary stage buffer outputs (vertex or mesh).
        out: dict[int, bytes] = {}
        prim_key = "mesh_buffers" if render.get("draw_kind") in ("mesh_threadgroups", "mesh_threads") else "vertex_buffers"
        for b in render.get(prim_key) or ():
            if not isinstance(b, dict):
                continue
            idx = int(b.get("index", -1))
            if idx < 0:
                continue
            off = int(b.get("offset") or 0)
            length = int(b.get("length") or 0)
            mv = mtlbufs[key_of_entry[id(b)]][1]
            out[idx] = bytes(mv[off:off + length])
        # Keep offscreen textures alive until GPU execution finishes.
        _ = keep_tex
        return GpuResult(buffers_out=out, status=status, error=errtxt, validation_messages=msgs, gpu_time_s=gpu_t)
    except Exception as e:  # noqa: BLE001
        return GpuResult(status="error", error=str(e))
