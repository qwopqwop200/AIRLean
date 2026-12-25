"""Portable, redacted recording archives (`airlean rec pack` / `airlean rec unpack`).

Bundles referenced non-system `.metallib` files under `libs/`, delegates deterministic redaction
to compiled Lean 4 (`airlean-bin reccmd` `rec_redact`), prunes unreferenced `.blobs`, and safely
extracts archives with bomb limits.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import tarfile
import tempfile
import zlib
from contextlib import contextmanager, nullcontext
from pathlib import Path
from typing import Any

from airlean.errors import ToolError, UsageError
from airlean.lean import corecmd
from airlean.record import reader as _rdr

PACK_SCHEMA, PACK_SCHEMA_VERSION = "airlean-rec-pack", 1
MAX_UNPACK_MEMBERS, MAX_UNPACK_MEMBER_BYTES = 10_000, 2 << 30
MAX_UNPACK_TOTAL_BYTES, MAX_UNPACK_LINE_BYTES = 4 << 30, 128 << 20
_BLOB_REF_KEYS = ("blob", "blob_before", "source_blob", "dag_blob", "linked_blob")
_WEIGHT_KEYS = ("data", "data_before", "data_b64", "blob", "blob_before")
_MARK_PREFIXES = (
    "airlean:at ", "airlean:at:", "airlean:kernel ", "airlean:kernel:", "airlean:kcall ", "airlean:opdiff ",
)
_SAFE_NAME, _REDACT_CHUNK_BYTES = re.compile(r"[^A-Za-z0-9._-]+"), 1 << 20
_safe_basename = lambda p: _SAFE_NAME.sub("_", os.path.basename(p) or "file")
_redact_path_str = lambda v: v if (not v or v.startswith(("libs/", "/System/"))) else f"<redacted>/{_safe_basename(v)}"


def _scan_blob_refs(obj: Any, out: set[bytes], linked_out: set[bytes]) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k not in _BLOB_REF_KEYS:
                _scan_blob_refs(v, out, linked_out)
            elif isinstance(s := v.get("id") if isinstance(v, dict) else v, str) and len(s) == 32:
                try:
                    out.add(bid := bytes.fromhex(s))
                    if k == "linked_blob":
                        linked_out.add(bid)
                except ValueError:
                    pass
    elif isinstance(obj, list):
        [_scan_blob_refs(item, out, linked_out) for item in obj]


def _iter_json_lines(path: Path, *, cap: int | None = None, prefix: str = "", require_dict: bool = False):
    with path.open("rb") as fh:
        for lineno in range(1, 1 << 62):
            if not (raw := fh.readline(cap + 1) if cap is not None else fh.readline()):
                break
            if cap is not None and len(raw) > cap:
                raise ToolError(f"{prefix}{path.name}:{lineno} exceeds line cap of {cap} bytes")
            if not (s := raw.decode("utf-8", errors="replace").strip()):
                continue
            try:
                obj = json.loads(s)
            except ValueError as exc:
                w = f"{prefix}{path.name}:{lineno} is not valid JSON" if prefix else f"{path}:{lineno}: invalid JSON"
                raise ToolError(f"{w}: {exc}") from exc
            if require_dict and not isinstance(obj, dict):
                raise ToolError(f"{prefix}{path.name}:{lineno} must be a JSON object, got {type(obj).__name__}")
            yield lineno, obj


@contextmanager
def _atomic_write(target: Path):
    fd, name = tempfile.mkstemp(dir=str(target.parent), prefix=f".{target.name}.", suffix=".tmp")
    os.close(fd)
    tmp = Path(name)
    try:
        yield tmp
        os.replace(tmp, target)
    except BaseException:
        tmp.unlink(missing_ok=True)
        raise


def _prune_blobs(src: Path, dst: Path, initial_keep: set[bytes], linked_ids: set[bytes]) -> int:
    """Stream only records reachable from `initial_keep` (expanding manifests and linked specs)."""
    st = _rdr.Store((str(src), _rdr._stamp(src)), [])
    rec_sz, max_b = _rdr._RECORD.size, st.max_record_bytes
    try:
        def _decode(bid: bytes) -> tuple[int, bytes] | None:
            if (rec := st.index.get(bid)) is None:
                return None
            at, n, sn, kind, codec = rec
            if n > max_b:
                raise ToolError(f"{src}: blob {bid.hex()} uncompressed size {n} exceeds cap of {max_b}")
            if len(raw := st._read_bytes(at, sn)) != sn:
                raise ToolError(f"{src}: truncated blob {bid.hex()} at offset {at - rec_sz}")
            try:
                raw = (zlib.decompressobj().decompress(raw, n + 1) if codec == 1 else
                       _rdr._unshuffle4(zlib.decompressobj().decompress(raw, n + 1)) if codec == 2 else
                       _rdr._decompress_lz4_raw(raw, n) if codec == 3 else raw)
            except zlib.error as exc:
                raise ToolError(f"{src}: corrupt compressed blob {bid.hex()}: {exc}") from exc
            if len(raw) != n:
                raise ToolError(f"{src}: blob {bid.hex()} decoded to {len(raw)} bytes, expected {n}")
            return kind, raw

        def _reassemble(bid: bytes, d: int, vis: set, bud: list, tot: list) -> bytes | None:
            if d > _rdr.MAX_MANIFEST_DEPTH:
                raise ToolError(f"{src}: manifest depth exceeds {_rdr.MAX_MANIFEST_DEPTH}")
            if bid in vis:
                raise ToolError(f"{src}: cyclic blob manifest {bid.hex()}")
            bud[0] += 1
            if bud[0] > _rdr.MAX_MANIFEST_NODES:
                raise ToolError(f"{src}: manifest traversal exceeds {_rdr.MAX_MANIFEST_NODES} nodes")
            if (dec := _decode(bid)) is None:
                return None
            kind, raw = dec
            if kind == 0:
                tot[0] += len(raw)
                if tot[0] > max_b:
                    raise ToolError(f"{src}: reassembled blob {bid.hex()} size {tot[0]} exceeds cap of {max_b}")
                return raw
            if len(raw) % 16 != 0:
                return None
            vis.add(bid)
            try:
                parts = []
                for cid in (raw[i:i + 16] for i in range(0, len(raw), 16)):
                    if cid not in keep:
                        work.append(cid)
                    if (part := _reassemble(cid, d + 1, vis, bud, tot)) is None:
                        return None
                    parts.append(part)
                return b"".join(parts)
            finally:
                vis.discard(bid)

        keep, work = set(), list(initial_keep)
        while work:
            if (bid := work.pop()) in keep or bid not in st.index:
                continue
            keep.add(bid)
            if st.index[bid][3] == 1 and (dec := _decode(bid)) is not None:
                r = dec[1]
                work.extend(r[i:i + 16] for i in range(0, len(r) - len(r) % 16, 16) if r[i:i + 16] not in keep)
            if bid in linked_ids and (payload := _reassemble(bid, 0, set(), [0], [0])) is not None:
                try:
                    er, el = set(), set()
                    _scan_blob_refs(json.loads(payload.decode("utf-8")), er, el)
                    linked_ids.update(el)
                    work.extend(er - keep)
                except (ValueError, UnicodeDecodeError):
                    pass
        if keep:
            with dst.open("wb") as out_fh:
                for at, bid in sorted((st.index[b][0], b) for b in keep):
                    rem = rec_sz + st.index[bid][2]
                    for off in range(0, rem, 1 << 20):
                        out_fh.write(st._read_bytes(at - rec_sz + off, min(1 << 20, rem - off)))
        return len(keep)
    finally:
        st.close()


def _bundle_library(raw_path: str, rec_parent: Path, libs_dir: Path, bundled: dict) -> str:
    if not raw_path or raw_path.startswith("/System/"):
        return raw_path
    if raw_path in bundled:
        return bundled[raw_path][0]
    if not (src := Path(raw_path) if Path(raw_path).is_absolute() else rec_parent / raw_path).is_file():
        return _redact_path_str(raw_path)
    sha, size = _rdr.file_sha256(src), src.stat().st_size
    safe = f"{sha[:16]}-{_safe_basename(raw_path)}"
    safe = safe if safe.endswith(".metallib") else f"{safe}.metallib"
    libs_dir.mkdir(parents=True, exist_ok=True)
    if not (dst := libs_dir / safe).exists():
        shutil.copy2(src, dst)
    bundled[raw_path] = (rel := f"libs/{safe}", size, sha)
    return rel


def _redact_mark_label(label: str) -> str:
    """Redact host paths embedded inside structured recorder marks (`airlean:at `, etc.)."""
    for pfx in _MARK_PREFIXES:
        if label.startswith(pfx):
            try:
                obj = json.loads(label[len(pfx):])
            except ValueError:
                break
            if isinstance(obj, dict):
                if isinstance(at := obj.get("at"), str):
                    p, sep, ln = at.rpartition(":")
                    obj["at"] = f"{_safe_basename(p)}:{ln}" if sep and ln.isdigit() else _safe_basename(at)
                obj.update({k: _safe_basename(v) for k in ("file", "bundle", "python")
                            if isinstance(v := obj.get(k), str)})
                return pfx + json.dumps(obj, separators=(",", ":"))
    return str(corecmd.ask("reccmd", "rec_redact", text=label)["redacted_text"])


def _map_lib_entries(entries: list[Any], fn) -> list[Any]:
    return [
        fn(x) if isinstance(x, str) else
        ({**x, **{k: fn(x[k]) for k in ("path", "library_path") if isinstance(x.get(k), str) and x[k]},
          **({"compile_options": {**co, "libraries": _map_lib_entries(co["libraries"], fn)}}
             if isinstance(co := x.get("compile_options"), dict) and isinstance(co.get("libraries"), list) else {})}
         if isinstance(x, dict) else x)
        for x in entries
    ]


def _map_library_paths(obj: dict[str, Any], fn, *, is_meta: bool) -> dict[str, Any]:
    out = dict(obj)
    if is_meta:
        ph = out.get("phase")
        for expect, key, is_list in (("library", "path", False), ("build-failed", "library_path", False),
                                     ("start", "preloaded_libraries", True)):
            if ph == expect and isinstance(out.get(key), list if is_list else str):
                out[key] = _map_lib_entries(out[key], fn) if is_list else fn(out[key])
        return out
    if isinstance(out.get("library_path"), str) and out["library_path"]:
        out["library_path"] = fn(out["library_path"])
    for lk in ("linked_libraries", "linked_functions", "preloaded_libraries"):
        if isinstance(out.get(lk), list):
            out[lk] = _map_lib_entries(out[lk], fn)
    if isinstance(co := out.get("compile_options"), dict) and isinstance(co.get("libraries"), list):
        out["compile_options"] = {**co, "libraries": _map_lib_entries(co["libraries"], fn)}
    return out


def _payload_size(obj: dict[str, Any], blob_size=None) -> int:
    sizes = [v for k in ("length", "len") if type(v := obj.get(k)) is int and v > 0]
    sizes += [max(0, len(v) * 3 // 4 - v[-2:].count("="))
              for k in ("data", "data_before", "data_b64") if isinstance(v := obj.get(k), str) and v]
    for k in ("blob", "blob_before"):
        if isinstance(bv := obj.get(k), dict):
            if type(bv.get("len")) is int and bv["len"] > 0:
                sizes.append(bv["len"])
            if blob_size and isinstance(bv.get("id"), str) and (sz := blob_size(bv["id"])) is not None:
                sizes.append(sz)
        elif isinstance(bv, str) and blob_size and (sz := blob_size(bv)) is not None:
            sizes.append(sz)
    return max(sizes, default=0)


def _strip_weight(obj: dict, min_b: int, blob_size=None, extra: int = 0, force: bool = False) -> None:
    if any(k in obj for k in _WEIGHT_KEYS) and (force or max(_payload_size(obj, blob_size), extra) >= min_b):
        for k in _WEIGHT_KEYS:
            obj.pop(k, None)
        obj["data_valid"] = False


def _redact_jsonl_file(src: Path, dst: Path, transform, *, redact_weights: bool = False, min_bytes: int = 65536) -> int:
    cfg = {"redact_paths": True, "redact_usernames": True, "redact_hostnames": True, "redact_env_vars": True,
           "redact_payloads": bool(redact_weights), "payload_min_bytes": int(min_bytes)}
    count, chunk, nbytes = 0, [], 0
    def _flush(fout):
        fout.write(corecmd.ask("reccmd", "rec_redact", jsonl="\n".join(chunk), config=cfg)["redacted_jsonl"] + "\n")
    with dst.open("w", encoding="utf-8") as fout:
        for lineno, obj in _iter_json_lines(src):
            ln = json.dumps(transform(lineno, obj), separators=(",", ":"))
            count += 1
            if chunk and (nbytes + len(ln) > _REDACT_CHUNK_BYTES or len(chunk) >= 256):
                _flush(fout)
                chunk, nbytes = [], 0
            chunk.append(ln)
            nbytes += len(ln) + 1
        if chunk:
            _flush(fout)
    return count


def _safe_resolve_under(p: Path, root: Path, msg: str) -> Path:
    try:
        rp = p.resolve(strict=False)
    except (OSError, ValueError, RuntimeError) as exc:
        raise ToolError(f"{msg}: {exc}") from None
    if not rp.is_relative_to(root):
        raise ToolError(f"{msg}: refusing path outside {root}")
    return rp


def pack_recording(
    rec_path: str | Path, out_path: str | Path, *, redact_weights: bool = False, weight_min_bytes: int = 65536,
) -> dict[str, Any]:
    """Pack recording `rec_path` into a portable, redacted `.tar.gz` archive at `out_path`."""
    if not (rec := Path(rec_path).resolve()).is_file():
        raise UsageError(f"no recording at {rec_path}")
    (out_archive := Path(out_path)).parent.mkdir(parents=True, exist_ok=True)
    rec_parent, bundled = rec.parent, {}
    with tempfile.TemporaryDirectory(prefix="airlean-pack-") as tmp:
        stage, libs_dir = Path(tmp) / "pack", Path(tmp) / "pack" / "libs"
        libs_dir.mkdir(parents=True)
        bundle = lambda p: _bundle_library(p, rec_parent, libs_dir, bundled)
        meta_src, shared_blobs = Path(f"{rec}.meta.jsonl"), [None]

        def _prep_meta(lineno: int, obj: Any) -> Any:
            if not isinstance(obj, dict):
                return obj
            ph = obj.get("phase")
            if ph == "start" and isinstance(bp := obj.pop("blobs_path", None), str) and bp and not shared_blobs[0]:
                cand = Path(bp) if Path(bp).is_absolute() else rec_parent / bp
                shared_blobs[0] = _safe_resolve_under(cand, rec_parent, f"{meta_src}:{lineno}: blobs_path {bp!r}")
            obj = _map_library_paths(obj, bundle, is_meta=True)
            if ph == "library" and isinstance(obj.get("path"), str):
                if hit := next(((sz, sha) for r, sz, sha in bundled.values() if r == obj["path"]), None):
                    obj["size"], obj["sha256"] = hit
            elif ph == "mark" and isinstance(obj.get("label"), str):
                obj["label"] = _redact_mark_label(obj["label"])
            elif ph == "note":
                if isinstance(obj.get("child"), str):
                    obj["child"] = _redact_path_str(obj["child"])
                if isinstance(obj.get("cmd"), str):
                    obj.pop("cmd_len", None)
            return obj

        if meta_src.is_file():
            _redact_jsonl_file(meta_src, stage / "recording.jsonl.meta.jsonl", _prep_meta)
        local_blobs = Path(f"{rec}.blobs")
        blobs_src, using_shared = (
            (_safe_resolve_under(local_blobs, rec_parent, f"{local_blobs}: invalid blobs file"), False)
            if local_blobs.is_file() else
            (shared_blobs[0], True) if shared_blobs[0] is not None and shared_blobs[0].is_file() else (None, False)
        )
        blob_store, blob_sizes, binding_lengths = None, {}, {}
        if redact_weights and blobs_src is not None:
            try:
                blob_store = _rdr.Store((str(blobs_src), _rdr._stamp(blobs_src)), [])
            except (OSError, ToolError):
                pass

        def _blob_size(hex_id: str) -> int | None:
            if blob_store is None or not (isinstance(hex_id, str) and len(hex_id) == 32):
                return None
            if hex_id not in blob_sizes:
                try:
                    blob_sizes[hex_id] = blob_store.size(bytes.fromhex(hex_id))
                except (ToolError, ValueError, OSError):
                    blob_sizes[hex_id] = None
            return blob_sizes[hex_id]

        def _prep_disp(_no: int, obj: Any) -> Any:
            if not isinstance(obj, dict):
                return obj
            obj = _map_library_paths(obj, bundle, is_meta=False)
            if redact_weights:
                k3 = (obj.get("pid", 0), obj.get("epoch", 0), obj.get("seq"))
                if all(type(x) is int for x in k3):
                    for b in obj.get("buffers") if isinstance(obj.get("buffers"), list) else ():
                        if isinstance(b, dict) and type(b.get("index")) is int:
                            binding_lengths[(*k3, b["index"])] = _payload_size(b, _blob_size)
                if isinstance(r := obj.get("render"), dict) and isinstance(r.get("index_buffer"), dict):
                    _strip_weight(ib := dict(r["index_buffer"]), weight_min_bytes, _blob_size)
                    obj["render"] = {**r, "index_buffer": ib}
                for lk in ("buffers", "resources"):
                    for i, b in enumerate(obj[lk] if isinstance(obj.get(lk), list) else ()):
                        if isinstance(b, dict) and (
                            "blob_before" in b or "data_b64" in b or isinstance(b.get("blob"), str)
                        ):
                            _strip_weight(nb := dict(b), weight_min_bytes, _blob_size)
                            obj[lk][i] = nb
            return obj

        try:
            n_disp = _redact_jsonl_file(
                rec, stage / "recording.jsonl", _prep_disp, redact_weights=redact_weights, min_bytes=weight_min_bytes,
            )
            for p in _rdr.files(rec):
                if p in (rec, meta_src) or not p.is_file() or (suf := p.name[len(rec.name):]) == ".blobs":
                    continue
                dst = stage / f"recording.jsonl{suf}"
                if suf not in (".gpu.jsonl", ".after.jsonl", ".events.jsonl"):
                    shutil.copy2(p, dst)
                    continue
                strip = redact_weights and suf in (".gpu.jsonl", ".after.jsonl")

                def _prep_side(_no: int, obj: Any, *, _strip=strip, _suf=suf) -> Any:
                    if _strip and isinstance(obj, dict) and any(k in obj for k in _WEIGHT_KEYS):
                        k4 = (obj.get("pid", 0), obj.get("epoch", 0), obj.get("seq"), obj.get("index"))
                        extra = (binding_lengths.get(k4, 0)
                                 if _suf == ".after.jsonl" and all(type(x) is int for x in k4) else 0)
                        force = (_suf == ".after.jsonl" and extra == 0 and _payload_size(obj, _blob_size) == 0
                                 and isinstance(obj.get("blob"), str) and _blob_size(obj["blob"]) is None)
                        _strip_weight(obj, weight_min_bytes, _blob_size, extra=extra, force=force)
                    return obj

                _redact_jsonl_file(p, dst, _prep_side)
        finally:
            if blob_store is not None:
                blob_store.close()

        if blobs_src is not None and blobs_src.is_file():
            blobs_dst = stage / "recording.jsonl.blobs"
            if redact_weights or using_shared:
                keep_ids, linked_ids = set(), set()
                for n in ("", ".gpu.jsonl", ".after.jsonl", ".meta.jsonl"):
                    if (sp := stage / f"recording.jsonl{n}").is_file():
                        [_scan_blob_refs(obj, keep_ids, linked_ids) for _, obj in _iter_json_lines(sp)]
                _prune_blobs(blobs_src, blobs_dst, keep_ids, linked_ids)
            else:
                shutil.copy2(blobs_src, blobs_dst)

        manifest = {
            "schema": PACK_SCHEMA, "schema_version": PACK_SCHEMA_VERSION, "recording": "recording.jsonl",
            "dispatches": n_disp, "redacted_weights": bool(redact_weights),
            "libraries": [{"path": r, "size": sz, "sha256": sha} for r, sz, sha in sorted(set(bundled.values()))],
            "weight_min_bytes": int(weight_min_bytes) if redact_weights else None,
        }
        (stage / "pack-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        with _atomic_write(out_archive) as tmp_arc, tarfile.open(tmp_arc, "w:gz") as tf:
            for item in sorted(stage.rglob("*")):
                info = tf.gettarinfo(str(item), arcname=item.relative_to(stage).as_posix())
                info.uid, info.gid, info.mtime, info.uname, info.gname = 0, 0, 0, "", ""
                with (item.open("rb") if item.is_file() else nullcontext()) as fh:
                    tf.addfile(info, fh)
    return {**manifest, "archive": str(out_archive), "archive_sha256": _rdr.file_sha256(out_archive)}


def unpack_recording(
    archive_path: str | Path, out_dir: str | Path, *,
    max_members: int = MAX_UNPACK_MEMBERS, max_member_bytes: int = MAX_UNPACK_MEMBER_BYTES,
    max_total_bytes: int = MAX_UNPACK_TOTAL_BYTES,
) -> Path:
    """Safely extract a packed recording archive into `out_dir` and return `recording.jsonl`."""
    if not (arc := Path(archive_path)).is_file():
        raise UsageError(f"archive not found: {archive_path}")
    (dst := Path(out_dir).resolve()).mkdir(parents=True, exist_ok=True)
    with tarfile.open(arc, "r:*") as tf:
        n_members = decl_total = total_written = 0
        while (m := tf.next()) is not None:
            if (n_members := n_members + 1) > max_members:
                raise ToolError(f"{archive_path}: archive has >{max_members} members, above cap of {max_members}")
            if m.issym() or m.islnk() or m.isdev() or m.isfifo():
                raise ToolError(f"{archive_path}: refusing special archive member {m.name!r}")
            if (target := (dst / m.name).resolve()) != dst and not target.is_relative_to(dst):
                raise ToolError(f"{archive_path}: refusing path traversal member {m.name!r}")
            if m.isdir():
                target.mkdir(parents=True, exist_ok=True)
            elif m.isfile():
                if m.size < 0 or m.size > max_member_bytes:
                    raise ToolError(f"{archive_path}: member {m.name!r} size {m.size} exceeds cap {max_member_bytes}")
                if (decl_total := decl_total + m.size) > max_total_bytes:
                    raise ToolError(f"{archive_path}: total extracted size {decl_total} exceeds cap {max_total_bytes}")
                target.parent.mkdir(parents=True, exist_ok=True)
                if (src_fh := tf.extractfile(m)) is None:
                    continue
                written = 0
                with src_fh, target.open("wb") as out_fh:
                    while chunk := src_fh.read(65536):
                        written, total_written = written + len(chunk), total_written + len(chunk)
                        if written > max_member_bytes or total_written > max_total_bytes:
                            out_fh.close()
                            target.unlink(missing_ok=True)
                            raise ToolError(f"{archive_path}: extracted bytes exceeded cap ({max_total_bytes})")
                        out_fh.write(chunk)
    if not (rec := dst / "recording.jsonl").is_file():
        raise ToolError(f"{archive_path}: archive has no recording.jsonl")
    libs_root = (dst / "libs").resolve()
    mat = lambda v: str(c) if v.startswith("libs/") and (c := (dst / v).resolve()).is_relative_to(libs_root) else v
    for path, is_meta in ((rec, False), (dst / "recording.jsonl.meta.jsonl", True)):
        if path.is_file():
            with _atomic_write(path) as tmp_path, tmp_path.open("w", encoding="utf-8") as fout:
                lines = _iter_json_lines(path, cap=MAX_UNPACK_LINE_BYTES, prefix=f"{archive_path}: ", require_dict=True)
                for _, obj in lines:
                    fout.write(json.dumps(_map_library_paths(obj, mat, is_meta=is_meta), separators=(",", ":")) + "\n")
    return rec
