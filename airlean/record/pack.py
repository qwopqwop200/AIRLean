"""Portable, redacted recording archives (`airlean rec pack` / `airlean rec unpack`).

Bundles referenced non-system `.metallib` files under `libs/`, rewrites paths to
recording-relative `libs/<sha256>-<name>`, redacts machine-local paths and commands
while keeping `env.gpu_family` / OS metadata so cross-GPU-family demotion still fires
under `airlean analyze --untrusted`, and optionally strips large buffer weights.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import tarfile
import tempfile
import zlib
from pathlib import Path
from typing import Any

from airlean.errors import ToolError, UsageError
from airlean.record.reader import (
    _RECORD,
    MAX_BLOB_RECORD_BYTES,
    MAX_MANIFEST_DEPTH,
    MAX_MANIFEST_NODES,
    Store,
    _decompress_lz4_raw,
    _stamp,
    _unshuffle4,
    file_sha256,
    files,
)

PACK_SCHEMA = "airlean-rec-pack"
PACK_SCHEMA_VERSION = 1
MAX_UNPACK_MEMBERS = 10_000
MAX_UNPACK_MEMBER_BYTES = 2 << 30       # 2 GiB per archive member
MAX_UNPACK_TOTAL_BYTES = 4 << 30        # 4 GiB total extracted bytes
MAX_UNPACK_LINE_BYTES = 128 << 20       # 128 MiB per JSONL line
_BLOB_REF_KEYS = ("blob", "blob_before", "source_blob", "dag_blob", "linked_blob")
_OPAQUE_DATA_KEYS = frozenset({"data", "data_before", "data_b64"})


def _extract_blob_id(val: Any) -> bytes | None:
    s = val.get("id") if isinstance(val, dict) else val
    if isinstance(s, str) and len(s) == 32:
        try:
            return bytes.fromhex(s)
        except ValueError:
            return None
    return None


def _scan_blob_refs(obj: Any, out: set[bytes], linked_out: set[bytes]) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in _BLOB_REF_KEYS:
                bid = _extract_blob_id(v)
                if bid is not None:
                    out.add(bid)
                    if k == "linked_blob":
                        linked_out.add(bid)
            else:
                _scan_blob_refs(v, out, linked_out)
    elif isinstance(obj, list):
        for item in obj:
            _scan_blob_refs(item, out, linked_out)


def _collect_referenced_blobs(stage: Path) -> tuple[set[bytes], set[bytes]]:
    keep: set[bytes] = set()
    linked: set[bytes] = set()
    for name in (
        "recording.jsonl",
        "recording.jsonl.gpu.jsonl",
        "recording.jsonl.after.jsonl",
        "recording.jsonl.meta.jsonl",
    ):
        p = stage / name
        if not p.is_file():
            continue
        with p.open("r", encoding="utf-8", errors="replace") as fh:
            for line in fh:
                s = line.strip()
                if not s:
                    continue
                try:
                    obj = json.loads(s)
                except ValueError:
                    continue
                _scan_blob_refs(obj, keep, linked)
    return keep, linked


def _max_blob_record_bytes() -> int:
    env = os.environ.get("AIRLEAN_MAX_BLOB_RECORD_BYTES")
    if env:
        try:
            v = int(env)
            if v > 0:
                return v
        except ValueError:
            pass
    return MAX_BLOB_RECORD_BYTES


def _prune_blobs(src: Path, dst: Path, initial_keep: set[bytes], linked_ids: set[bytes]) -> int:
    """Stream only records reachable from `initial_keep` (expanding manifests and linked-function
    JSON specs) from `src` into `dst`. Returns the number of kept records."""
    size = src.stat().st_size
    max_record_bytes = _max_blob_record_bytes()
    index: dict[bytes, tuple[int, int, int, int, int]] = {}  # bid -> (rec_pos, n, sn, kind, codec)
    with src.open("rb") as fh:
        pos = 0
        while pos + _RECORD.size <= size:
            fh.seek(pos)
            bid, n, sn, kind, codec = _RECORD.unpack(fh.read(_RECORD.size))
            if kind > 1 or codec > 3 or pos + _RECORD.size + sn > size:
                raise ToolError(f"{src}: malformed blob record header at offset {pos}")
            index.setdefault(bid, (pos, n, sn, kind, codec))
            pos += _RECORD.size + sn

        def _decode(bid: bytes) -> tuple[int, bytes] | None:
            rec = index.get(bid)
            if rec is None:
                return None
            rpos, n, sn, kind, codec = rec
            if n > max_record_bytes:
                raise ToolError(
                    f"{src}: blob {bid.hex()} uncompressed size {n} exceeds cap of {max_record_bytes}"
                )
            fh.seek(rpos + _RECORD.size)
            raw = fh.read(sn)
            if len(raw) != sn:
                raise ToolError(f"{src}: truncated blob {bid.hex()} at offset {rpos}")
            try:
                if codec == 1:
                    raw = zlib.decompressobj().decompress(raw, n + 1)
                elif codec == 2:
                    raw = _unshuffle4(zlib.decompressobj().decompress(raw, n + 1))
                elif codec == 3:
                    raw = _decompress_lz4_raw(raw, n)
            except zlib.error as exc:
                raise ToolError(f"{src}: corrupt compressed blob {bid.hex()}: {exc}") from exc
            if len(raw) != n:
                raise ToolError(
                    f"{src}: blob {bid.hex()} decoded to {len(raw)} bytes, expected {n}"
                )
            return kind, raw

        def _reassemble(
            bid: bytes,
            *,
            _depth: int = 0,
            _visiting: set[bytes] | None = None,
            _budget: list[int] | None = None,
            _total: list[int] | None = None,
        ) -> bytes | None:
            if _depth > MAX_MANIFEST_DEPTH:
                raise ToolError(f"{src}: manifest depth exceeds {MAX_MANIFEST_DEPTH}")
            visiting = set() if _visiting is None else _visiting
            if bid in visiting:
                raise ToolError(f"{src}: cyclic blob manifest {bid.hex()}")
            budget = [0] if _budget is None else _budget
            budget[0] += 1
            if budget[0] > MAX_MANIFEST_NODES:
                raise ToolError(f"{src}: manifest traversal exceeds {MAX_MANIFEST_NODES} nodes")
            total = [0] if _total is None else _total
            dec = _decode(bid)
            if dec is None:
                return None
            rec_kind, raw = dec
            if rec_kind == 0:
                total[0] += len(raw)
                if total[0] > max_record_bytes:
                    raise ToolError(
                        f"{src}: reassembled blob {bid.hex()} size {total[0]} exceeds cap of {max_record_bytes}"
                    )
                return raw
            if len(raw) % 16 != 0:
                return None
            visiting.add(bid)
            try:
                parts: list[bytes] = []
                for i in range(0, len(raw), 16):
                    cid = raw[i:i + 16]
                    if cid not in keep:
                        work.append(cid)
                    part = _reassemble(
                        cid,
                        _depth=_depth + 1,
                        _visiting=visiting,
                        _budget=budget,
                        _total=total,
                    )
                    if part is None:
                        return None
                    parts.append(part)
                return b"".join(parts)
            finally:
                visiting.discard(bid)

        keep: set[bytes] = set()
        work = list(initial_keep)
        while work:
            bid = work.pop()
            if bid in keep or bid not in index:
                continue
            keep.add(bid)
            _, _, _, kind, _ = index[bid]
            if kind == 1:
                dec = _decode(bid)
                if dec is not None:
                    raw = dec[1]
                    for i in range(0, len(raw) - (len(raw) % 16), 16):
                        cid = raw[i:i + 16]
                        if cid not in keep:
                            work.append(cid)
            if bid in linked_ids:
                payload = _reassemble(bid)
                if payload is not None:
                    try:
                        extra_refs: set[bytes] = set()
                        extra_linked: set[bytes] = set()
                        _scan_blob_refs(json.loads(payload.decode("utf-8")), extra_refs, extra_linked)
                        linked_ids.update(extra_linked)
                        for cid in extra_refs:
                            if cid not in keep:
                                work.append(cid)
                    except (ValueError, UnicodeDecodeError):
                        pass

        if not keep:
            return 0

        kept = 0
        ordered = sorted((index[bid][0], bid) for bid in keep)
        with dst.open("wb") as out_fh:
            for rpos, bid in ordered:
                _, _, sn, _, _ = index[bid]
                fh.seek(rpos)
                rem = _RECORD.size + sn
                while rem > 0:
                    chunk = fh.read(min(rem, 1 << 20))
                    if not chunk:
                        break
                    out_fh.write(chunk)
                    rem -= len(chunk)
                kept += 1
        return kept

_SAFE_NAME = re.compile(r"[^A-Za-z0-9._-]+")
_HOME_OR_ABS = re.compile(
    r"(?:/Users|/home|/private/var|/private/tmp|/var/folders|/Volumes)(?:/[^\s\"':,;)}\]\\]+)+"
    r"|(?:/Users|/home|/private/var|/private/tmp|/var/folders|/Volumes)(?=/|\b)"
)


def _safe_basename(path: str) -> str:
    base = os.path.basename(path) or "file"
    return _SAFE_NAME.sub("_", base)


def _redact_embedded_paths(val: str) -> str:
    """Replace any machine-local path prefix inside free-form strings (`origin`, `source`,
    compiler notes, etc.) with `<redacted>/<basename>` while keeping filenames and line numbers."""
    if not val or val.startswith("libs/") or val.startswith("/System/"):
        return val

    def _sub(m: re.Match) -> str:
        raw = m.group(0)
        parts = [p for p in raw.split("/") if p]
        if len(parts) <= 2:
            return "<redacted>"
        return f"<redacted>/{_safe_basename(raw)}"

    return _HOME_OR_ABS.sub(_sub, val)


def _redact_tree(obj: Any, *, _key: str = "") -> Any:
    """Recursively redact machine-local path strings anywhere in a packed JSON object."""
    if isinstance(obj, dict):
        return {
            k: (v if k in _OPAQUE_DATA_KEYS else _redact_tree(v, _key=k))
            for k, v in obj.items()
        }
    if isinstance(obj, list):
        return [_redact_tree(item, _key=_key) for item in obj]
    if isinstance(obj, str):
        return _redact_embedded_paths(obj)
    return obj


def _redact_path_str(val: str) -> str:
    if not val:
        return val
    if val.startswith("libs/"):
        return val
    if val.startswith("/System/"):
        return val
    return f"<redacted>/{_safe_basename(val)}"


def _redact_path_or_list(val: Any) -> Any:
    if isinstance(val, str):
        return _redact_path_str(val)
    if isinstance(val, list):
        return [_redact_path_str(x) if isinstance(x, str) else x for x in val]
    return val


def _redact_at_location(at: str) -> str:
    """Redact directory prefix from a `FILE:LINE` call-site string."""
    if ":" in at:
        path, _, line = at.rpartition(":")
        if line.isdigit():
            return f"{_safe_basename(path)}:{line}"
    return _safe_basename(at)


def _bundle_library(
    raw_path: str,
    rec_parent: Path,
    libs_dir: Path,
    bundled: dict[str, tuple[str, int, str]],
) -> str:
    """Copy a referenced metallib into `libs_dir` and return its relative `libs/...` path.

    Returns the original path unchanged for `/System/` Apple frameworks or missing files
    (in which case host directory prefixes are redacted).
    """
    if not raw_path or raw_path.startswith("/System/"):
        return raw_path
    if raw_path in bundled:
        return bundled[raw_path][0]

    src = Path(raw_path)
    if not src.is_absolute():
        src = rec_parent / src
    if not src.is_file():
        return _redact_path_str(raw_path)

    sha = file_sha256(src)
    size = src.stat().st_size
    safe = f"{sha[:16]}-{_safe_basename(raw_path)}"
    if not safe.endswith(".metallib"):
        safe += ".metallib"
    dst = libs_dir / safe
    libs_dir.mkdir(parents=True, exist_ok=True)
    if not dst.exists():
        shutil.copy2(src, dst)
    rel = f"libs/{safe}"
    bundled[raw_path] = (rel, size, sha)
    return rel


def _redact_mark_label(label: str) -> str:
    """Redact host paths embedded inside structured recorder marks (`airlean:at `, etc.)."""
    for prefix in (
        "airlean:at ",
        "airlean:at:",
        "airlean:kernel ",
        "airlean:kernel:",
        "airlean:kcall ",
        "airlean:opdiff ",
    ):
        if label.startswith(prefix):
            try:
                obj = json.loads(label[len(prefix):])
            except ValueError:
                return _HOME_OR_ABS.sub("<redacted>", label)
            if isinstance(obj, dict):
                if isinstance(obj.get("at"), str):
                    obj["at"] = _redact_at_location(obj["at"])
                for k in ("file", "bundle", "python"):
                    if isinstance(obj.get(k), str):
                        obj[k] = _safe_basename(obj[k])
                return prefix + json.dumps(obj, separators=(",", ":"))
    return _HOME_OR_ABS.sub("<redacted>", label)


def _redact_library_entries(
    entries: list[Any],
    rec_parent: Path,
    libs_dir: Path,
    bundled: dict[str, tuple[str, int, str]],
) -> list[Any]:
    out = []
    for item in entries:
        if isinstance(item, str):
            out.append(_bundle_library(item, rec_parent, libs_dir, bundled))
        elif isinstance(item, dict):
            ni = dict(item)
            for pk in ("path", "library_path"):
                if isinstance(ni.get(pk), str) and ni[pk]:
                    ni[pk] = _bundle_library(ni[pk], rec_parent, libs_dir, bundled)
            for img_key in ("caller_image", "loader_image"):
                if ni.get(img_key):
                    ni[img_key] = _redact_path_or_list(ni[img_key])
            if isinstance(ni.get("compile_options"), dict):
                ni["compile_options"] = _redact_compile_options(
                    ni["compile_options"], rec_parent, libs_dir, bundled
                )
            out.append(ni)
        else:
            out.append(item)
    return out


def _redact_compile_options(
    co: dict[str, Any],
    rec_parent: Path,
    libs_dir: Path,
    bundled: dict[str, tuple[str, int, str]],
) -> dict[str, Any]:
    nco = dict(co)
    if isinstance(nco.get("libraries"), list):
        nco["libraries"] = _redact_library_entries(nco["libraries"], rec_parent, libs_dir, bundled)
    return nco


_WEIGHT_PAYLOAD_KEYS = ("data", "data_before", "data_b64", "blob", "blob_before")


def _b64_decoded_len(val: Any) -> int:
    if not isinstance(val, str) or not val:
        return 0
    return max(0, len(val) * 3 // 4 - val[-2:].count("="))


def _payload_size(obj: dict[str, Any], blob_size=None) -> int:
    """Largest declared or encoded payload byte length on a binding or sidecar entry."""
    sizes = [0]
    for k in ("length", "len"):
        v = obj.get(k)
        if isinstance(v, int) and not isinstance(v, bool) and v > 0:
            sizes.append(v)
    for k in ("data", "data_before", "data_b64"):
        sizes.append(_b64_decoded_len(obj.get(k)))
    for k in ("blob", "blob_before"):
        bv = obj.get(k)
        if isinstance(bv, dict):
            bl = bv.get("len")
            if isinstance(bl, int) and not isinstance(bl, bool) and bl > 0:
                sizes.append(bl)
            if blob_size is not None and isinstance(bv.get("id"), str):
                sz = blob_size(bv["id"])
                if sz is not None:
                    sizes.append(sz)
        elif isinstance(bv, str) and blob_size is not None:
            sz = blob_size(bv)
            if sz is not None:
                sizes.append(sz)
    return max(sizes)


def _redact_weight_binding(b: Any, weight_min_bytes: int, blob_size=None) -> Any:
    if not isinstance(b, dict):
        return b
    nb = dict(b)
    if any(k in nb for k in _WEIGHT_PAYLOAD_KEYS) and _payload_size(nb, blob_size) >= weight_min_bytes:
        for k in _WEIGHT_PAYLOAD_KEYS:
            nb.pop(k, None)
        nb["data_valid"] = False
    return nb


def _redact_dispatch_obj(
    obj: dict[str, Any],
    rec_parent: Path,
    libs_dir: Path,
    bundled: dict[str, tuple[str, int, str]],
    *,
    redact_weights: bool,
    weight_min_bytes: int,
    blob_size=None,
) -> dict[str, Any]:
    out = dict(obj)
    if isinstance(out.get("library_path"), str) and out["library_path"]:
        out["library_path"] = _bundle_library(out["library_path"], rec_parent, libs_dir, bundled)
    if isinstance(out.get("origin"), str) and out["origin"]:
        out["origin"] = _redact_embedded_paths(out["origin"])
    for img_key in ("caller_image", "loader_image"):
        if out.get(img_key):
            out[img_key] = _redact_path_or_list(out[img_key])
    if isinstance(out.get("linked_libraries"), list):
        out["linked_libraries"] = [
            _bundle_library(x, rec_parent, libs_dir, bundled) if isinstance(x, str) else x
            for x in out["linked_libraries"]
        ]
    if isinstance(out.get("linked_functions"), list):
        new_lf = []
        for fn in out["linked_functions"]:
            if not isinstance(fn, dict):
                new_lf.append(fn)
                continue
            nfn = dict(fn)
            if isinstance(nfn.get("library_path"), str) and nfn["library_path"]:
                nfn["library_path"] = _bundle_library(nfn["library_path"], rec_parent, libs_dir, bundled)
            for img_key in ("caller_image", "loader_image"):
                if nfn.get(img_key):
                    nfn[img_key] = _redact_path_or_list(nfn[img_key])
            new_lf.append(nfn)
        out["linked_functions"] = new_lf
    if isinstance(out.get("compile_options"), dict):
        out["compile_options"] = _redact_tree(
            _redact_compile_options(out["compile_options"], rec_parent, libs_dir, bundled)
        )
    if isinstance(out.get("preloaded_libraries"), list):
        out["preloaded_libraries"] = _redact_library_entries(
            out["preloaded_libraries"], rec_parent, libs_dir, bundled
        )
    if isinstance(out.get("source"), str) and out["source"]:
        out["source"] = _redact_embedded_paths(out["source"])

    if redact_weights:
        for list_key in ("buffers", "resources"):
            items = out.get(list_key)
            if not isinstance(items, list):
                continue
            out[list_key] = [_redact_weight_binding(b, weight_min_bytes, blob_size) for b in items]
        render = out.get("render")
        if isinstance(render, dict):
            nrender = dict(render)
            for rk in ("vertex_buffers", "fragment_buffers", "object_buffers", "mesh_buffers"):
                ritems = nrender.get(rk)
                if isinstance(ritems, list):
                    nrender[rk] = [_redact_weight_binding(b, weight_min_bytes, blob_size) for b in ritems]
            if isinstance(nrender.get("index_buffer"), dict):
                nrender["index_buffer"] = _redact_weight_binding(
                    nrender["index_buffer"], weight_min_bytes, blob_size
                )
            out["render"] = nrender
    return _redact_tree(out)


def _redact_meta_obj(
    obj: dict[str, Any],
    rec_parent: Path,
    libs_dir: Path,
    bundled: dict[str, tuple[str, int, str]],
) -> dict[str, Any]:
    out = dict(obj)
    phase = out.get("phase")
    for img_key in ("caller_image", "loader_image"):
        if out.get(img_key):
            out[img_key] = _redact_path_or_list(out[img_key])
    if phase == "library" and isinstance(out.get("path"), str):
        rel = _bundle_library(out["path"], rec_parent, libs_dir, bundled)
        out["path"] = rel
        if rel in {v[0] for v in bundled.values()}:
            # Ensure size/sha256 match the bundled copy
            for _, (r, sz, sha) in bundled.items():
                if r == rel:
                    out["size"] = sz
                    out["sha256"] = sha
                    break
    elif phase == "start":
        if isinstance(out.get("executable"), str):
            out["executable"] = _redact_path_str(out["executable"])
        if isinstance(out.get("argv"), list):
            out["argv"] = ["<redacted>"]
        if isinstance(out.get("command"), (str, list)):
            out["command"] = "<redacted>" if isinstance(out["command"], str) else ["<redacted>"]
        if isinstance(out.get("cwd"), str):
            out["cwd"] = "<redacted>"
        if isinstance(out.get("preloaded_libraries"), list):
            out["preloaded_libraries"] = _redact_library_entries(
                out["preloaded_libraries"], rec_parent, libs_dir, bundled
            )
        env = out.get("env")
        if isinstance(env, dict):
            nenv = dict(env)
            if isinstance(nenv.get("executable"), str):
                nenv["executable"] = _redact_path_str(nenv["executable"])
            if isinstance(nenv.get("cwd"), str):
                nenv["cwd"] = "<redacted>"
            out["env"] = nenv
    elif phase == "exec" and isinstance(out.get("path"), str):
        out["path"] = _redact_path_str(out["path"])
    elif phase == "mark" and isinstance(out.get("label"), str):
        out["label"] = _redact_mark_label(out["label"])
    elif phase == "build-failed":
        if isinstance(out.get("library_path"), str):
            out["library_path"] = _bundle_library(out["library_path"], rec_parent, libs_dir, bundled)
        if isinstance(out.get("source"), str):
            out["source"] = _redact_embedded_paths(out["source"])
    elif phase == "note":
        for k in ("path", "child", "executable"):
            if isinstance(out.get(k), str):
                out[k] = _redact_path_str(out[k])
        if isinstance(out.get("cmd"), str):
            out["cmd"] = "<redacted>"
            out.pop("cmd_len", None)
    return _redact_tree(out)


def pack_recording(
    rec_path: str | Path,
    out_path: str | Path,
    *,
    redact_weights: bool = False,
    weight_min_bytes: int = 65536,
) -> dict[str, Any]:
    """Pack recording `rec_path` into a portable, redacted `.tar.gz` archive at `out_path`."""
    rec = Path(rec_path).resolve()
    if not rec.is_file():
        raise UsageError(f"no recording at {rec_path}")

    out_archive = Path(out_path)
    out_archive.parent.mkdir(parents=True, exist_ok=True)
    rec_parent = rec.parent
    bundled: dict[str, tuple[str, int, str]] = {}

    with tempfile.TemporaryDirectory(prefix="airlean-pack-") as tmp:
        stage = Path(tmp) / "pack"
        stage.mkdir()
        libs_dir = stage / "libs"
        libs_dir.mkdir()

        # 1) Rewrite .meta.jsonl first so validated shared blobs_path is known before weight redaction
        meta_src = Path(f"{rec}.meta.jsonl")
        shared_blobs_src: Path | None = None
        if meta_src.is_file():
            meta_dst = stage / "recording.jsonl.meta.jsonl"
            with meta_src.open("r", encoding="utf-8", errors="replace") as fin, meta_dst.open("w", encoding="utf-8") as fout:
                for lineno, line in enumerate(fin, 1):
                    s = line.strip()
                    if not s:
                        continue
                    try:
                        obj = json.loads(s)
                    except ValueError as exc:
                        raise ToolError(f"{meta_src}:{lineno}: invalid JSON: {exc}") from exc
                    if isinstance(obj, dict) and obj.get("phase") == "start":
                        bp = obj.get("blobs_path")
                        if isinstance(bp, str) and bp and shared_blobs_src is None:
                            cand = Path(bp) if Path(bp).is_absolute() else rec_parent / bp
                            try:
                                resolved = cand.resolve(strict=False)
                            except (OSError, ValueError, RuntimeError) as exc:
                                raise ToolError(f"{meta_src}:{lineno}: invalid blobs_path {bp!r}: {exc}") from None
                            if not resolved.is_relative_to(rec_parent):
                                raise ToolError(
                                    f"{meta_src}:{lineno}: refusing blobs_path {bp!r} outside {rec_parent}"
                                )
                            shared_blobs_src = resolved
                        obj.pop("blobs_path", None)
                    red = _redact_meta_obj(obj, rec_parent, libs_dir, bundled)
                    fout.write(json.dumps(red, separators=(",", ":")) + "\n")

        # Identify the recording's blob store (local <rec>.blobs or validated shared blobs_path)
        blobs_src: Path | None = None
        using_shared = False
        local_blobs = Path(f"{rec}.blobs")
        if local_blobs.is_file():
            try:
                rp = local_blobs.resolve(strict=True)
            except (OSError, ValueError, RuntimeError) as exc:
                raise ToolError(f"{local_blobs}: invalid blobs file: {exc}") from None
            if not rp.is_relative_to(rec_parent):
                raise ToolError(f"{local_blobs}: refusing blobs path outside {rec_parent}")
            blobs_src = rp
        elif shared_blobs_src is not None and shared_blobs_src.is_file():
            blobs_src = shared_blobs_src
            using_shared = True

        blob_store: Store | None = None
        blob_sizes: dict[str, int | None] = {}
        if redact_weights and blobs_src is not None:
            try:
                blob_store = Store((str(blobs_src), _stamp(blobs_src)), [])
            except (OSError, ToolError):
                blob_store = None

        def _blob_size(hex_id: str) -> int | None:
            if blob_store is None or not (isinstance(hex_id, str) and len(hex_id) == 32):
                return None
            if hex_id not in blob_sizes:
                try:
                    blob_sizes[hex_id] = blob_store.size(bytes.fromhex(hex_id))
                except (ToolError, ValueError, OSError):
                    blob_sizes[hex_id] = None
            return blob_sizes[hex_id]

        binding_lengths: dict[tuple[int, int, int, int], int] = {}
        try:
            # 2) Rewrite main recording JSONL
            dst_rec = stage / "recording.jsonl"
            n_dispatches = 0
            with rec.open("r", encoding="utf-8", errors="replace") as fin, dst_rec.open("w", encoding="utf-8") as fout:
                for lineno, line in enumerate(fin, 1):
                    s = line.strip()
                    if not s:
                        continue
                    try:
                        obj = json.loads(s)
                    except ValueError as exc:
                        raise ToolError(f"{rec}:{lineno}: invalid JSON: {exc}") from exc
                    if redact_weights and isinstance(obj, dict):
                        pid = obj.get("pid", 0)
                        epoch = obj.get("epoch", 0)
                        seq = obj.get("seq")
                        if type(pid) is int and type(epoch) is int and type(seq) is int:
                            for b in obj.get("buffers") if isinstance(obj.get("buffers"), list) else ():
                                if isinstance(b, dict) and type(b.get("index")) is int:
                                    blen = _payload_size(b, _blob_size)
                                    binding_lengths[(pid, epoch, seq, b["index"])] = blen
                    red = _redact_dispatch_obj(
                        obj,
                        rec_parent,
                        libs_dir,
                        bundled,
                        redact_weights=redact_weights,
                        weight_min_bytes=weight_min_bytes,
                        blob_size=_blob_size,
                    )
                    fout.write(json.dumps(red, separators=(",", ":")) + "\n")
                    n_dispatches += 1

            # 3) Copy or redact remaining side files (.events.jsonl, .gpu.jsonl, .after.jsonl, .blobs)
            for p in files(rec):
                if p == rec or p == meta_src or not p.is_file():
                    continue
                suffix = p.name[len(rec.name):]
                dst = stage / f"recording.jsonl{suffix}"
                if suffix == ".blobs":
                    continue
                elif suffix in (".gpu.jsonl", ".after.jsonl", ".events.jsonl"):
                    strip_weights = redact_weights and suffix in (".gpu.jsonl", ".after.jsonl")
                    with p.open("r", encoding="utf-8", errors="replace") as fin, dst.open("w", encoding="utf-8") as fout:
                        for lineno, line in enumerate(fin, 1):
                            s = line.strip()
                            if not s:
                                continue
                            try:
                                obj = json.loads(s)
                            except ValueError as exc:
                                raise ToolError(f"{p}:{lineno}: invalid JSON: {exc}") from exc
                            if strip_weights and isinstance(obj, dict) and any(
                                k in obj for k in _WEIGHT_PAYLOAD_KEYS
                            ):
                                length = _payload_size(obj, _blob_size)
                                if suffix == ".after.jsonl":
                                    pid = obj.get("pid", 0)
                                    epoch = obj.get("epoch", 0)
                                    seq = obj.get("seq")
                                    idx = obj.get("index")
                                    if type(pid) is int and type(epoch) is int and type(seq) is int and type(idx) is int:
                                        length = max(length, binding_lengths.get((pid, epoch, seq, idx), 0))
                                unknown_after_blob = (
                                    suffix == ".after.jsonl"
                                    and length == 0
                                    and isinstance(obj.get("blob"), str)
                                    and _blob_size(obj["blob"]) is None
                                )
                                if length >= weight_min_bytes or unknown_after_blob:
                                    for k in _WEIGHT_PAYLOAD_KEYS:
                                        obj.pop(k, None)
                                    obj["data_valid"] = False
                            obj = _redact_tree(obj)
                            fout.write(json.dumps(obj, separators=(",", ":")) + "\n")
                else:
                    shutil.copy2(p, dst)
        finally:
            if blob_store is not None:
                blob_store.close()

        if blobs_src is not None and blobs_src.is_file():
            blobs_dst = stage / "recording.jsonl.blobs"
            if redact_weights or using_shared:
                keep_ids, linked_ids = _collect_referenced_blobs(stage)
                _prune_blobs(blobs_src, blobs_dst, keep_ids, linked_ids)
            else:
                shutil.copy2(blobs_src, blobs_dst)

        manifest = {
            "schema": PACK_SCHEMA,
            "schema_version": PACK_SCHEMA_VERSION,
            "recording": "recording.jsonl",
            "dispatches": n_dispatches,
            "libraries": [
                {"path": rel, "size": size, "sha256": sha}
                for rel, size, sha in sorted(set(bundled.values()))
            ],
            "redacted_weights": bool(redact_weights),
            "weight_min_bytes": int(weight_min_bytes) if redact_weights else None,
        }
        (stage / "pack-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

        tmp_fd, tmp_name = tempfile.mkstemp(
            dir=str(out_archive.parent), prefix=f".{out_archive.name}.", suffix=".tmp"
        )
        os.close(tmp_fd)
        tmp_archive = Path(tmp_name)
        try:
            with tarfile.open(tmp_archive, "w:gz") as tf:
                for item in sorted(stage.rglob("*")):
                    rel = item.relative_to(stage)
                    info = tf.gettarinfo(str(item), arcname=rel.as_posix())
                    info.uid = 0
                    info.gid = 0
                    info.uname = ""
                    info.gname = ""
                    info.mtime = 0
                    if item.is_file():
                        with item.open("rb") as fh:
                            tf.addfile(info, fh)
                    else:
                        tf.addfile(info)
            os.replace(tmp_archive, out_archive)
        except BaseException:
            tmp_archive.unlink(missing_ok=True)
            raise

    manifest["archive"] = str(out_archive)
    manifest["archive_sha256"] = file_sha256(out_archive)
    return manifest


def unpack_recording(
    archive_path: str | Path,
    out_dir: str | Path,
    *,
    max_members: int = MAX_UNPACK_MEMBERS,
    max_member_bytes: int = MAX_UNPACK_MEMBER_BYTES,
    max_total_bytes: int = MAX_UNPACK_TOTAL_BYTES,
) -> Path:
    """Safely extract a packed recording archive into `out_dir` and return `recording.jsonl`."""
    arc = Path(archive_path)
    if not arc.is_file():
        raise UsageError(f"archive not found: {archive_path}")
    dst = Path(out_dir).resolve()
    dst.mkdir(parents=True, exist_ok=True)

    with tarfile.open(arc, "r:*") as tf:
        member_count = 0
        declared_total = 0
        total_written = 0
        while True:
            m = tf.next()
            if m is None:
                break
            member_count += 1
            if member_count > max_members:
                raise ToolError(f"{archive_path}: archive has >{max_members} members, above cap of {max_members}")
            if m.issym() or m.islnk() or m.isdev() or m.isfifo():
                raise ToolError(f"{archive_path}: refusing special archive member {m.name!r}")
            target = (dst / m.name).resolve()
            if target != dst and not target.is_relative_to(dst):
                raise ToolError(f"{archive_path}: refusing path traversal member {m.name!r}")
            if m.isdir():
                target.mkdir(parents=True, exist_ok=True)
            elif m.isfile():
                if m.size < 0 or m.size > max_member_bytes:
                    raise ToolError(
                        f"{archive_path}: member {m.name!r} size {m.size} exceeds cap of {max_member_bytes}"
                    )
                declared_total += m.size
                if declared_total > max_total_bytes:
                    raise ToolError(
                        f"{archive_path}: total extracted size {declared_total} exceeds cap of {max_total_bytes}"
                    )
                target.parent.mkdir(parents=True, exist_ok=True)
                src_fh = tf.extractfile(m)
                if src_fh is None:
                    continue
                written = 0
                with src_fh, target.open("wb") as out_fh:
                    while True:
                        chunk = src_fh.read(65536)
                        if not chunk:
                            break
                        written += len(chunk)
                        total_written += len(chunk)
                        if written > max_member_bytes or total_written > max_total_bytes:
                            out_fh.close()
                            target.unlink(missing_ok=True)
                            raise ToolError(f"{archive_path}: extracted bytes exceeded cap ({max_total_bytes})")
                        out_fh.write(chunk)

    rec = dst / "recording.jsonl"
    if not rec.is_file():
        raise ToolError(f"{archive_path}: archive has no recording.jsonl")

    # Materialize recording-relative `libs/...` paths to this unpacked directory's absolute
    # `libs/...` path so Python, sandbox.library(), and Lean's airlean-check see identical paths.
    libs_root = (dst / "libs").resolve()

    def _materialize(path_val: str) -> str:
        if path_val.startswith("libs/"):
            cand = (dst / path_val).resolve()
            if cand.is_relative_to(libs_root):
                return str(cand)
        return path_val

    def _rewrite_jsonl(path: Path, transform) -> None:
        tmp_fd, tmp_name = tempfile.mkstemp(dir=str(dst), prefix=f".{path.name}.", suffix=".tmp")
        os.close(tmp_fd)
        tmp_path = Path(tmp_name)
        try:
            with path.open("rb") as fin, tmp_path.open("w", encoding="utf-8") as fout:
                lineno = 0
                while True:
                    raw = fin.readline(MAX_UNPACK_LINE_BYTES + 1)
                    if not raw:
                        break
                    lineno += 1
                    if len(raw) > MAX_UNPACK_LINE_BYTES:
                        raise ToolError(
                            f"{archive_path}: {path.name}:{lineno} exceeds line cap of {MAX_UNPACK_LINE_BYTES} bytes"
                        )
                    s = raw.decode("utf-8", errors="replace").strip()
                    if not s:
                        continue
                    try:
                        obj = json.loads(s)
                    except ValueError as exc:
                        raise ToolError(f"{archive_path}: {path.name}:{lineno} is not valid JSON: {exc}") from exc
                    if not isinstance(obj, dict):
                        raise ToolError(
                            f"{archive_path}: {path.name}:{lineno} must be a JSON object, got {type(obj).__name__}"
                        )
                    transform(obj)
                    fout.write(json.dumps(obj, separators=(",", ":")) + "\n")
            os.replace(tmp_path, path)
        except BaseException:
            tmp_path.unlink(missing_ok=True)
            raise

    def _materialize_library_entries(entries: list[Any]) -> list[Any]:
        out = []
        for item in entries:
            if isinstance(item, str):
                out.append(_materialize(item))
            elif isinstance(item, dict):
                ni = dict(item)
                for pk in ("path", "library_path"):
                    if isinstance(ni.get(pk), str):
                        ni[pk] = _materialize(ni[pk])
                if isinstance(ni.get("compile_options"), dict):
                    nco = dict(ni["compile_options"])
                    _materialize_compile_options(nco)
                    ni["compile_options"] = nco
                out.append(ni)
            else:
                out.append(item)
        return out

    def _materialize_compile_options(co: dict[str, Any]) -> None:
        if isinstance(co.get("libraries"), list):
            co["libraries"] = _materialize_library_entries(co["libraries"])

    def _transform_rec(obj: dict[str, Any]) -> None:
        if isinstance(obj.get("library_path"), str):
            obj["library_path"] = _materialize(obj["library_path"])
        if isinstance(obj.get("linked_libraries"), list):
            obj["linked_libraries"] = [
                _materialize(x) if isinstance(x, str) else x for x in obj["linked_libraries"]
            ]
        if isinstance(obj.get("linked_functions"), list):
            for fn in obj["linked_functions"]:
                if isinstance(fn, dict) and isinstance(fn.get("library_path"), str):
                    fn["library_path"] = _materialize(fn["library_path"])
        if isinstance(obj.get("compile_options"), dict):
            _materialize_compile_options(obj["compile_options"])
        if isinstance(obj.get("preloaded_libraries"), list):
            obj["preloaded_libraries"] = _materialize_library_entries(obj["preloaded_libraries"])

    _rewrite_jsonl(rec, _transform_rec)

    meta = dst / "recording.jsonl.meta.jsonl"
    if meta.is_file():
        def _transform_meta(obj: dict[str, Any]) -> None:
            if obj.get("phase") == "library" and isinstance(obj.get("path"), str):
                obj["path"] = _materialize(obj["path"])
            elif obj.get("phase") == "build-failed" and isinstance(obj.get("library_path"), str):
                obj["library_path"] = _materialize(obj["library_path"])
            elif obj.get("phase") == "start" and isinstance(obj.get("preloaded_libraries"), list):
                obj["preloaded_libraries"] = _materialize_library_entries(obj["preloaded_libraries"])

        _rewrite_jsonl(meta, _transform_meta)

    return rec
