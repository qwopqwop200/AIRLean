"""Portable, redacted recording archives (`airlean rec pack` / `airlean rec unpack`).

Bundles referenced non-system `.metallib` files under `libs/`, rewrites paths to
recording-relative `libs/<sha256>-<name>`, redacts machine-local paths and commands
while keeping `env.gpu_family` / OS metadata so cross-GPU-family demotion still fires
under `airlean analyze --untrusted`, and optionally strips large buffer weights.
"""
from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import tarfile
import tempfile
from pathlib import Path
from typing import Any

from .errors import ToolError, UsageError
from .recording import file_sha256, files

PACK_SCHEMA = "airlean-rec-pack"
PACK_SCHEMA_VERSION = 1

_SAFE_NAME = re.compile(r"[^A-Za-z0-9._-]+")
_HOME_OR_ABS = re.compile(r"(?:/Users/[^/\s\"']+|/private/var/[^/\s\"']+|/var/folders/[^/\s\"']+|/Volumes/[^/\s\"']+)")


def _safe_basename(path: str) -> str:
    base = os.path.basename(path) or "file"
    return _SAFE_NAME.sub("_", base)


def _redact_path_str(val: str) -> str:
    if not val:
        return val
    if val.startswith("libs/"):
        return val
    if val.startswith("/System/"):
        return val
    return f"<redacted>/{_safe_basename(val)}"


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
    """Redact host paths embedded inside structured recorder marks (`airlean:at:`, etc.)."""
    for prefix in ("airlean:at:", "airlean:kernel:"):
        if label.startswith(prefix):
            try:
                obj = json.loads(label[len(prefix):])
            except ValueError:
                return label
            if isinstance(obj, dict):
                if isinstance(obj.get("at"), str):
                    obj["at"] = _redact_at_location(obj["at"])
                if isinstance(obj.get("file"), str):
                    obj["file"] = _safe_basename(obj["file"])
                return prefix + json.dumps(obj, separators=(",", ":"))
    return _HOME_OR_ABS.sub("<redacted>", label)


def _redact_dispatch_obj(
    obj: dict[str, Any],
    rec_parent: Path,
    libs_dir: Path,
    bundled: dict[str, tuple[str, int, str]],
    *,
    redact_weights: bool,
    weight_min_bytes: int,
) -> dict[str, Any]:
    out = dict(obj)
    if isinstance(out.get("library_path"), str) and out["library_path"]:
        out["library_path"] = _bundle_library(out["library_path"], rec_parent, libs_dir, bundled)
    if isinstance(out.get("origin"), str) and out["origin"]:
        out["origin"] = _HOME_OR_ABS.sub("<redacted>", out["origin"])
    if isinstance(out.get("caller_image"), str) and out["caller_image"]:
        out["caller_image"] = _redact_path_str(out["caller_image"])

    if redact_weights:
        for list_key in ("buffers", "resources"):
            items = out.get(list_key)
            if not isinstance(items, list):
                continue
            new_items = []
            for b in items:
                if not isinstance(b, dict):
                    new_items.append(b)
                    continue
                nb = dict(b)
                length = int(nb.get("length", 0) or 0)
                if length >= weight_min_bytes and any(
                    k in nb for k in ("data", "data_before", "data_b64", "blob", "blob_before")
                ):
                    for k in ("data", "data_before", "data_b64", "blob", "blob_before"):
                        nb.pop(k, None)
                    nb["data_valid"] = False
                new_items.append(nb)
            out[list_key] = new_items
    return out


def _redact_meta_obj(
    obj: dict[str, Any],
    rec_parent: Path,
    libs_dir: Path,
    bundled: dict[str, tuple[str, int, str]],
) -> dict[str, Any]:
    out = dict(obj)
    phase = out.get("phase")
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
        if isinstance(out.get("caller_image"), str):
            out["caller_image"] = _redact_path_str(out["caller_image"])
    elif phase == "note":
        for k in ("path", "child", "executable"):
            if isinstance(out.get(k), str):
                out[k] = _redact_path_str(out[k])
    return out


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

        # 1) Rewrite main recording JSONL
        dst_rec = stage / "recording.jsonl"
        n_dispatches = 0
        with rec.open("r", encoding="utf-8", errors="replace") as fin, dst_rec.open("w", encoding="utf-8") as fout:
            for line in fin:
                s = line.strip()
                if not s:
                    continue
                obj = json.loads(s)
                red = _redact_dispatch_obj(
                    obj,
                    rec_parent,
                    libs_dir,
                    bundled,
                    redact_weights=redact_weights,
                    weight_min_bytes=weight_min_bytes,
                )
                fout.write(json.dumps(red, separators=(",", ":")) + "\n")
                n_dispatches += 1

        # 2) Rewrite .meta.jsonl (bundling libraries + redacting paths/argv/cwd)
        meta_src = Path(f"{rec}.meta.jsonl")
        shared_blobs_src: Optional[Path] = None
        if meta_src.is_file():
            meta_dst = stage / "recording.jsonl.meta.jsonl"
            with meta_src.open("r", encoding="utf-8", errors="replace") as fin, meta_dst.open("w", encoding="utf-8") as fout:
                for line in fin:
                    s = line.strip()
                    if not s:
                        continue
                    obj = json.loads(s)
                    if isinstance(obj, dict) and obj.get("phase") == "start":
                        bp = obj.get("blobs_path")
                        if isinstance(bp, str) and bp and shared_blobs_src is None:
                            shared_blobs_src = Path(bp)
                        obj.pop("blobs_path", None)
                    red = _redact_meta_obj(obj, rec_parent, libs_dir, bundled)
                    fout.write(json.dumps(red, separators=(",", ":")) + "\n")

        # 3) Copy or redact remaining side files (.events.jsonl, .gpu.jsonl, .after.jsonl, .blobs)
        for p in files(rec):
            if p == rec or p == meta_src or not p.is_file():
                continue
            suffix = p.name[len(rec.name):]
            dst = stage / f"recording.jsonl{suffix}"
            if suffix in (".gpu.jsonl", ".after.jsonl") and redact_weights:
                with p.open("r", encoding="utf-8", errors="replace") as fin, dst.open("w", encoding="utf-8") as fout:
                    for line in fin:
                        s = line.strip()
                        if not s:
                            continue
                        obj = json.loads(s)
                        if isinstance(obj, dict):
                            length = int(obj.get("length", 0) or 0)
                            if length >= weight_min_bytes and any(
                                k in obj for k in ("data", "data_before", "data_b64", "blob", "blob_before")
                            ):
                                for k in ("data", "data_before", "data_b64", "blob", "blob_before"):
                                    obj.pop(k, None)
                                obj["data_valid"] = False
                        fout.write(json.dumps(obj, separators=(",", ":")) + "\n")
            else:
                shutil.copy2(p, dst)
        if shared_blobs_src is not None and shared_blobs_src.is_file() and not (stage / "recording.jsonl.blobs").exists():
            shutil.copy2(shared_blobs_src, stage / "recording.jsonl.blobs")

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

        with tarfile.open(out_archive, "w:gz") as tf:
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

    manifest["archive"] = str(out_archive)
    manifest["archive_sha256"] = hashlib.sha256(out_archive.read_bytes()).hexdigest()
    return manifest


def unpack_recording(archive_path: str | Path, out_dir: str | Path) -> Path:
    """Safely extract a packed recording archive into `out_dir` and return `recording.jsonl`."""
    arc = Path(archive_path)
    if not arc.is_file():
        raise UsageError(f"archive not found: {archive_path}")
    dst = Path(out_dir).resolve()
    dst.mkdir(parents=True, exist_ok=True)

    with tarfile.open(arc, "r:*") as tf:
        for m in tf.getmembers():
            if m.issym() or m.islnk() or m.isdev() or m.isfifo():
                raise ToolError(f"{archive_path}: refusing special archive member {m.name!r}")
            target = (dst / m.name).resolve()
            if target != dst and not target.is_relative_to(dst):
                raise ToolError(f"{archive_path}: refusing path traversal member {m.name!r}")
        for m in tf.getmembers():
            target = (dst / m.name).resolve()
            if m.isdir():
                target.mkdir(parents=True, exist_ok=True)
            elif m.isfile():
                target.parent.mkdir(parents=True, exist_ok=True)
                src_fh = tf.extractfile(m)
                if src_fh is None:
                    continue
                with src_fh, target.open("wb") as out_fh:
                    shutil.copyfileobj(src_fh, out_fh)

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

    rec_lines = []
    for line in rec.read_text(encoding="utf-8", errors="replace").splitlines():
        s = line.strip()
        if not s:
            continue
        obj = json.loads(s)
        if isinstance(obj.get("library_path"), str):
            obj["library_path"] = _materialize(obj["library_path"])
        rec_lines.append(json.dumps(obj, separators=(",", ":")))
    rec.write_text("\n".join(rec_lines) + ("\n" if rec_lines else ""), encoding="utf-8")

    meta = dst / "recording.jsonl.meta.jsonl"
    if meta.is_file():
        meta_lines = []
        for line in meta.read_text(encoding="utf-8", errors="replace").splitlines():
            s = line.strip()
            if not s:
                continue
            obj = json.loads(s)
            if obj.get("phase") == "library" and isinstance(obj.get("path"), str):
                obj["path"] = _materialize(obj["path"])
            elif obj.get("phase") == "build-failed" and isinstance(obj.get("library_path"), str):
                obj["library_path"] = _materialize(obj["library_path"])
            meta_lines.append(json.dumps(obj, separators=(",", ":")))
        meta.write_text("\n".join(meta_lines) + ("\n" if meta_lines else ""), encoding="utf-8")

    return rec
