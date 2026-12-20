"""Tests for `airlean record --resign-copy` on hardened-runtime binaries and `.app` bundles."""
from __future__ import annotations

import plistlib
import subprocess
from pathlib import Path

import pytest

from airlean import cli
from airlean.dispatch import load_jsonl
from airlean.record.recorder import RecorderError, check_interposable, prepare_resigned_copy

_METAL_APP_OBJC = r"""
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

static NSString *const kSrc = @
    "#include <metal_stdlib>\n"
    "using namespace metal;\n"
    "kernel void add1(device const float *a [[buffer(0)]],\n"
    "                 device float *b [[buffer(1)]],\n"
    "                 uint i [[thread_position_in_grid]]) {\n"
    "  b[i] = a[i] + 1.0f;\n"
    "}\n";

int main(void) {
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) return 2;
        NSError *err = nil;
        id<MTLLibrary> lib = [dev newLibraryWithSource:kSrc options:nil error:&err];
        if (!lib) return 3;
        id<MTLFunction> fn = [lib newFunctionWithName:@"add1"];
        id<MTLComputePipelineState> pso = [dev newComputePipelineStateWithFunction:fn error:&err];
        if (!pso) return 4;
        id<MTLBuffer> a = [dev newBufferWithLength:16 * sizeof(float) options:MTLResourceStorageModeShared];
        id<MTLBuffer> b = [dev newBufferWithLength:16 * sizeof(float) options:MTLResourceStorageModeShared];
        id<MTLCommandQueue> q = [dev newCommandQueue];
        id<MTLCommandBuffer> cb = [q commandBuffer];
        id<MTLComputeCommandEncoder> enc = [cb computeCommandEncoder];
        [enc setComputePipelineState:pso];
        [enc setBuffer:a offset:0 atIndex:0];
        [enc setBuffer:b offset:0 atIndex:1];
        [enc dispatchThreads:MTLSizeMake(16, 1, 1) threadsPerThreadgroup:MTLSizeMake(16, 1, 1)];
        [enc endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
    }
    return 0;
}
"""


def _build_signed_app(tmp_path: Path, *, with_metal: bool = True) -> tuple[Path, Path]:
    app = tmp_path / "SignedTest.app"
    macos = app / "Contents" / "MacOS"
    macos.mkdir(parents=True)
    exe = macos / "SignedTest"
    plist = app / "Contents" / "Info.plist"
    plist.write_bytes(plistlib.dumps({
        "CFBundleExecutable": "SignedTest",
        "CFBundleIdentifier": "org.airlean.test.signed",
        "CFBundleName": "SignedTest",
    }))
    src = tmp_path / ("main.m" if with_metal else "main.c")
    if with_metal:
        src.write_text(_METAL_APP_OBJC, encoding="utf-8")
        cmd = ["clang", "-fobjc-arc", "-framework", "Foundation", "-framework", "Metal", str(src), "-o", str(exe)]
    else:
        src.write_text("int main(void) { return 0; }\n", encoding="utf-8")
        cmd = ["clang", str(src), "-o", str(exe)]
    subprocess.run(cmd, check=True, timeout=120)
    # Sign with hardened runtime (no allow-dyld-environment-variables entitlement)
    subprocess.run(["codesign", "--force", "--sign", "-", "--options", "runtime", str(app)], check=True, timeout=120)
    return app, exe


def test_resign_copy_refuses_sip_binary():
    with pytest.raises(RecorderError, match="SIP-protected"):
        with prepare_resigned_copy("/usr/bin/true"):
            pass


def test_resign_copy_strips_hardened_runtime_and_preserves_original(tmp_path: Path):
    app, exe = _build_signed_app(tmp_path, with_metal=False)

    # Original signed app is rejected by check_interposable
    with pytest.raises(RecorderError, match="hardened runtime"):
        check_interposable(str(app))
    with pytest.raises(RecorderError, match="hardened runtime"):
        check_interposable(str(exe))

    # prepare_resigned_copy yields an interposable copy and cleans it up afterwards
    copy_path: Path | None = None
    with prepare_resigned_copy(str(app)) as resigned:
        copy_path = Path(resigned)
        assert copy_path.is_file()
        assert copy_path != exe
        check_interposable(resigned)
    assert copy_path is not None and not copy_path.exists()

    # Original app still has hardened runtime untouched
    with pytest.raises(RecorderError, match="hardened runtime"):
        check_interposable(str(app))


@pytest.mark.gpu
def test_record_resign_copy_records_hardened_metal_app(tmp_path: Path):
    app, _ = _build_signed_app(tmp_path, with_metal=True)
    rec = tmp_path / "rec.jsonl"

    # Without --resign-copy: usage error (exit 2)
    assert cli.main(["record", str(rec), "--", str(app)]) == 2

    # With --resign-copy: records the Metal compute kernel cleanly!
    rc = cli.main(["record", "--resign-copy", str(rec), "--", str(app)])
    assert rc == 0
    ds = load_jsonl(str(rec))
    assert len(ds) == 1
    assert ds[0].kernel == "add1"
