import { describe, it } from "node:test";
import * as assert from "node:assert/strict";
import {
  applyTextPatchEdits,
  formatHoverMarkdown,
  parseAirleanJson,
  parseFindingsDocument,
  parseMetalEntryPoints,
  parsePatchOutput,
  parseSarif,
  parseSrcLocation,
  parseUnifiedDiff,
  resolvePatchEditsForDocument,
  severityForTier,
} from "../src/parser";

describe("parseSrcLocation", () => {
  it("parses relative path:line and path:line:col", () => {
    assert.deepEqual(parseSrcLocation("shaders/add.metal:14"), {
      file: "shaders/add.metal",
      line: 14,
    });
    assert.deepEqual(parseSrcLocation("shaders/add.metal:14:9"), {
      file: "shaders/add.metal",
      line: 14,
      column: 9,
    });
  });

  it("ignores synthetic or malformed source strings", () => {
    assert.equal(parseSrcLocation("<source>:10"), undefined);
    assert.equal(parseSrcLocation(""), undefined);
    assert.equal(parseSrcLocation("no_line_here.metal"), undefined);
  });
});

describe("parseAirleanJson", () => {
  it("parses findings-v1.json with witness, tier, severity, and Lean verification", () => {
    const doc = {
      schema: "airlean-findings",
      schema_version: 1,
      airlean_version: "1.0.0",
      exit_code: 1,
      findings: [
        {
          group: 1,
          fingerprint: "0123456789abcdef",
          cwe: "CWE-125",
          security_severity: "7.5",
          kind: "oob-read",
          tier: "definite",
          kernel: "vec_diff",
          message: "out-of-bounds read of 4 bytes past buffer inp",
          line: 88,
          src: "shaders/vec_diff.metal:23:12",
          thread: [
            [1, 0, 0],
            [31, 0, 0],
          ],
          other_thread: null,
          address: "buf0+4096",
          dispatch_origin: "airlean kernel vec_diff.metal",
          details: {
            verdict: "lean",
            lean: "verified (airlean-check)",
            rule: "oob-buffer",
            offset: 4096,
            trust: { decider: "airlean-check" },
          },
        },
        {
          group: 2,
          fingerprint: "fedcba9876543210",
          kind: "race",
          tier: "confirmed",
          kernel: "reduce_sum",
          message: "threadgroup memory write-read race without barrier",
          line: 120,
          src: "shaders/reduce.metal:41",
          thread: [
            [0, 0, 0],
            [0, 0, 0],
          ],
          other_thread: [
            [0, 0, 0],
            [1, 0, 0],
          ],
          address: "threadgroup[0]+16",
          dispatch_origin: "airlean kernel reduce.metal",
          details: {
            verdict: "lean",
            word_offset: 4,
            other_line: 125,
          },
        },
        {
          group: 3,
          kind: "precision-loss",
          tier: "suspect",
          kernel: "soft_norm",
          message: "shadow precision divergence exceeds threshold",
          line: 55,
          src: "shaders/norm.metal:18",
          thread: null,
          other_thread: null,
          address: null,
          dispatch_origin: "airlean check",
          details: {
            lean: "no checker: SUSPECT only",
            suppressed: "known benign fp16 rounding",
          },
        },
      ],
    };

    const findings = parseFindingsDocument(JSON.stringify(doc));
    assert.equal(findings.length, 3);

    const [f0, f1, f2] = findings;
    assert.equal(f0.tier, "definite");
    assert.equal(severityForTier(f0.tier), "error");
    assert.equal(f0.kind, "oob-read");
    assert.equal(f0.kernel, "vec_diff");
    assert.equal(f0.file, "shaders/vec_diff.metal");
    assert.equal(f0.line, 23);
    assert.equal(f0.column, 12);
    assert.equal(f0.airLine, 88);
    assert.equal(f0.cwe, "CWE-125");
    assert.equal(f0.offset, 4096);
    assert.deepEqual(f0.thread, { threadgroup: [1, 0, 0], thread: [31, 0, 0] });
    assert.equal(f0.leanVerified, true);
    assert.equal(f0.leanStatus, "verified (airlean-check)");

    assert.equal(f1.tier, "confirmed");
    assert.equal(severityForTier(f1.tier), "error");
    assert.deepEqual(f1.otherThread, { threadgroup: [0, 0, 0], thread: [1, 0, 0] });
    assert.equal(f1.offset, "word 4");
    assert.equal(f1.leanVerified, true);

    assert.equal(f2.tier, "suspect");
    assert.equal(severityForTier(f2.tier), "warning");
    assert.equal(f2.leanVerified, false);
    assert.equal(f2.suppressed, "known benign fp16 rounding");
  });

  it("parses airlean-explain JSON including advisory_patch", () => {
    const explainDoc = {
      schema: "airlean-explain",
      schema_version: 1,
      kernel: "bad_race",
      finding: {
        fingerprint: "aaaa1111bbbb2222",
        kind: "race",
        tier: "definite",
        line: 42,
        src: "kernels/race.metal:15",
        message: "data race on threadgroup memory",
        thread: [
          [0, 0, 0],
          [0, 0, 0],
        ],
        other_thread: [
          [0, 0, 0],
          [1, 0, 0],
        ],
      },
      advisory_patch: {
        summary: "insert threadgroup_barrier(mem_flags::mem_threadgroup) before AIR line 45",
        src: "kernels/race.metal:15",
        diff: [
          "  store float %val, float addrspace(3)* %p, align 4",
          "+ tail call void @air.wg.barrier(i32 2, i32 1)",
          "  %x = load float, float addrspace(3)* %q, align 4",
        ],
        verified_by_stage_b: true,
      },
    };

    const findings = parseAirleanJson(explainDoc);
    assert.equal(findings.length, 1);
    assert.equal(findings[0].kernel, "bad_race");
    assert.equal(findings[0].file, "kernels/race.metal");
    assert.equal(findings[0].line, 15);
    assert.ok(findings[0].patch);
    assert.equal(findings[0].patch.verifiedByStageB, true);
    assert.equal(findings[0].patch.isAirDiff, true);
  });
});

describe("parseSarif", () => {
  it("parses SARIF 2.1.0 runs/results into normalized AirleanFinding records", () => {
    const sarifDoc = {
      $schema: "https://json.schemastore.org/sarif-2.1.0.json",
      version: "2.1.0",
      runs: [
        {
          tool: {
            driver: {
              name: "AIRLean",
              version: "1.0.0",
              rules: [{ id: "oob-write" }],
            },
          },
          results: [
            {
              ruleId: "oob-write",
              level: "error",
              message: {
                text: "[DEFINITE] oob-write in saxpy at shaders/saxpy.metal:19: write past end at thread (63, 0, 0) of threadgroup (0, 0, 0)",
              },
              locations: [
                {
                  physicalLocation: {
                    artifactLocation: { uri: "shaders/saxpy.metal" },
                    region: { startLine: 19, startColumn: 5 },
                  },
                  logicalLocations: [{ name: "saxpy", kind: "function" }],
                },
              ],
              partialFingerprints: { "airlean/v2": "1122334455667788" },
              properties: {
                tier: "definite",
                kernel: "saxpy",
                group: 1,
                air_line: 77,
                cwe: "CWE-787",
                "security-severity": "8.8",
                address: "buf1+256",
                verdict: "lean",
              },
            },
            {
              ruleId: "misaligned",
              level: "note",
              message: {
                text: "[SUSPECT] misaligned in unpack at shaders/unpack.metal:9: unaligned load",
              },
              locations: [
                {
                  physicalLocation: {
                    artifactLocation: { uri: "shaders/unpack.metal" },
                    region: { startLine: 9 },
                  },
                },
              ],
              suppressions: [
                { kind: "external", status: "accepted", justification: "intentional packed buffer" },
              ],
              properties: {
                tier: "suspect",
                kernel: "unpack",
              },
            },
          ],
        },
      ],
    };

    const findings = parseFindingsDocument(JSON.stringify(sarifDoc));
    assert.equal(findings.length, 2);

    assert.equal(findings[0].tier, "definite");
    assert.equal(severityForTier(findings[0].tier), "error");
    assert.equal(findings[0].kind, "oob-write");
    assert.equal(findings[0].kernel, "saxpy");
    assert.equal(findings[0].file, "shaders/saxpy.metal");
    assert.equal(findings[0].line, 19);
    assert.equal(findings[0].column, 5);
    assert.equal(findings[0].airLine, 77);
    assert.equal(findings[0].fingerprint, "1122334455667788");
    assert.equal(findings[0].cwe, "CWE-787");
    assert.equal(findings[0].offset, "256");
    assert.deepEqual(findings[0].thread, { threadgroup: [0, 0, 0], thread: [63, 0, 0] });
    assert.equal(findings[0].leanVerified, true);

    assert.equal(findings[1].tier, "suspect");
    assert.equal(severityForTier(findings[1].tier), "warning");
    assert.equal(findings[1].suppressed, "intentional packed buffer");

    // Direct parseSarif call matches auto-detect
    assert.deepEqual(parseSarif(sarifDoc), findings);
  });
});

describe("parseMetalEntryPoints", () => {
  it("detects kernel, vertex, fragment, mesh, and object entry points while ignoring comments/strings/macros", () => {
    const metalSource = [
      "#include <metal_stdlib>",
      "#define FAKE_KERNEL kernel void macro_fake(device float* a [[buffer(0)]]) {}",
      "using namespace metal;",
      "",
      "// kernel void commented_out(device float* a [[buffer(0)]]) {}",
      "/* vertex float4 block_commented() { return float4(0); } */",
      'constant char msg[] = "fragment half4 in_string() { return half4(0); }";',
      "",
      "struct VertexOut { float4 pos [[position]]; };",
      "",
      "[[max_total_threads_per_threadgroup(256)]]",
      "kernel void",
      "vec_add(",
      "    device const float* inp [[buffer(0)]],",
      "    device float* out [[buffer(1)]],",
      "    uint gid [[thread_position_in_grid]])",
      "{",
      "    int kernel_count = 1;",
      "    out[gid] = inp[gid] + float(kernel_count);",
      "}",
      "",
      "template <typename T>",
      "kernel void templated_scale(",
      "    device T* data [[buffer(0)]],",
      "    uint tid [[thread_position_in_grid]]) {",
      "    data[tid] *= T(2);",
      "}",
      "",
      "vertex VertexOut main_vert(uint vid [[vertex_id]]) {",
      "    return VertexOut{float4(float(vid))};",
      "}",
      "",
      "fragment half4 main_frag(VertexOut in [[stage_in]]) {",
      "    return half4(in.pos);",
      "}",
      "",
      "[[mesh]] mesh void main_mesh(uint tid [[thread_position_in_grid]]) {",
      "}",
      "",
      "object void main_object(uint tid [[thread_position_in_grid]]) {",
      "}",
    ].join("\n");

    const entries = parseMetalEntryPoints(metalSource);
    assert.deepEqual(
      entries.map((e) => ({ name: e.name, stage: e.stage, line: e.line })),
      [
        { name: "vec_add", stage: "kernel", line: 11 },
        { name: "templated_scale", stage: "kernel", line: 22 },
        { name: "main_vert", stage: "vertex", line: 28 },
        { name: "main_frag", stage: "fragment", line: 32 },
        { name: "main_mesh", stage: "mesh", line: 36 },
        { name: "main_object", stage: "object", line: 39 },
      ]
    );

    assert.deepEqual(entries[0].buffers, [
      { name: "inp", index: 0 },
      { name: "out", index: 1 },
    ]);
    assert.deepEqual(entries[1].buffers, [{ name: "data", index: 0 }]);
  });

  it("ignores non-entrypoint occurrences of stage keywords in variables or member access", () => {
    const snippet = [
      "struct Params { int kernel; int vertex; };",
      "void helper(Params p) {",
      "    int x = p.kernel + p.vertex;",
      "    (void)x;",
      "}",
      "kernel void real_kernel(device float* a [[buffer(0)]]) {",
      "    a[0] = 1.0f;",
      "}",
    ].join("\n");

    const entries = parseMetalEntryPoints(snippet);
    assert.equal(entries.length, 1);
    assert.equal(entries[0].name, "real_kernel");
    assert.equal(entries[0].stage, "kernel");
    assert.equal(entries[0].line, 5);
  });
  it("handles C++14 digit separators, unclosed single-line quotes, masked buffer comments, and host_name attributes", () => {
    const snippet = [
      "constant uint kLimit = 1'000'000;",
      "constant uint kMask = 0xFF'AA;",
      "constant char broken = 'x",
      "kernel void after_unclosed_quote(",
      "    // device float* commented [[buffer(9)]],",
      "    device float* live_buf [[buffer(0)]],",
      "    uint gid [[thread_position_in_grid]]) {",
      "    live_buf[gid] = float(kLimit + kMask);",
      "}",
      "",
      'template [[host_name("add_f32")]]',
      "kernel void add<float>(device float* a [[buffer(0)]]);",
      "",
      'template kernel [[host_name("add_f16")]]',
      "void add<half>(device half* a [[buffer(0)]]);",
      "",
      "kernel void forward_decl_only(device float* a [[buffer(0)]]);",
    ].join("\n");

    const entries = parseMetalEntryPoints(snippet);
    assert.deepEqual(
      entries.map((e) => ({ name: e.name, buffers: e.buffers })),
      [
        { name: "after_unclosed_quote", buffers: [{ name: "live_buf", index: 0 }] },
        { name: "add_f32", buffers: [{ name: "a", index: 0 }] },
        { name: "add_f16", buffers: [{ name: "a", index: 0 }] },
      ]
    );
  });
});

describe("cleanSarifUri via parseSarif", () => {
  it("normalizes file://localhost, Windows drive file URIs, percent-encoded relative paths, and skips non-file schemes", () => {
    const sarif = {
      version: "2.1.0",
      runs: [
        {
          results: [
            {
              ruleId: "oob-read",
              message: { text: "a" },
              locations: [{ physicalLocation: { artifactLocation: { uri: "file://localhost/workspace/my%20shader.metal" }, region: { startLine: 1 } } }],
            },
            {
              ruleId: "oob-read",
              message: { text: "b" },
              locations: [{ physicalLocation: { artifactLocation: { uri: "file:///C:/workspace/my%20shader.metal" }, region: { startLine: 2 } } }],
            },
            {
              ruleId: "oob-read",
              message: { text: "c" },
              locations: [{ physicalLocation: { artifactLocation: { uri: "shaders/dir%20one/k.metal" }, region: { startLine: 3 } } }],
            },
            {
              ruleId: "oob-read",
              message: { text: "d" },
              locations: [{ physicalLocation: { artifactLocation: { uri: "https://example.com/a%20b.metal" }, region: { startLine: 4 } } }],
            },
          ],
        },
      ],
    };
    const findings = parseSarif(sarif);
    assert.deepEqual(
      findings.map((f) => f.file),
      [
        "/workspace/my shader.metal",
        "C:/workspace/my shader.metal",
        "shaders/dir one/k.metal",
        "https://example.com/a%20b.metal",
      ]
    );
  });
});

describe("patch parsing and application", () => {
  it("parses deleted lines starting with '-- ' and empty stripped context lines in unified diffs", () => {
    const diff = [
      "--- a/shaders/test.metal",
      "+++ b/shaders/test.metal",
      "@@ -1,4 +1,4 @@",
      " // header",
      "",
      "--- old comment",
      "+// new comment",
      " }",
    ].join("\n");
    const edits = parseUnifiedDiff(diff);
    assert.deepEqual(edits, [
      {
        startLine: 3,
        deleteCount: 1,
        newLines: ["// new comment"],
        file: "shaders/test.metal",
      },
    ]);
  });

  it("blocks AIR IR patches even when structured edits are present, and rejects edits targeting another file", () => {
    const airStructuredPatch = parsePatchOutput({
      summary: "replace load",
      edits: [
        { start_line: 2, delete_count: 1, new_lines: ["  %v = load float, ptr %p, align 4"] },
      ],
    });
    assert.ok(airStructuredPatch);
    assert.equal(airStructuredPatch.isAirDiff, true);
    assert.deepEqual(
      resolvePatchEditsForDocument(airStructuredPatch, "line1\nline2\n", {
        isAirDocument: false,
        documentPath: "/workspace/shaders/a.metal",
        workspaceRoots: ["/workspace"],
      }),
      []
    );
    assert.equal(
      resolvePatchEditsForDocument(airStructuredPatch, "line1\nline2\n", {
        isAirDocument: true,
        documentPath: "/workspace/shaders/a.ll",
        workspaceRoots: ["/workspace"],
      }).length,
      1
    );

    const wrongFilePatch = parsePatchOutput({
      summary: "fix other file",
      src: "shaders/b.metal:2",
      edits: [
        { start_line: 2, delete_count: 1, new_lines: ["  x = 1;"], file: "shaders/b.metal" },
      ],
    });
    assert.ok(wrongFilePatch);
    assert.deepEqual(
      resolvePatchEditsForDocument(wrongFilePatch, "a\nb\n", {
        documentPath: "/workspace/shaders/a.metal",
        workspaceRoots: ["/workspace"],
      }),
      []
    );
    assert.equal(
      resolvePatchEditsForDocument(wrongFilePatch, "a\nb\n", {
        documentPath: "/workspace/shaders/b.metal",
        workspaceRoots: ["/workspace"],
      }).length,
      1
    );
  });

  it("parses unified diff hunks and applies exact edits", () => {
    const original = [
      "kernel void oob_kernel(device const float* inp [[buffer(0)]],",
      "                       device float* out [[buffer(1)]],",
      "                       constant uint& n [[buffer(2)]],",
      "                       uint gid [[thread_position_in_grid]]) {",
      "    out[gid] = inp[gid + 1];",
      "}",
      "",
    ].join("\n");

    const unified = [
      "--- a/shaders/oob.metal",
      "+++ b/shaders/oob.metal",
      "@@ -4,3 +4,5 @@",
      "                        uint gid [[thread_position_in_grid]]) {",
      "-    out[gid] = inp[gid + 1];",
      "+    if (gid + 1 < n) {",
      "+        out[gid] = inp[gid + 1];",
      "+    }",
      " }",
    ].join("\n");

    const edits = parseUnifiedDiff(unified);
    assert.equal(edits.length, 1);
    assert.deepEqual(edits[0], {
      startLine: 5,
      deleteCount: 1,
      newLines: [
        "    if (gid + 1 < n) {",
        "        out[gid] = inp[gid + 1];",
        "    }",
      ],
      file: "shaders/oob.metal",
    });

    const patched = applyTextPatchEdits(original, edits);
    assert.equal(
      patched,
      [
        "kernel void oob_kernel(device const float* inp [[buffer(0)]],",
        "                       device float* out [[buffer(1)]],",
        "                       constant uint& n [[buffer(2)]],",
        "                       uint gid [[thread_position_in_grid]]) {",
        "    if (gid + 1 < n) {",
        "        out[gid] = inp[gid + 1];",
        "    }",
        "}",
        "",
      ].join("\n")
    );
  });

  it("handles pure insertions, pure deletions, and structured JSON edits", () => {
    const original = "line1\nline2\nline3\nline4\n";
    const patch = parsePatchOutput({
      kind: "barrier",
      summary: "insert threadgroup_barrier before read",
      edits: [
        { start_line: 3, delete_count: 0, new_lines: ["threadgroup_barrier(mem_flags::mem_threadgroup);"] },
        { line: 4, end_line: 4, replacement: "" },
      ],
    });
    assert.ok(patch);
    assert.equal(patch.edits.length, 2);

    const patched = applyTextPatchEdits(original, patch.edits);
    assert.equal(
      patched,
      "line1\nline2\nthreadgroup_barrier(mem_flags::mem_threadgroup);\nline3\n"
    );
  });

  it("refuses to splice AIR IR diffs into .metal files, but resolves them for .ll files", () => {
    const patch = parsePatchOutput({
      kind: "barrier",
      summary: "insert threadgroup_barrier(mem_flags::mem_threadgroup) before AIR line 3",
      diff: [
        "  store float %v, float addrspace(3)* %p, align 4",
        "+ tail call void @air.wg.barrier(i32 2, i32 1)",
        "  %x = load float, float addrspace(3)* %q, align 4",
      ],
      verified_by_stage_b: true,
    });
    assert.ok(patch);
    assert.equal(patch.isAirDiff, true);

    const metalText = "kernel void k() {\n    shared[tid] = 1.0f;\n    out[tid] = shared[tid ^ 1];\n}\n";
    assert.deepEqual(
      resolvePatchEditsForDocument(patch, metalText, { fallbackLine: 2, isAirDocument: false }),
      []
    );

    const airText = [
      "define void @k() {",
      "  store float %v, float addrspace(3)* %p, align 4",
      "  %x = load float, float addrspace(3)* %q, align 4",
      "  ret void",
      "}",
      "",
    ].join("\n");
    const airEdits = resolvePatchEditsForDocument(patch, airText, {
      fallbackLine: 3,
      isAirDocument: true,
    });
    assert.equal(airEdits.length, 1);
    const patchedAir = applyTextPatchEdits(airText, airEdits);
    assert.ok(patchedAir.includes("tail call void @air.wg.barrier(i32 2, i32 1)"));
  });

  it("rejects out-of-range and overlapping edits safely", () => {
    assert.throws(() =>
      applyTextPatchEdits("a\nb\n", [{ startLine: 5, deleteCount: 1, newLines: ["x"] }])
    );
    assert.throws(() =>
      applyTextPatchEdits("a\nb\nc\n", [
        { startLine: 1, deleteCount: 2, newLines: ["x"] },
        { startLine: 2, deleteCount: 1, newLines: ["y"] },
      ])
    );
  });
});

describe("formatHoverMarkdown", () => {
  it("formats tier badge, witness threadgroup/lane/offset, Lean verification, and patch preview", () => {
    const md = formatHoverMarkdown({
      tier: "definite",
      kind: "race",
      kernel: "tile_reduce",
      message: "data race on threadgroup buffer without barrier",
      file: "shaders/reduce.metal",
      line: 34,
      airLine: 142,
      cwe: "CWE-362",
      address: "threadgroup[0]+16",
      offset: 16,
      thread: { threadgroup: [0, 0, 0], thread: [0, 0, 0] },
      otherThread: { threadgroup: [0, 0, 0], thread: [1, 0, 0] },
      leanVerified: true,
      leanStatus: "verified (airlean-check)",
      patch: {
        kind: "barrier",
        summary: "insert threadgroup_barrier(mem_flags::mem_threadgroup)",
        diff: ["+ threadgroup_barrier(mem_flags::mem_threadgroup);"],
        edits: [],
        verifiedByStageB: true,
      },
    });

    assert.match(md, /\*\*AIRLean \[DEFINITE\]\*\* `race` · `CWE-362`/);
    assert.match(md, /\*\*Kernel:\*\* `tile_reduce`/);
    assert.match(md, /\*\*Witness threadgroup:\*\* `\(0, 0, 0\)` · \*\*lane\/thread:\*\* `\(0, 0, 0\)`/);
    assert.match(md, /\*\*Partner threadgroup:\*\* `\(0, 0, 0\)` · \*\*lane\/thread:\*\* `\(1, 0, 0\)`/);
    assert.match(md, /\*\*Address:\*\* `threadgroup\[0\]\+16`/);
    assert.match(md, /\*\*Offset:\*\* `16`/);
    assert.match(md, /\*\*AIR line:\*\* `142`/);
    assert.match(md, /\*\*Lean Verification:\*\* Verified — verified \(airlean-check\)/);
    assert.match(md, /\*\*Suggested Fix:\*\* insert threadgroup_barrier\(mem_flags::mem_threadgroup\)/);
    assert.match(md, /```diff/);
  });
});
