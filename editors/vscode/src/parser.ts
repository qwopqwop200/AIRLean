import * as path from "path";
import {
  AdvisoryPatch,
  AirleanFinding,
  DiagnosticSeverityLevel,
  FindingTier,
  MetalBufferParam,
  MetalEntryPoint,
  MetalStage,
  ParsedSourceLocation,
  TextPatchEdit,
  Vec3,
  WitnessThread,
} from "./types";

const METAL_STAGES: ReadonlySet<string> = new Set<MetalStage>([
  "kernel",
  "vertex",
  "fragment",
  "mesh",
  "object",
]);

const NON_FUNC_NAME_KEYWORDS: ReadonlySet<string> = new Set([
  "void",
  "bool",
  "char",
  "short",
  "int",
  "long",
  "float",
  "half",
  "bfloat",
  "double",
  "unsigned",
  "signed",
  "const",
  "constexpr",
  "static",
  "inline",
  "struct",
  "class",
  "enum",
  "union",
  "typename",
  "template",
  "device",
  "constant",
  "thread",
  "threadgroup",
  "threadgroup_imageblock",
  "ray_data",
  "object_data",
  "return",
  "if",
  "for",
  "while",
  "switch",
  "using",
  "namespace",
  "typedef",
  "kernel",
  "vertex",
  "fragment",
  "mesh",
  "object",
]);

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function asString(value: unknown): string | undefined {
  return typeof value === "string" && value.length > 0 ? value : undefined;
}

function asPositiveInt(value: unknown): number | undefined {
  if (typeof value === "number" && Number.isInteger(value) && value > 0) {
    return value;
  }
  return undefined;
}

function asNonNegativeInt(value: unknown): number | undefined {
  if (typeof value === "number" && Number.isInteger(value) && value >= 0) {
    return value;
  }
  return undefined;
}

export function normalizeTier(raw: unknown, fallback: FindingTier = "suspect"): FindingTier {
  if (typeof raw === "string") {
    const lower = raw.trim().toLowerCase();
    if (lower === "definite" || lower === "confirmed" || lower === "suspect") {
      return lower;
    }
  }
  return fallback;
}

export function severityForTier(tier: FindingTier): DiagnosticSeverityLevel {
  return tier === "definite" || tier === "confirmed" ? "error" : "warning";
}

export function parseSrcLocation(src: string | undefined | null): ParsedSourceLocation | undefined {
  if (!src || typeof src !== "string") {
    return undefined;
  }
  const trimmed = src.trim();
  if (!trimmed || trimmed.startsWith("<")) {
    return undefined;
  }
  // Match path:line or path:line:col (tolerating Windows drive letters like C:\...)
  const match = /^(.+?):(\d+)(?::(\d+))?$/.exec(trimmed);
  if (!match) {
    return undefined;
  }
  const file = match[1].trim();
  const line = Number.parseInt(match[2], 10);
  const column = match[3] !== undefined ? Number.parseInt(match[3], 10) : undefined;
  if (!file || !Number.isInteger(line) || line < 1) {
    return undefined;
  }
  if (column !== undefined && (!Number.isInteger(column) || column < 1)) {
    return { file, line };
  }
  return column !== undefined ? { file, line, column } : { file, line };
}

function parseVec3(raw: unknown): Vec3 | undefined {
  if (Array.isArray(raw) && raw.length >= 1 && raw.length <= 3) {
    const nums = raw.map((x) => (typeof x === "number" ? x : Number.NaN));
    if (nums.every((n) => Number.isFinite(n))) {
      return [nums[0] ?? 0, nums[1] ?? 0, nums[2] ?? 0];
    }
  }
  if (typeof raw === "number" && Number.isFinite(raw)) {
    return [raw, 0, 0];
  }
  return undefined;
}

export function parseWitnessThread(raw: unknown): WitnessThread | undefined {
  if (Array.isArray(raw) && raw.length === 2) {
    const tg = parseVec3(raw[0]);
    const th = parseVec3(raw[1]);
    if (tg && th) {
      return { threadgroup: tg, thread: th };
    }
  }
  if (isRecord(raw)) {
    const tg = parseVec3(raw.threadgroup ?? raw.tg ?? [0, 0, 0]);
    const th = parseVec3(raw.thread ?? raw.lane ?? raw.tid);
    if (tg && th) {
      return { threadgroup: tg, thread: th };
    }
  }
  return undefined;
}

function parseThreadFromText(text: string): WitnessThread | undefined {
  const match =
    /thread\s*\((\d+),\s*(\d+),\s*(\d+)\)\s*(?:of|in)\s*threadgroup\s*\((\d+),\s*(\d+),\s*(\d+)\)/i.exec(
      text
    );
  if (!match) {
    return undefined;
  }
  return {
    threadgroup: [
      Number.parseInt(match[4], 10),
      Number.parseInt(match[5], 10),
      Number.parseInt(match[6], 10),
    ],
    thread: [
      Number.parseInt(match[1], 10),
      Number.parseInt(match[2], 10),
      Number.parseInt(match[3], 10),
    ],
  };
}

function extractOffset(
  address: string | undefined,
  details: Record<string, unknown> | undefined
): number | string | undefined {
  if (details) {
    if (typeof details.offset === "number" || typeof details.offset === "string") {
      return details.offset;
    }
    if (typeof details.byte_offset === "number" || typeof details.byte_offset === "string") {
      return details.byte_offset;
    }
    if (typeof details.word_offset === "number") {
      return `word ${details.word_offset}`;
    }
  }
  if (address) {
    const plusMatch = /\+\s*(0x[0-9a-fA-F]+|\d+)/.exec(address);
    if (plusMatch) {
      return plusMatch[1];
    }
  }
  return undefined;
}

function extractLeanStatus(
  tier: FindingTier,
  details: Record<string, unknown> | undefined
): { leanVerified?: boolean; leanStatus?: string } {
  if (!details) {
    return {};
  }
  const leanVal = asString(details.lean);
  const verdictVal = asString(details.verdict);
  const trustObj = isRecord(details.trust) ? details.trust : undefined;
  const decider = trustObj ? asString(trustObj.decider) : undefined;

  if (leanVal) {
    const lower = leanVal.toLowerCase();
    if (lower.startsWith("verified") || lower === "hazardcheck" || lower === "apicheck") {
      return { leanVerified: true, leanStatus: leanVal };
    }
    if (lower.startsWith("no checker") || lower.startsWith("refuted") || lower.startsWith("unchecked")) {
      return { leanVerified: false, leanStatus: leanVal };
    }
    return { leanVerified: tier === "definite" || tier === "confirmed", leanStatus: leanVal };
  }
  if (verdictVal && verdictVal.toLowerCase() === "lean") {
    return {
      leanVerified: true,
      leanStatus: decider ? `verified (${decider})` : "verified (lean verdictcheck)",
    };
  }
  if (decider) {
    return {
      leanVerified: tier === "definite" || tier === "confirmed",
      leanStatus: decider,
    };
  }
  return {};
}

function normalizeJsonFinding(
  raw: Record<string, unknown>,
  attachedPatch?: AdvisoryPatch | null
): AirleanFinding | undefined {
  const kind = asString(raw.kind) ?? asString(raw.ruleId);
  const message = asString(raw.message) ?? "";
  if (!kind && !message) {
    return undefined;
  }

  const tier = normalizeTier(raw.tier, "suspect");
  const kernel = asString(raw.kernel) ?? "<unknown>";
  const details = isRecord(raw.details) ? raw.details : undefined;
  const src = asString(raw.src);
  const parsedSrc = parseSrcLocation(src);

  const explicitFile = asString(raw.file);
  const file = parsedSrc?.file ?? explicitFile;
  const rawLine = asPositiveInt(raw.line);
  // In findings-v1.json, `line` is the AIR (.ll) line; source line comes from `src`.
  // If `src` is absent but `file` is explicitly provided, treat `raw.line` as source line.
  const line = parsedSrc?.line ?? (explicitFile ? rawLine : undefined);
  const column = parsedSrc?.column ?? asPositiveInt(raw.column);
  const airLine = asPositiveInt(raw.air_line) ?? (parsedSrc ? rawLine : (!explicitFile ? rawLine : undefined));

  const address = asString(raw.address) ?? (details ? asString(details.address) : undefined);
  const thread = parseWitnessThread(raw.thread) ?? (details ? parseWitnessThread(details.thread) : undefined);
  const otherThread =
    parseWitnessThread(raw.other_thread) ??
    (details ? parseWitnessThread(details.other_thread) : undefined);
  const offset = extractOffset(address, details);
  const { leanVerified, leanStatus } = extractLeanStatus(tier, details);

  const rawPatch =
    attachedPatch ??
    parsePatchOutput(raw.patch ?? raw.advisory_patch ?? details?.patch ?? details?.advisory_patch);

  return {
    tier,
    kind: kind ?? "unknown",
    kernel,
    message,
    src,
    file,
    line,
    column,
    airLine,
    fingerprint: asString(raw.fingerprint),
    group: asPositiveInt(raw.group),
    cwe: asString(raw.cwe) ?? (details ? asString(details.cwe) : undefined),
    securitySeverity:
      asString(raw.security_severity) ?? (details ? asString(details.security_severity) : undefined),
    address,
    offset,
    thread,
    otherThread,
    leanVerified,
    leanStatus,
    suppressed: asString(raw.suppressed) ?? (details ? asString(details.suppressed) : undefined),
    dispatchOrigin: asString(raw.dispatch_origin),
    patch: rawPatch ?? undefined,
    details,
  };
}

export function parseAirleanJson(input: string | unknown): AirleanFinding[] {
  const data = typeof input === "string" ? JSON.parse(input) : input;
  const out: AirleanFinding[] = [];

  if (Array.isArray(data)) {
    for (const item of data) {
      if (isRecord(item)) {
        const f = normalizeJsonFinding(item);
        if (f) {
          out.push(f);
        }
      }
    }
    return out;
  }

  if (!isRecord(data)) {
    return out;
  }

  // `airlean explain --json` single finding document
  if (data.schema === "airlean-explain" && isRecord(data.finding)) {
    const patch = parsePatchOutput(data.advisory_patch);
    const merged: Record<string, unknown> = {
      kernel: data.kernel,
      ...data.finding,
    };
    const f = normalizeJsonFinding(merged, patch);
    if (f) {
      out.push(f);
    }
    return out;
  }

  // `airlean kernel --batch` document
  if (data.schema === "airlean-kernel-batch" && Array.isArray(data.results)) {
    for (const entry of data.results) {
      if (isRecord(entry) && Array.isArray(entry.findings)) {
        for (const item of entry.findings) {
          if (isRecord(item)) {
            const f = normalizeJsonFinding(item);
            if (f) {
              out.push(f);
            }
          }
        }
      }
    }
    return out;
  }

  // Standard `findings-v1.json` or `{ findings: [...] }`
  if (Array.isArray(data.findings)) {
    for (const item of data.findings) {
      if (isRecord(item)) {
        const f = normalizeJsonFinding(item);
        if (f) {
          out.push(f);
        }
      }
    }
  }

  return out;
}

function cleanSarifUri(uri: string | undefined): string | undefined {
  if (!uri) {
    return undefined;
  }
  let cleaned = uri.trim();
  if (!cleaned) {
    return undefined;
  }
  if (/^file:\/\//i.test(cleaned)) {
    cleaned = cleaned.slice("file://".length);
    if (/^localhost\//i.test(cleaned)) {
      cleaned = cleaned.slice("localhost".length);
    }
    try {
      cleaned = decodeURIComponent(cleaned);
    } catch {
      // Keep raw string on malformed percent-encoding.
    }
    if (/^\/[A-Za-z]:[\\/]/.test(cleaned)) {
      cleaned = cleaned.slice(1);
    }
    return cleaned || undefined;
  }
  // Skip non-file URI schemes (e.g. https://, git://); allow single-letter Windows drives (C:\...)
  if (/^[A-Za-z][A-Za-z0-9+.-]+:/.test(cleaned)) {
    return cleaned;
  }
  try {
    cleaned = decodeURIComponent(cleaned);
  } catch {
    // Keep raw string on malformed percent-encoding.
  }
  return cleaned || undefined;
}

function inferTierFromSarif(
  props: Record<string, unknown> | undefined,
  level: string | undefined,
  message: string
): FindingTier {
  if (props && typeof props.tier === "string") {
    return normalizeTier(props.tier, "suspect");
  }
  const tagMatch = /^\[(DEFINITE|CONFIRMED|SUSPECT)\]/i.exec(message.trim());
  if (tagMatch) {
    return normalizeTier(tagMatch[1], "suspect");
  }
  if (level === "error") {
    return "confirmed";
  }
  return "suspect";
}

export function parseSarif(input: string | unknown): AirleanFinding[] {
  const data = typeof input === "string" ? JSON.parse(input) : input;
  if (!isRecord(data) || !Array.isArray(data.runs)) {
    return [];
  }

  const out: AirleanFinding[] = [];
  for (const run of data.runs) {
    if (!isRecord(run) || !Array.isArray(run.results)) {
      continue;
    }
    for (const res of run.results) {
      if (!isRecord(res)) {
        continue;
      }
      const props = isRecord(res.properties) ? res.properties : undefined;
      const msgObj = isRecord(res.message) ? res.message : undefined;
      const message = asString(msgObj?.text) ?? "";
      const level = asString(res.level);
      const tier = inferTierFromSarif(props, level, message);
      const kind = asString(res.ruleId) ?? "unknown";

      let file: string | undefined;
      let line: number | undefined;
      let column: number | undefined;
      let kernel = props ? asString(props.kernel) : undefined;

      if (Array.isArray(res.locations) && res.locations.length > 0 && isRecord(res.locations[0])) {
        const loc = res.locations[0];
        if (isRecord(loc.physicalLocation)) {
          const phys = loc.physicalLocation;
          if (isRecord(phys.artifactLocation)) {
            file = cleanSarifUri(asString(phys.artifactLocation.uri));
          }
          if (isRecord(phys.region)) {
            line = asPositiveInt(phys.region.startLine);
            column = asPositiveInt(phys.region.startColumn);
          }
        }
        if (!kernel && Array.isArray(loc.logicalLocations) && loc.logicalLocations.length > 0) {
          const logLoc = loc.logicalLocations[0];
          if (isRecord(logLoc)) {
            kernel = asString(logLoc.name);
          }
        }
      }

      const partialFps = isRecord(res.partialFingerprints) ? res.partialFingerprints : undefined;
      const fingerprint =
        (partialFps ? asString(partialFps["airlean/v2"]) : undefined) ??
        (partialFps ? asString(Object.values(partialFps)[0]) : undefined);

      let suppressed: string | undefined;
      if (Array.isArray(res.suppressions) && res.suppressions.length > 0 && isRecord(res.suppressions[0])) {
        suppressed = asString(res.suppressions[0].justification) ?? "suppressed";
      }

      const address = props ? asString(props.address) : undefined;
      const thread =
        (props ? parseWitnessThread(props.thread) : undefined) ?? parseThreadFromText(message);
      const otherThread = props ? parseWitnessThread(props.other_thread) : undefined;
      const offset = extractOffset(address, props);
      const { leanVerified, leanStatus } = extractLeanStatus(tier, props);
      const patch = props ? parsePatchOutput(props.patch ?? props.advisory_patch) : null;

      out.push({
        tier,
        kind,
        kernel: kernel ?? "<unknown>",
        message,
        src: file && line ? `${file}:${line}` : undefined,
        file,
        line,
        column,
        airLine: props ? asPositiveInt(props.air_line) : undefined,
        fingerprint,
        group: props ? asPositiveInt(props.group) : undefined,
        cwe: props ? asString(props.cwe) : undefined,
        securitySeverity: props ? asString(props["security-severity"]) : undefined,
        address,
        offset,
        thread,
        otherThread,
        leanVerified,
        leanStatus,
        suppressed,
        patch: patch ?? undefined,
        details: props,
      });
    }
  }
  return out;
}

export function parseFindingsDocument(content: string): AirleanFinding[] {
  const parsed: unknown = JSON.parse(content);
  if (isRecord(parsed) && Array.isArray(parsed.runs)) {
    return parseSarif(parsed);
  }
  return parseAirleanJson(parsed);
}

// --------------------------------------------------------------------------- Metal entry points

function isDigitSeparator(source: string, i: number): boolean {
  if (i <= 0 || i + 1 >= source.length || source[i] !== "'") {
    return false;
  }
  if (!/[0-9A-Fa-f]/.test(source[i - 1]) || !/[0-9A-Fa-f]/.test(source[i + 1])) {
    return false;
  }
  let k = i - 1;
  while (k > 0 && /[0-9A-Za-z_']/.test(source[k - 1])) {
    k -= 1;
  }
  return /[0-9]/.test(source[k]);
}

/**
 * Replace comments, string/char literals, and preprocessor directive lines with spaces
 * while keeping every `\n` in place so offsets and line numbers stay 1:1 with `source`.
 */
function maskMetalNonCode(source: string): string {
  const chars = source.split("");
  const n = chars.length;
  let i = 0;
  let atLineStart = true;

  while (i < n) {
    const ch = chars[i];
    const next = i + 1 < n ? chars[i + 1] : "";

    if (ch === "\n") {
      atLineStart = true;
      i += 1;
      continue;
    }

    // Preprocessor directive line (including backslash line continuations)
    if (atLineStart && ch === "#") {
      while (i < n) {
        if (chars[i] === "\\" && i + 1 < n && chars[i + 1] === "\n") {
          chars[i] = " ";
          i += 2; // preserve newline
          continue;
        }
        if (chars[i] === "\\" && i + 2 < n && chars[i + 1] === "\r" && chars[i + 2] === "\n") {
          chars[i] = " ";
          chars[i + 1] = " ";
          i += 3;
          continue;
        }
        if (chars[i] === "\n") {
          break;
        }
        chars[i] = " ";
        i += 1;
      }
      atLineStart = true;
      continue;
    }

    if (ch !== " " && ch !== "\t" && ch !== "\r") {
      atLineStart = false;
    }

    // Line comment
    if (ch === "/" && next === "/") {
      chars[i] = " ";
      chars[i + 1] = " ";
      i += 2;
      while (i < n && chars[i] !== "\n") {
        chars[i] = " ";
        i += 1;
      }
      continue;
    }

    // Block comment
    if (ch === "/" && next === "*") {
      chars[i] = " ";
      chars[i + 1] = " ";
      i += 2;
      while (i < n) {
        if (chars[i] === "*" && i + 1 < n && chars[i + 1] === "/") {
          chars[i] = " ";
          chars[i + 1] = " ";
          i += 2;
          break;
        }
        if (chars[i] !== "\n") {
          chars[i] = " ";
        }
        i += 1;
      }
      continue;
    }

    // String or char literal
    if (ch === '"' || ch === "'") {
      if (ch === "'" && isDigitSeparator(source, i)) {
        i += 1;
        continue;
      }
      const quote = ch;
      chars[i] = " ";
      i += 1;
      while (i < n) {
        if (chars[i] === "\\" && i + 1 < n) {
          chars[i] = " ";
          if (chars[i + 1] === "\r" && i + 2 < n && chars[i + 2] === "\n") {
            chars[i + 1] = " ";
            i += 3;
            continue;
          }
          if (chars[i + 1] !== "\n") {
            chars[i + 1] = " ";
          }
          i += 2;
          continue;
        }
        const cur = chars[i];
        if (cur === "\n") {
          break;
        }
        chars[i] = " ";
        i += 1;
        if (cur === quote) {
          break;
        }
      }
      continue;
    }

    i += 1;
  }

  return chars.join("");
}

function buildLineStarts(text: string): number[] {
  const starts = [0];
  for (let i = 0; i < text.length; i += 1) {
    if (text[i] === "\n") {
      starts.push(i + 1);
    }
  }
  return starts;
}

function offsetToPosition(offset: number, lineStarts: number[]): { line: number; character: number } {
  let lo = 0;
  let hi = lineStarts.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (lineStarts[mid] <= offset) {
      lo = mid + 1;
    } else {
      hi = mid - 1;
    }
  }
  const line = Math.max(0, hi);
  return { line, character: offset - lineStarts[line] };
}

function skipWhitespace(text: string, pos: number): number {
  let i = pos;
  while (i < text.length && /\s/.test(text[i])) {
    i += 1;
  }
  return i;
}

function skipMetalAttributes(text: string, pos: number): number {
  let i = skipWhitespace(text, pos);
  while (i + 1 < text.length && text[i] === "[" && text[i + 1] === "[") {
    let depth = 0;
    while (i < text.length) {
      if (text[i] === "[") {
        depth += 1;
      } else if (text[i] === "]") {
        depth -= 1;
        if (depth === 0) {
          i += 1;
          break;
        }
      }
      i += 1;
    }
    i = skipWhitespace(text, i);
  }
  return i;
}

function findMatchingDelim(text: string, openPos: number, openChar: string, closeChar: string): number {
  let depth = 0;
  for (let i = openPos; i < text.length; i += 1) {
    if (text[i] === openChar) {
      depth += 1;
    } else if (text[i] === closeChar) {
      depth -= 1;
      if (depth === 0) {
        return i;
      }
    }
  }
  return -1;
}

function parseBufferParams(paramText: string): MetalBufferParam[] {
  const out: MetalBufferParam[] = [];
  const regex = /\b([A-Za-z_][A-Za-z0-9_]*)\s*\[\[\s*buffer\s*\(\s*(\d+)\s*\)\s*\]\]/g;
  let match: RegExpExecArray | null;
  while ((match = regex.exec(paramText)) !== null) {
    out.push({
      name: match[1],
      index: Number.parseInt(match[2], 10),
    });
  }
  return out;
}

function extractFunctionNameFromHeader(header: string): string | undefined {
  // Strip any [[...]] attributes inside the return-type/name segment
  let cleaned = "";
  let i = 0;
  while (i < header.length) {
    if (i + 1 < header.length && header[i] === "[" && header[i + 1] === "[") {
      i = skipMetalAttributes(header, i);
      cleaned += " ";
      continue;
    }
    cleaned += header[i];
    i += 1;
  }

  cleaned = cleaned.trim();
  if (!cleaned) {
    return undefined;
  }

  // Strip trailing template argument list on explicit instantiation, e.g. `void add<float>`
  let end = cleaned.length;
  if (cleaned.endsWith(">")) {
    let depth = 0;
    for (let k = cleaned.length - 1; k >= 0; k -= 1) {
      if (cleaned[k] === ">") {
        depth += 1;
      } else if (cleaned[k] === "<") {
        depth -= 1;
        if (depth === 0) {
          end = k;
          break;
        }
      }
    }
  }

  const beforeTemplateArgs = cleaned.slice(0, end).trim();
  const nameMatch = /([A-Za-z_][A-Za-z0-9_]*)$/.exec(beforeTemplateArgs);
  if (!nameMatch) {
    return undefined;
  }
  const name = nameMatch[1];
  if (NON_FUNC_NAME_KEYWORDS.has(name)) {
    return undefined;
  }

  // Ensure a non-empty return type precedes the function name
  const returnTypePart = beforeTemplateArgs.slice(0, nameMatch.index).trim();
  if (!returnTypePart) {
    return undefined;
  }

  return name;
}

function findAttributeSpans(text: string): Array<[number, number]> {
  const spans: Array<[number, number]> = [];
  let i = 0;
  while (i + 1 < text.length) {
    if (text[i] === "[" && text[i + 1] === "[") {
      const start = i;
      let depth = 0;
      while (i < text.length) {
        if (text[i] === "[") {
          depth += 1;
        } else if (text[i] === "]") {
          depth -= 1;
          if (depth === 0) {
            i += 1;
            break;
          }
        }
        i += 1;
      }
      spans.push([start, i]);
      continue;
    }
    i += 1;
  }
  return spans;
}

function isInsideSpans(pos: number, spans: Array<[number, number]>): boolean {
  let lo = 0;
  let hi = spans.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    const [start, end] = spans[mid];
    if (pos < start) {
      hi = mid - 1;
    } else if (pos >= end) {
      lo = mid + 1;
    } else {
      return true;
    }
  }
  return false;
}

function extractHostName(
  masked: string,
  source: string,
  ranges: Array<[number, number]>
): string | undefined {
  const attrRe = /\[\[[^\]]*\bhost_name\s*\(([^)]*)\)[^\]]*\]\]/g;
  for (const [rangeStart, rangeEnd] of ranges) {
    if (rangeEnd <= rangeStart) {
      continue;
    }
    const maskedSlice = masked.slice(rangeStart, rangeEnd);
    attrRe.lastIndex = 0;
    let m: RegExpExecArray | null;
    while ((m = attrRe.exec(maskedSlice)) !== null) {
      const rawAttr = source.slice(rangeStart + m.index, rangeStart + m.index + m[0].length);
      const nameMatch = /\bhost_name\s*\(\s*"([^"\r\n]+)"\s*\)/.exec(rawAttr);
      if (nameMatch && nameMatch[1]) {
        return nameMatch[1];
      }
    }
  }
  return undefined;
}

export function parseMetalEntryPoints(source: string): MetalEntryPoint[] {
  const masked = maskMetalNonCode(source);
  const lineStarts = buildLineStarts(source);
  const attrSpans = findAttributeSpans(masked);
  const results: MetalEntryPoint[] = [];

  const stageRegex = /\b(kernel|vertex|fragment|mesh|object)\b/g;
  let match: RegExpExecArray | null;

  while ((match = stageRegex.exec(masked)) !== null) {
    const stage = match[1] as MetalStage;
    if (!METAL_STAGES.has(stage)) {
      continue;
    }
    const startIdx = match.index;

    // Ignore stage keywords inside `[[...]]` attributes (e.g. `[[mesh]]`)
    if (isInsideSpans(startIdx, attrSpans)) {
      continue;
    }

    // Reject member access or qualified identifier usage (`a.kernel`, `a->kernel`, `ns::kernel`)
    let prev = startIdx - 1;
    while (prev >= 0 && /\s/.test(masked[prev])) {
      prev -= 1;
    }
    if (prev >= 0) {
      const prevChar = masked[prev];
      if (prevChar === "." || prevChar === ":" || prevChar === "(" || prevChar === ",") {
        continue;
      }
      if (prevChar === ">" && prev > 0 && masked[prev - 1] === "-") {
        continue;
      }
    }

    // Scan from after the stage qualifier up to the opening `(` of the parameter list
    let cursor = skipMetalAttributes(masked, startIdx + stage.length);
    const headerStart = cursor;
    let angleDepth = 0;
    let openParen = -1;
    let aborted = false;

    while (cursor < masked.length) {
      const ch = masked[cursor];
      if (ch === "[" && cursor + 1 < masked.length && masked[cursor + 1] === "[") {
        cursor = skipMetalAttributes(masked, cursor);
        continue;
      }
      if (ch === "<") {
        angleDepth += 1;
      } else if (ch === ">") {
        angleDepth = Math.max(0, angleDepth - 1);
      } else if (ch === "(" && angleDepth === 0) {
        openParen = cursor;
        break;
      } else if ((ch === ";" || ch === "{" || ch === "}" || ch === "=") && angleDepth === 0) {
        aborted = true;
        break;
      }
      cursor += 1;
    }

    if (aborted || openParen === -1) {
      continue;
    }

    const headerSlice = masked.slice(headerStart, openParen);
    const name = extractFunctionNameFromHeader(headerSlice);
    if (!name) {
      continue;
    }

    const closeParen = findMatchingDelim(masked, openParen, "(", ")");
    if (closeParen === -1) {
      continue;
    }

    // After `)`, skip whitespace, `const`, and trailing `[[...]]` attributes; require `{`
    // (or `;` when preceded by `[[host_name(...)]]` explicit template instantiation).
    let afterParen = skipMetalAttributes(masked, closeParen + 1);
    if (masked.startsWith("const", afterParen) && !/[A-Za-z0-9_]/.test(masked[afterParen + 5] ?? "")) {
      afterParen = skipMetalAttributes(masked, afterParen + 5);
    }
    const terminator = masked[afterParen];
    let declStart = startIdx;
    while (declStart > 0) {
      const prevCh = masked[declStart - 1];
      if (prevCh === ";" || prevCh === "{" || prevCh === "}") {
        break;
      }
      declStart -= 1;
    }
    const hostName = extractHostName(masked, source, [
      [declStart, openParen],
      [closeParen + 1, afterParen],
    ]);
    const hasHostName = hostName !== undefined;
    if (terminator !== "{" && !(terminator === ";" && hasHostName)) {
      continue;
    }

    const startPos = offsetToPosition(startIdx, lineStarts);
    const endPos = offsetToPosition(afterParen, lineStarts);
    const buffers = parseBufferParams(masked.slice(openParen + 1, closeParen));

    results.push({
      name: hostName ?? name,
      stage,
      line: startPos.line,
      startCharacter: startPos.character,
      endLine: endPos.line,
      endCharacter: endPos.character,
      buffers,
    });

    stageRegex.lastIndex = afterParen + 1;
  }

  return results;
}

// --------------------------------------------------------------------------- Patch parsing

function normalizeDiffPath(rawPath: string): string | undefined {
  const trimmed = rawPath.trim().split("\t")[0].trim();
  if (!trimmed || trimmed === "/dev/null") {
    return undefined;
  }
  if (trimmed.startsWith("a/") || trimmed.startsWith("b/")) {
    return trimmed.slice(2);
  }
  return trimmed;
}

export function parseUnifiedDiff(diffText: string): TextPatchEdit[] {
  const lines = diffText.replace(/\r\n/g, "\n").split("\n");
  const edits: TextPatchEdit[] = [];
  let currentFile: string | undefined;
  let i = 0;

  while (i < lines.length) {
    const line = lines[i];
    if (line.startsWith("--- ")) {
      const nextLine = i + 1 < lines.length ? lines[i + 1] : "";
      if (nextLine.startsWith("+++ ")) {
        currentFile = normalizeDiffPath(nextLine.slice(4)) ?? normalizeDiffPath(line.slice(4));
        i += 2;
        continue;
      }
    }

    const hunkMatch = /^@@\s+-(\d+)(?:,(\d+))?\s+\+(\d+)(?:,(\d+))?\s+@@/.exec(line);
    if (!hunkMatch) {
      i += 1;
      continue;
    }

    const oldStart = Number.parseInt(hunkMatch[1], 10);
    const oldCount = hunkMatch[2] !== undefined ? Number.parseInt(hunkMatch[2], 10) : 1;
    const newCount = hunkMatch[4] !== undefined ? Number.parseInt(hunkMatch[4], 10) : 1;

    let curOldLine = oldStart === 0 && oldCount === 0 ? 1 : oldStart;
    let remainingOld = oldCount;
    let remainingNew = newCount;
    let pendingStart: number | null = null;
    let pendingDelete = 0;
    let pendingNew: string[] = [];

    const flushPending = (): void => {
      if (pendingStart !== null && (pendingDelete > 0 || pendingNew.length > 0)) {
        edits.push({
          startLine: pendingStart,
          deleteCount: pendingDelete,
          newLines: pendingNew,
          ...(currentFile ? { file: currentFile } : {}),
        });
      }
      pendingStart = null;
      pendingDelete = 0;
      pendingNew = [];
    };

    i += 1;
    while (i < lines.length && (remainingOld > 0 || remainingNew > 0)) {
      const hLine = lines[i];
      if (hLine.startsWith("@@") || hLine.startsWith("diff --git ")) {
        break;
      }
      if (hLine.startsWith("\\ No newline at end of file")) {
        i += 1;
        continue;
      }
      if (hLine.startsWith(" ") || (hLine === "" && remainingOld > 0 && remainingNew > 0)) {
        flushPending();
        curOldLine += 1;
        remainingOld -= 1;
        remainingNew -= 1;
        i += 1;
      } else if (hLine.startsWith("-")) {
        if (pendingStart === null) {
          pendingStart = curOldLine;
        }
        pendingDelete += 1;
        curOldLine += 1;
        remainingOld -= 1;
        i += 1;
      } else if (hLine.startsWith("+")) {
        if (pendingStart === null) {
          // Pure insertion after `oldStart` when oldCount === 0 (unless oldStart === 0 -> before line 1).
          pendingStart = oldCount === 0 && oldStart > 0 ? oldStart + 1 : curOldLine;
        }
        pendingNew.push(hLine.slice(1));
        remainingNew -= 1;
        i += 1;
      } else {
        // Treat unexpected blank trailing line at EOF of diff gracefully.
        break;
      }
    }
    flushPending();
  }

  return edits;
}

function parseStructuredEdit(raw: unknown): TextPatchEdit | undefined {
  if (!isRecord(raw)) {
    return undefined;
  }
  const startLine =
    asPositiveInt(raw.startLine) ?? asPositiveInt(raw.start_line) ?? asPositiveInt(raw.line);
  if (startLine === undefined) {
    return undefined;
  }

  let deleteCount =
    asNonNegativeInt(raw.deleteCount) ?? asNonNegativeInt(raw.delete_count);
  if (deleteCount === undefined) {
    const endLine = asPositiveInt(raw.endLine) ?? asPositiveInt(raw.end_line);
    if (endLine !== undefined && endLine >= startLine) {
      deleteCount = endLine - startLine + 1;
    } else {
      deleteCount = 1;
    }
  }

  let newLines: string[] | undefined;
  const rawNew = raw.newLines ?? raw.new_lines;
  if (Array.isArray(rawNew) && rawNew.every((x) => typeof x === "string")) {
    newLines = rawNew as string[];
  } else if (typeof raw.replacement === "string") {
    newLines = raw.replacement.length === 0 ? [] : raw.replacement.replace(/\r\n/g, "\n").split("\n");
  } else if (typeof raw.text === "string") {
    newLines = raw.text.length === 0 ? [] : raw.text.replace(/\r\n/g, "\n").split("\n");
  }
  if (!newLines) {
    return undefined;
  }

  const file = asString(raw.file);
  return {
    startLine,
    deleteCount,
    newLines,
    ...(file ? { file } : {}),
  };
}

function looksLikeAirIrDiff(diffLines: string[]): boolean {
  const joined = diffLines.join("\n");
  return (
    /@air\./.test(joined) ||
    /%airlean\.report\.patch\./.test(joined) ||
    /\b(?:icmp|getelementptr|alloca|addrspace\(\d+\)|phi\s+\w+|br\s+i1)\b/.test(joined) ||
    /\b(?:load|store)\s+(?:volatile\s+)?[^,\n]+,\s*(?:ptr|[^,\n]+\*)\s+[%@]/.test(joined) ||
    /,\s*align\s+\d+\b/.test(joined)
  );
}

export function parsePatchOutput(input: string | unknown): AdvisoryPatch | null {
  if (input === null || input === undefined) {
    return null;
  }

  if (typeof input === "string") {
    const trimmed = input.trim();
    if (!trimmed) {
      return null;
    }
    if (trimmed.startsWith("{") || trimmed.startsWith("[")) {
      try {
        return parsePatchOutput(JSON.parse(trimmed));
      } catch {
        // Fall through to raw diff parsing.
      }
    }
    const edits = parseUnifiedDiff(trimmed);
    const diffLines = trimmed.replace(/\r\n/g, "\n").split("\n");
    if (edits.length > 0) {
      return {
        summary: `Apply unified diff (${edits.length} ${edits.length === 1 ? "edit" : "edits"})`,
        diff: diffLines,
        edits,
        isAirDiff: looksLikeAirIrDiff(diffLines),
      };
    }
    return null;
  }

  if (!isRecord(input)) {
    return null;
  }

  // Unwrap `airlean explain --patch --json`
  if (input.schema === "airlean-explain") {
    return parsePatchOutput(input.advisory_patch);
  }

  const summary = asString(input.summary) ?? asString(input.title) ?? "Apply AIRLean suggested fix";
  const kind = asString(input.kind);
  const src = asString(input.src);
  const verifiedByStageB =
    typeof input.verified_by_stage_b === "boolean"
      ? input.verified_by_stage_b
      : typeof input.verifiedByStageB === "boolean"
      ? input.verifiedByStageB
      : undefined;

  let diff: string[] = [];
  if (Array.isArray(input.diff) && input.diff.every((x) => typeof x === "string")) {
    diff = input.diff as string[];
  } else if (typeof input.diff === "string") {
    diff = input.diff.replace(/\r\n/g, "\n").split("\n");
  } else if (typeof input.unified_diff === "string") {
    diff = input.unified_diff.replace(/\r\n/g, "\n").split("\n");
  }

  const edits: TextPatchEdit[] = [];
  if (Array.isArray(input.edits)) {
    for (const item of input.edits) {
      const parsed = parseStructuredEdit(item);
      if (parsed) {
        edits.push(parsed);
      }
    }
  }
  if (edits.length === 0 && diff.length > 0) {
    const unified = parseUnifiedDiff(diff.join("\n"));
    edits.push(...unified);
  }

  if (edits.length === 0 && diff.length === 0 && !asString(input.summary)) {
    return null;
  }

  const airCheckLines = [...diff, ...edits.flatMap((e) => e.newLines)];
  return {
    kind,
    summary,
    src,
    diff,
    edits,
    verifiedByStageB,
    isAirDiff: looksLikeAirIrDiff(airCheckLines),
  };
}

function normalizePathForCompare(p: string): string {
  const resolved = path.normalize(path.resolve(p));
  return process.platform === "win32" ? resolved.toLowerCase() : resolved;
}

function patchTargetMatchesDocument(
  targetPath: string,
  documentPath: string,
  workspaceRoots?: string[]
): boolean {
  const trimmed = targetPath.trim();
  if (!trimmed || trimmed.startsWith("<")) {
    return true;
  }
  const normDoc = normalizePathForCompare(documentPath);
  if (path.isAbsolute(trimmed) || /^[A-Za-z]:[\\/]/.test(trimmed)) {
    return normalizePathForCompare(trimmed) === normDoc;
  }
  if (workspaceRoots && workspaceRoots.length > 0) {
    return workspaceRoots.some((root) => normalizePathForCompare(path.resolve(root, trimmed)) === normDoc);
  }
  const relPosix = path.posix.normalize(trimmed.replace(/\\/g, "/")).replace(/^\.\//, "");
  if (!relPosix || relPosix === "." || relPosix.startsWith("../") || relPosix === "..") {
    return false;
  }
  const docPosix = normDoc.replace(/\\/g, "/");
  const targetCmp = process.platform === "win32" ? relPosix.toLowerCase() : relPosix;
  return docPosix === targetCmp || docPosix.endsWith(`/${targetCmp}`);
}

/**
 * Resolve concrete line edits for `documentText` from an `AdvisoryPatch`.
 * Uses explicit `patch.edits` / unified diff hunks when available; otherwise tries to match
 * context-anchored `airlean/report/patch.py` diff lines (`  ctx`, `- old`, `+ new`) near `fallbackLine`.
 * Never splices AIR IR instructions into a `.metal` file.
 */
export function resolvePatchEditsForDocument(
  patch: AdvisoryPatch,
  documentText: string,
  options?: {
    fallbackLine?: number;
    isAirDocument?: boolean;
    documentPath?: string;
    workspaceRoots?: string[];
  }
): TextPatchEdit[] {
  const isAirPatch =
    Boolean(patch.isAirDiff) ||
    looksLikeAirIrDiff([...patch.diff, ...patch.edits.flatMap((e) => e.newLines)]);
  if (isAirPatch && !options?.isAirDocument) {
    return [];
  }

  const documentPath = options?.documentPath;
  const workspaceRoots = options?.workspaceRoots;
  if (documentPath && patch.src) {
    const parsedSrc = parseSrcLocation(patch.src);
    const srcFile =
      parsedSrc?.file ??
      (patch.src.trim() && !patch.src.trim().startsWith("<") ? patch.src.trim() : undefined);
    if (srcFile && !patchTargetMatchesDocument(srcFile, documentPath, workspaceRoots)) {
      return [];
    }
  }

  const editsTargetDocument = (candidateEdits: TextPatchEdit[]): boolean => {
    if (!documentPath) {
      return true;
    }
    return candidateEdits.every(
      (e) => !e.file || patchTargetMatchesDocument(e.file, documentPath, workspaceRoots)
    );
  };

  if (patch.edits.length > 0) {
    return editsTargetDocument(patch.edits) ? patch.edits : [];
  }
  if (patch.diff.length === 0) {
    return [];
  }

  const unified = parseUnifiedDiff(patch.diff.join("\n"));
  if (unified.length > 0) {
    return editsTargetDocument(unified) ? unified : [];
  }

  // Context-anchored diff array from `airlean/report/patch.py`:
  // Each line starts with `"  "` (context), `"- "` (delete), or `"+ "` (add).
  const expectedOrig: string[] = [];
  const replacement: string[] = [];
  let hasChange = false;

  for (const rawLine of patch.diff) {
    if (rawLine.startsWith("- ")) {
      expectedOrig.push(rawLine.slice(2).trim());
      hasChange = true;
    } else if (rawLine.startsWith("+ ")) {
      replacement.push(rawLine.slice(2));
      hasChange = true;
    } else if (rawLine.startsWith("  ")) {
      const ctx = rawLine.slice(2);
      expectedOrig.push(ctx.trim());
      replacement.push(ctx);
    }
  }

  if (!hasChange || expectedOrig.length === 0) {
    return [];
  }

  const docLines = documentText.replace(/\r\n/g, "\n").split("\n");
  const candidates: number[] = [];
  for (let start = 0; start + expectedOrig.length <= docLines.length; start += 1) {
    let matches = true;
    for (let k = 0; k < expectedOrig.length; k += 1) {
      if (docLines[start + k].trim() !== expectedOrig[k]) {
        matches = false;
        break;
      }
    }
    if (matches) {
      candidates.push(start);
    }
  }

  if (candidates.length === 0) {
    return [];
  }

  const targetIdx = options?.fallbackLine ? Math.max(0, options.fallbackLine - 1) : 0;
  let best = candidates[0];
  let bestDist = Math.abs(best - targetIdx);
  for (const cand of candidates.slice(1)) {
    const dist = Math.abs(cand - targetIdx);
    if (dist < bestDist) {
      best = cand;
      bestDist = dist;
    }
  }

  // Preserve leading indentation of the first matched original line for inserted/replaced lines
  const indentMatch = /^(\s*)/.exec(docLines[best]);
  const baseIndent = indentMatch ? indentMatch[1] : "";
  const indentedReplacement = replacement.map((line) =>
    line.startsWith(baseIndent) ? line : `${baseIndent}${line}`
  );

  return [
    {
      startLine: best + 1,
      deleteCount: expectedOrig.length,
      newLines: indentedReplacement,
    },
  ];
}

export function applyTextPatchEdits(originalText: string, edits: TextPatchEdit[]): string {
  if (edits.length === 0) {
    return originalText;
  }

  const hasTrailingNewline = originalText.endsWith("\n");
  const normalized = originalText.replace(/\r\n/g, "\n");
  const rawLines = normalized.split("\n");
  const lines = hasTrailingNewline ? rawLines.slice(0, -1) : rawLines;

  // Validate bounds & check for overlaps on sorted ascending copy
  const ascending = [...edits].sort((a, b) => a.startLine - b.startLine);
  for (let i = 0; i < ascending.length; i += 1) {
    const e = ascending[i];
    if (e.startLine < 1 || e.deleteCount < 0) {
      throw new Error(`Invalid patch edit bounds: startLine=${e.startLine}, deleteCount=${e.deleteCount}`);
    }
    const zeroStart = e.startLine - 1;
    if (zeroStart > lines.length || zeroStart + e.deleteCount > lines.length) {
      throw new Error(
        `Patch edit out of range: line ${e.startLine}..${e.startLine + e.deleteCount - 1} (file has ${lines.length} lines)`
      );
    }
    if (i > 0) {
      const prev = ascending[i - 1];
      const prevEnd = prev.startLine + Math.max(prev.deleteCount, 0) - 1;
      if (prev.deleteCount > 0 && e.startLine <= prevEnd) {
        throw new Error(`Overlapping patch edits at line ${e.startLine}`);
      }
    }
  }

  // Apply from bottom to top so earlier line numbers remain stable
  const descending = [...ascending].reverse();
  const nextLines = [...lines];
  for (const e of descending) {
    nextLines.splice(e.startLine - 1, e.deleteCount, ...e.newLines);
  }

  const joined = nextLines.join("\n");
  return hasTrailingNewline ? `${joined}\n` : joined;
}

// --------------------------------------------------------------------------- Hover Markdown

function formatVec3(v: Vec3): string {
  return `(${v[0]}, ${v[1]}, ${v[2]})`;
}

export function formatHoverMarkdown(finding: AirleanFinding): string {
  const tierLabel = finding.tier.toUpperCase();
  const lines: string[] = [];

  const cweSuffix = finding.cwe ? ` · \`${finding.cwe}\`` : "";
  lines.push(`**AIRLean [${tierLabel}]** \`${finding.kind}\`${cweSuffix}`);
  lines.push("");
  lines.push(`**Kernel:** \`${finding.kernel}\``);

  if (finding.message) {
    lines.push("");
    lines.push(finding.message);
  }

  const witnessRows: string[] = [];
  if (finding.thread) {
    witnessRows.push(
      `- **Witness threadgroup:** \`${formatVec3(finding.thread.threadgroup)}\` · **lane/thread:** \`${formatVec3(finding.thread.thread)}\``
    );
  }
  if (finding.otherThread) {
    witnessRows.push(
      `- **Partner threadgroup:** \`${formatVec3(finding.otherThread.threadgroup)}\` · **lane/thread:** \`${formatVec3(finding.otherThread.thread)}\``
    );
  }
  if (finding.address) {
    witnessRows.push(`- **Address:** \`${finding.address}\``);
  }
  if (finding.offset !== undefined) {
    witnessRows.push(`- **Offset:** \`${finding.offset}\``);
  }
  if (finding.airLine !== undefined) {
    witnessRows.push(`- **AIR line:** \`${finding.airLine}\``);
  }

  if (witnessRows.length > 0) {
    lines.push("");
    lines.push("**Witness**");
    lines.push(...witnessRows);
  }

  lines.push("");
  if (finding.leanVerified === true) {
    const detail = finding.leanStatus ? ` — ${finding.leanStatus}` : "";
    lines.push(`**Lean Verification:** Verified${detail}`);
  } else if (finding.leanVerified === false) {
    const detail = finding.leanStatus ? ` (${finding.leanStatus})` : "";
    lines.push(`**Lean Verification:** Unverified${detail}`);
  } else if (finding.tier === "definite" || finding.tier === "confirmed") {
    lines.push("**Lean Verification:** Tier-guarded (`DEFINITE`/`CONFIRMED`)");
  } else {
    lines.push("**Lean Verification:** Advisory (`SUSPECT`)");
  }

  if (finding.suppressed) {
    lines.push("");
    lines.push(`*Suppressed:* ${finding.suppressed}`);
  }

  if (finding.patch) {
    lines.push("");
    lines.push(`**Suggested Fix:** ${finding.patch.summary}`);
    if (finding.patch.diff.length > 0) {
      lines.push("```diff");
      lines.push(...finding.patch.diff.slice(0, 16));
      lines.push("```");
    }
  }

  return lines.join("\n");
}
