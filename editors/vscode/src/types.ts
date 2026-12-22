export type FindingTier = "definite" | "confirmed" | "suspect";

export type DiagnosticSeverityLevel = "error" | "warning" | "info";

export type Vec3 = [number, number, number];

export interface WitnessThread {
  threadgroup: Vec3;
  thread: Vec3;
}

export interface TextPatchEdit {
  /** 1-based start line in the original document (inclusive). */
  startLine: number;
  /** Number of original lines to remove starting at `startLine` (0 for pure insertion before `startLine`). */
  deleteCount: number;
  /** Replacement lines to insert (empty array deletes `deleteCount` lines). */
  newLines: string[];
  /** Optional target file path associated with this edit. */
  file?: string;
}

export interface AdvisoryPatch {
  kind?: string;
  summary: string;
  src?: string;
  diff: string[];
  edits: TextPatchEdit[];
  verifiedByStageB?: boolean;
  isAirDiff?: boolean;
}

export interface AirleanFinding {
  tier: FindingTier;
  kind: string;
  kernel: string;
  message: string;
  src?: string;
  file?: string;
  /** 1-based source line number when source location is known. */
  line?: number;
  /** 1-based source column number when known. */
  column?: number;
  /** 1-based AIR (.ll) line number when known. */
  airLine?: number;
  fingerprint?: string;
  group?: number;
  cwe?: string;
  securitySeverity?: string;
  address?: string;
  offset?: number | string;
  thread?: WitnessThread;
  otherThread?: WitnessThread;
  leanVerified?: boolean;
  leanStatus?: string;
  suppressed?: string;
  dispatchOrigin?: string;
  patch?: AdvisoryPatch;
  details?: Record<string, unknown>;
}

export type MetalStage = "kernel" | "vertex" | "fragment" | "mesh" | "object";

export interface MetalBufferParam {
  name: string;
  index: number;
}

export interface MetalEntryPoint {
  name: string;
  stage: MetalStage;
  /** 0-based line index of the stage qualifier. */
  line: number;
  /** 0-based character offset of the stage qualifier on `line`. */
  startCharacter: number;
  /** 0-based line index where the declaration header ends. */
  endLine: number;
  /** 0-based character offset where the declaration header ends. */
  endCharacter: number;
  buffers: MetalBufferParam[];
}

export interface ParsedSourceLocation {
  file: string;
  line: number;
  column?: number;
}
