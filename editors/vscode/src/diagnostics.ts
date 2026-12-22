import { execFile } from "child_process";
import * as fs from "fs";
import * as path from "path";
import * as vscode from "vscode";
import {
  parseAirleanJson,
  parseFindingsDocument,
  parseMetalEntryPoints,
  parsePatchOutput,
  severityForTier,
} from "./parser";
import { AdvisoryPatch, AirleanFinding, MetalBufferParam } from "./types";

export const DIAGNOSTIC_SOURCE = "AIRLean";
const DOCS_FINDINGS_URL = "https://github.com/qwopqwop200/AIRLean/blob/main/docs/findings.md";

interface ExecResult {
  exitCode: number;
  stdout: string;
  stderr: string;
}

function runCli(executable: string, args: string[], cwd?: string): Promise<ExecResult> {
  return new Promise((resolve, reject) => {
    execFile(
      executable,
      args,
      {
        cwd,
        maxBuffer: 16 * 1024 * 1024,
        timeout: 120_000,
      },
      (error, stdout, stderr) => {
        if (!error) {
          resolve({ exitCode: 0, stdout, stderr });
          return;
        }
        const errObj = error as NodeJS.ErrnoException & { code?: number | string };
        if (typeof errObj.code === "number") {
          resolve({ exitCode: errObj.code, stdout, stderr });
          return;
        }
        reject(error);
      }
    );
  });
}

function normalizeFileKey(fsPath: string): string {
  return path.normalize(path.resolve(fsPath));
}

function toVscodeSeverity(tier: AirleanFinding["tier"]): vscode.DiagnosticSeverity {
  const level = severityForTier(tier);
  if (level === "error") {
    return vscode.DiagnosticSeverity.Error;
  }
  if (level === "warning") {
    return vscode.DiagnosticSeverity.Warning;
  }
  return vscode.DiagnosticSeverity.Information;
}

function resolveFindingFilePath(findingFile: string, baseDir?: string): string | undefined {
  if (!findingFile || findingFile.startsWith("<")) {
    return undefined;
  }
  if (path.isAbsolute(findingFile)) {
    return normalizeFileKey(findingFile);
  }
  const candidates: string[] = [];
  const folders = vscode.workspace.workspaceFolders ?? [];
  for (const folder of folders) {
    candidates.push(path.resolve(folder.uri.fsPath, findingFile));
  }
  if (baseDir) {
    candidates.push(path.resolve(baseDir, findingFile));
  }
  for (const cand of candidates) {
    if (fs.existsSync(cand)) {
      return normalizeFileKey(cand);
    }
  }
  return candidates[0] ? normalizeFileKey(candidates[0]) : undefined;
}

interface StoredEntry {
  finding: AirleanFinding;
  diagnostic: vscode.Diagnostic;
}

export class AirleanDiagnosticsManager implements vscode.Disposable {
  private readonly collection: vscode.DiagnosticCollection;
  private readonly output: vscode.OutputChannel;
  private readonly findingsBySource = new Map<string, { baseDir?: string; findings: AirleanFinding[] }>();
  private readonly entriesByFile = new Map<string, StoredEntry[]>();
  private watchers: vscode.FileSystemWatcher[] = [];
  private readonly disposables: vscode.Disposable[] = [];

  constructor(output: vscode.OutputChannel) {
    this.output = output;
    this.collection = vscode.languages.createDiagnosticCollection("airlean");
    this.disposables.push(this.collection);
  }

  public getConfiguration(): vscode.WorkspaceConfiguration {
    return vscode.workspace.getConfiguration("airlean");
  }

  public getExecutablePath(): string {
    const raw = this.getConfiguration().get<unknown>("executablePath");
    return typeof raw === "string" && raw.trim() ? raw.trim() : "airlean";
  }

  public getFindingsGlobs(): string[] {
    const fallback = ["**/findings.json", "**/*.sarif", "**/*.sarif.json"];
    const raw = this.getConfiguration().get<unknown>("findingsPaths");
    if (!Array.isArray(raw)) {
      return fallback;
    }
    return raw.filter((item): item is string => typeof item === "string" && item.trim().length > 0);
  }

  public getExtraArgs(): string[] {
    const raw = this.getConfiguration().get<unknown>("extraArgs");
    if (!Array.isArray(raw)) {
      return [];
    }
    return raw.filter((item): item is string => typeof item === "string" && item.length > 0);
  }

  public getFindingsForUri(uri: vscode.Uri): AirleanFinding[] {
    const entries = this.entriesByFile.get(normalizeFileKey(uri.fsPath)) ?? [];
    return entries.map((e) => e.finding);
  }

  public getFindingsAtPosition(uri: vscode.Uri, lineZeroBased: number): AirleanFinding[] {
    const entries = this.entriesByFile.get(normalizeFileKey(uri.fsPath)) ?? [];
    return entries
      .filter((e) => e.diagnostic.range.start.line <= lineZeroBased && lineZeroBased <= e.diagnostic.range.end.line)
      .map((e) => e.finding);
  }

  public getFindingForDiagnostic(
    uri: vscode.Uri,
    diagnostic: vscode.Diagnostic
  ): AirleanFinding | undefined {
    const entries = this.entriesByFile.get(normalizeFileKey(uri.fsPath)) ?? [];
    const exact = entries.find((e) => e.diagnostic === diagnostic);
    if (exact) {
      return exact.finding;
    }
    const matched = entries.find(
      (e) =>
        e.diagnostic.range.isEqual(diagnostic.range) &&
        e.diagnostic.message === diagnostic.message &&
        e.diagnostic.source === diagnostic.source
    );
    return matched?.finding;
  }

  public setFindingsForSource(sourceId: string, findings: AirleanFinding[], baseDir?: string): void {
    this.findingsBySource.set(sourceId, { baseDir, findings });
    this.rebuildDiagnostics();
  }

  public clearSource(sourceId: string): void {
    if (this.findingsBySource.delete(sourceId)) {
      this.rebuildDiagnostics();
    }
  }

  public async loadFindingsFile(uri: vscode.Uri): Promise<number> {
    const sourceKey = normalizeFileKey(uri.fsPath);
    try {
      const content = await fs.promises.readFile(uri.fsPath, "utf8");
      const findings = parseFindingsDocument(content);
      this.setFindingsForSource(sourceKey, findings, path.dirname(uri.fsPath));
      this.output.appendLine(`Loaded ${findings.length} AIRLean finding(s) from ${uri.fsPath}`);
      return findings.length;
    } catch (err) {
      this.clearSource(sourceKey);
      const msg = err instanceof Error ? err.message : String(err);
      this.output.appendLine(`Failed to load findings from ${uri.fsPath}: ${msg}`);
      return 0;
    }
  }

  public async loadWorkspaceFindings(): Promise<number> {
    const globs = this.getFindingsGlobs();
    const seen = new Set<string>();
    let total = 0;

    for (const pattern of globs) {
      const uris = await vscode.workspace.findFiles(pattern, "**/node_modules/**", 50);
      for (const uri of uris) {
        const key = normalizeFileKey(uri.fsPath);
        if (seen.has(key)) {
          continue;
        }
        seen.add(key);
        total += await this.loadFindingsFile(uri);
      }
    }
    return total;
  }

  public refreshWatchers(): void {
    for (const watcher of this.watchers) {
      watcher.dispose();
    }
    this.watchers = [];

    const rawAutoWatch = this.getConfiguration().get<unknown>("autoWatch");
    const autoWatch = typeof rawAutoWatch === "boolean" ? rawAutoWatch : true;
    if (!autoWatch) {
      return;
    }

    for (const pattern of this.getFindingsGlobs()) {
      const watcher = vscode.workspace.createFileSystemWatcher(pattern);
      watcher.onDidCreate((uri) => {
        void this.loadFindingsFile(uri);
      });
      watcher.onDidChange((uri) => {
        void this.loadFindingsFile(uri);
      });
      watcher.onDidDelete((uri) => {
        this.clearSource(normalizeFileKey(uri.fsPath));
      });
      this.watchers.push(watcher);
    }
  }

  public async runKernelCheck(
    uri: vscode.Uri,
    kernelName?: string,
    bufferHints?: MetalBufferParam[]
  ): Promise<AirleanFinding[]> {
    const filePath = uri.fsPath;
    const cfg = this.getConfiguration();
    const executable = this.getExecutablePath();
    const extraArgs = this.getExtraArgs();
    const rawGrid = cfg.get<unknown>("defaultGrid");
    const defaultGrid = typeof rawGrid === "string" && rawGrid.trim() ? rawGrid.trim() : "64";
    const rawTg = cfg.get<unknown>("defaultThreadgroup");
    const defaultTg = typeof rawTg === "string" && rawTg.trim() ? rawTg.trim() : "32";
    const workspaceFolder = vscode.workspace.getWorkspaceFolder(uri);
    const cwd = workspaceFolder?.uri.fsPath ?? path.dirname(filePath);

    let targetKernel = kernelName;
    let buffers = bufferHints;
    if (!targetKernel || !buffers) {
      try {
        const text = await fs.promises.readFile(filePath, "utf8");
        const entries = parseMetalEntryPoints(text);
        if (!targetKernel && entries.length > 0) {
          targetKernel = entries[0].name;
        }
        if (!buffers && targetKernel) {
          buffers = entries.find((e) => e.name === targetKernel)?.buffers ?? [];
        }
      } catch {
        buffers = buffers ?? [];
      }
    }

    const args: string[] = ["kernel", filePath, "--json", "-"];
    const hasSpecArg = extraArgs.some((a) => a === "--spec" || a.startsWith("--spec="));
    const companionSpec = path.join(
      path.dirname(filePath),
      `${path.basename(filePath, path.extname(filePath))}.airlean.json`
    );
    const useCompanionSpec = !hasSpecArg && fs.existsSync(companionSpec);

    if (useCompanionSpec) {
      args.push("--spec", companionSpec);
    }
    if (targetKernel && !extraArgs.some((a) => a === "--kernel" || a.startsWith("--kernel="))) {
      args.push("--kernel", targetKernel);
    }
    let effectiveGrid = defaultGrid;
    for (let i = 0; i < extraArgs.length; i += 1) {
      const arg = extraArgs[i];
      if (arg === "--grid" && i + 1 < extraArgs.length) {
        effectiveGrid = extraArgs[i + 1];
        i += 1;
      } else if (arg.startsWith("--grid=")) {
        effectiveGrid = arg.slice("--grid=".length);
      }
    }
    const hasGridArg = extraArgs.some((a) => a === "--grid" || a.startsWith("--grid="));
    if (!useCompanionSpec && !hasSpecArg && !hasGridArg) {
      args.push("--grid", defaultGrid);
    }
    if (
      !useCompanionSpec &&
      !hasSpecArg &&
      !extraArgs.some((a) => a === "--threadgroup" || a.startsWith("--threadgroup="))
    ) {
      args.push("--threadgroup", defaultTg);
    }
    if (
      !useCompanionSpec &&
      !hasSpecArg &&
      !extraArgs.some((a) => a === "--buf" || a.startsWith("--buf=")) &&
      buffers &&
      buffers.length > 0
    ) {
      const bufGrid = effectiveGrid.trim() || defaultGrid;
      for (const buf of buffers) {
        args.push("--buf", `${buf.name}=${bufGrid}:float32`);
      }
    }
    args.push(...extraArgs);

    this.output.appendLine(`$ ${executable} ${args.join(" ")}`);
    const result = await runCli(executable, args, cwd);
    if (result.stderr.trim()) {
      this.output.appendLine(result.stderr.trim());
    }

    if (result.stdout.trim()) {
      try {
        const parsed = parseAirleanJson(result.stdout);
        // Ensure findings without an explicit file path anchor to the checked Metal file
        const normalized = parsed.map((f) => ({
          ...f,
          file: f.file ?? filePath,
        }));
        const sourceId = `kernel:${normalizeFileKey(filePath)}:${targetKernel ?? "*"}`;
        this.setFindingsForSource(sourceId, normalized, cwd);
        return normalized;
      } catch (parseErr) {
        this.output.appendLine(
          `Could not parse JSON output from airlean kernel (exit ${result.exitCode}): ${String(parseErr)}`
        );
      }
    }

    if (result.exitCode !== 0 && result.exitCode !== 1) {
      const detail = result.stderr.trim() || `airlean kernel exited with code ${result.exitCode}`;
      throw new Error(detail);
    }
    return [];
  }

  public async runExplainPatch(
    finding: AirleanFinding,
    cwd?: string
  ): Promise<AdvisoryPatch | null> {
    if (finding.patch) {
      return finding.patch;
    }
    const details = finding.details ?? {};
    const recording =
      typeof details.recording === "string"
        ? details.recording
        : typeof details.rec === "string"
        ? details.rec
        : undefined;
    if (!recording || recording.startsWith("-")) {
      return null;
    }

    const args = ["explain", "--patch", "--json", "-"];
    if (finding.fingerprint) {
      args.push(`--fingerprint=${finding.fingerprint}`);
    } else if (
      typeof details.seq === "number" &&
      Number.isInteger(details.seq) &&
      details.seq >= 0
    ) {
      args.push("--seq", String(details.seq));
    } else {
      return null;
    }
    args.push("--", recording);

    const executable = this.getExecutablePath();
    this.output.appendLine(`$ ${executable} ${args.join(" ")}`);
    const result = await runCli(executable, args, cwd);
    if (result.stderr.trim()) {
      this.output.appendLine(result.stderr.trim());
    }
    if (!result.stdout.trim()) {
      return null;
    }
    return parsePatchOutput(result.stdout);
  }

  private rebuildDiagnostics(): void {
    this.collection.clear();
    this.entriesByFile.clear();

    const grouped = new Map<string, StoredEntry[]>();
    const dedup = new Set<string>();

    for (const { baseDir, findings } of this.findingsBySource.values()) {
      for (const finding of findings) {
        if (!finding.file) {
          continue;
        }
        const resolvedPath = resolveFindingFilePath(finding.file, baseDir);
        if (!resolvedPath) {
          continue;
        }

        const dedupKey = [
          resolvedPath,
          finding.fingerprint ?? "",
          finding.tier,
          finding.kind,
          finding.kernel,
          finding.line ?? 0,
          finding.airLine ?? 0,
          finding.message,
        ].join("\0");
        if (dedup.has(dedupKey)) {
          continue;
        }
        dedup.add(dedupKey);

        const zeroLine = Math.max(0, (finding.line ?? 1) - 1);
        const zeroCol = Math.max(0, (finding.column ?? 1) - 1);
        const range = new vscode.Range(zeroLine, zeroCol, zeroLine, Math.max(zeroCol + 1, 200));

        const prefix = finding.suppressed ? "[SUPPRESSED] " : "";
        const diagMessage = `${prefix}[${finding.tier.toUpperCase()}] ${finding.kind} in ${finding.kernel}: ${finding.message}`;
        const diag = new vscode.Diagnostic(range, diagMessage, toVscodeSeverity(finding.tier));
        diag.source = DIAGNOSTIC_SOURCE;
        diag.code = {
          value: finding.kind,
          target: vscode.Uri.parse(DOCS_FINDINGS_URL),
        };
        if (finding.suppressed) {
          diag.tags = [vscode.DiagnosticTag.Unnecessary];
        }

        const list = grouped.get(resolvedPath) ?? [];
        list.push({ finding, diagnostic: diag });
        grouped.set(resolvedPath, list);
      }
    }

    for (const [filePath, entries] of grouped.entries()) {
      this.entriesByFile.set(filePath, entries);
      this.collection.set(
        vscode.Uri.file(filePath),
        entries.map((e) => e.diagnostic)
      );
    }
  }

  public dispose(): void {
    for (const watcher of this.watchers) {
      watcher.dispose();
    }
    this.watchers = [];
    for (const d of this.disposables) {
      d.dispose();
    }
  }
}
