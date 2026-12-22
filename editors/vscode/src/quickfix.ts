import * as vscode from "vscode";
import { AirleanDiagnosticsManager, DIAGNOSTIC_SOURCE } from "./diagnostics";
import { resolvePatchEditsForDocument } from "./parser";
import { AirleanFinding, TextPatchEdit } from "./types";

export interface ApplyPatchCommandArg {
  uri: vscode.Uri;
  finding: AirleanFinding;
}

export function buildWorkspaceEdit(
  uri: vscode.Uri,
  document: vscode.TextDocument,
  edits: TextPatchEdit[]
): vscode.WorkspaceEdit {
  const wsEdit = new vscode.WorkspaceEdit();
  if (edits.length === 0) {
    return wsEdit;
  }

  const lineCount = document.lineCount;
  const ascending = [...edits].sort((a, b) => a.startLine - b.startLine);
  for (let i = 0; i < ascending.length; i += 1) {
    const e = ascending[i];
    if (
      !Number.isInteger(e.startLine) ||
      !Number.isInteger(e.deleteCount) ||
      e.startLine < 1 ||
      e.deleteCount < 0
    ) {
      throw new Error(`Invalid patch edit bounds: startLine=${e.startLine}, deleteCount=${e.deleteCount}`);
    }
    const zeroStart = e.startLine - 1;
    if (zeroStart > lineCount || zeroStart + e.deleteCount > lineCount) {
      throw new Error(
        `Patch edit out of range: line ${e.startLine}..${e.startLine + Math.max(e.deleteCount, 1) - 1} (file has ${lineCount} lines)`
      );
    }
    if (i > 0) {
      const prev = ascending[i - 1];
      const prevEnd = prev.startLine + prev.deleteCount - 1;
      if (
        (prev.deleteCount > 0 && e.startLine <= prevEnd) ||
        (prev.deleteCount === 0 && e.startLine === prev.startLine)
      ) {
        throw new Error(`Overlapping patch edits at line ${e.startLine}`);
      }
    }
  }

  // Apply from bottom to top so ranges never shift against one another
  const ordered = [...ascending].reverse();
  const eol = document.eol === vscode.EndOfLine.CRLF ? "\r\n" : "\n";

  for (const edit of ordered) {
    const zeroStart = edit.startLine - 1;

    if (edit.deleteCount === 0) {
      if (edit.newLines.length === 0) {
        continue;
      }
      if (lineCount === 0) {
        wsEdit.insert(uri, new vscode.Position(0, 0), edit.newLines.join(eol));
      } else if (zeroStart >= lineCount) {
        const lastLineObj = document.lineAt(lineCount - 1);
        wsEdit.insert(uri, lastLineObj.range.end, `${eol}${edit.newLines.join(eol)}`);
      } else {
        wsEdit.insert(uri, new vscode.Position(zeroStart, 0), `${edit.newLines.join(eol)}${eol}`);
      }
      continue;
    }

    const lastRemovedLine = zeroStart + edit.deleteCount - 1;
    const startPos = new vscode.Position(zeroStart, 0);
    let endPos: vscode.Position;
    let replacement: string;

    if (lastRemovedLine + 1 < lineCount) {
      endPos = new vscode.Position(lastRemovedLine + 1, 0);
      replacement = edit.newLines.length > 0 ? `${edit.newLines.join(eol)}${eol}` : "";
    } else {
      const lastLineObj = document.lineAt(lastRemovedLine);
      endPos = lastLineObj.range.end;
      replacement = edit.newLines.join(eol);
    }

    wsEdit.replace(uri, new vscode.Range(startPos, endPos), replacement);
  }

  return wsEdit;
}

export class AirleanQuickFixProvider implements vscode.CodeActionProvider {
  public static readonly providedCodeActionKinds = [vscode.CodeActionKind.QuickFix];

  constructor(private readonly diagnostics: AirleanDiagnosticsManager) {}

  public provideCodeActions(
    document: vscode.TextDocument,
    _range: vscode.Range,
    context: vscode.CodeActionContext
  ): vscode.CodeAction[] {
    const actions: vscode.CodeAction[] = [];

    for (const diag of context.diagnostics) {
      if (diag.source !== DIAGNOSTIC_SOURCE) {
        continue;
      }
      const finding = this.diagnostics.getFindingForDiagnostic(document.uri, diag);
      if (!finding) {
        continue;
      }

      if (finding.patch) {
        const workspaceRoots = (vscode.workspace.workspaceFolders ?? []).map((f) => f.uri.fsPath);
        const edits = resolvePatchEditsForDocument(finding.patch, document.getText(), {
          fallbackLine: finding.line,
          isAirDocument: document.fileName.endsWith(".ll"),
          documentPath: document.uri.fsPath || document.fileName,
          workspaceRoots,
        });

        if (edits.length > 0) {
          try {
            const wsEdit = buildWorkspaceEdit(document.uri, document, edits);
            const action = new vscode.CodeAction(
              `AIRLean: ${finding.patch.summary}`,
              vscode.CodeActionKind.QuickFix
            );
            action.diagnostics = [diag];
            action.isPreferred = Boolean(finding.patch.verifiedByStageB);
            action.edit = wsEdit;
            actions.push(action);
            continue;
          } catch {
            // Fall through to command-based inspection if patch bounds no longer match the buffer.
          }
        }
      }

      const commandArg: ApplyPatchCommandArg = {
        uri: document.uri,
        finding,
      };
      const title = finding.patch
        ? `AIRLean: Inspect / Apply Fix (${finding.patch.summary})`
        : `AIRLean: Apply Suggested Fix for ${finding.kind}`;
      const action = new vscode.CodeAction(title, vscode.CodeActionKind.QuickFix);
      action.diagnostics = [diag];
      action.command = {
        command: "airlean.applyPatch",
        title,
        arguments: [commandArg],
      };
      actions.push(action);
    }

    return actions;
  }
}
