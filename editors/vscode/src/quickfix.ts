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
  // Apply from bottom to top so ranges never shift against one another
  const ordered = [...edits].sort((a, b) => b.startLine - a.startLine);

  for (const edit of ordered) {
    const zeroStart = Math.max(0, edit.startLine - 1);
    const eol = document.eol === vscode.EndOfLine.CRLF ? "\r\n" : "\n";

    if (edit.deleteCount === 0) {
      const insertLine = Math.min(zeroStart, document.lineCount);
      const pos =
        insertLine >= document.lineCount
          ? new vscode.Position(document.lineCount, 0)
          : new vscode.Position(insertLine, 0);
      const text = edit.newLines.length > 0 ? `${edit.newLines.join(eol)}${eol}` : "";
      wsEdit.insert(uri, pos, text);
      continue;
    }

    const lastRemovedLine = Math.min(document.lineCount - 1, zeroStart + edit.deleteCount - 1);
    const startPos = new vscode.Position(zeroStart, 0);
    let endPos: vscode.Position;
    let replacement: string;

    if (lastRemovedLine + 1 < document.lineCount) {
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
        const edits = resolvePatchEditsForDocument(finding.patch, document.getText(), {
          fallbackLine: finding.line,
          isAirDocument: document.fileName.endsWith(".ll"),
        });

        if (edits.length > 0) {
          const action = new vscode.CodeAction(
            `AIRLean: ${finding.patch.summary}`,
            vscode.CodeActionKind.QuickFix
          );
          action.diagnostics = [diag];
          action.isPreferred = Boolean(finding.patch.verifiedByStageB);
          action.edit = buildWorkspaceEdit(document.uri, document, edits);
          actions.push(action);
          continue;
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
