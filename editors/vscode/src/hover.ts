import * as vscode from "vscode";
import { AirleanDiagnosticsManager } from "./diagnostics";
import { formatHoverMarkdown } from "./parser";

export class AirleanHoverProvider implements vscode.HoverProvider {
  constructor(private readonly diagnostics: AirleanDiagnosticsManager) {}

  public provideHover(
    document: vscode.TextDocument,
    position: vscode.Position
  ): vscode.Hover | undefined {
    const findings = this.diagnostics.getFindingsAtPosition(document.uri, position.line);
    if (findings.length === 0) {
      return undefined;
    }

    const contents = findings.map((finding) => {
      const md = new vscode.MarkdownString(formatHoverMarkdown(finding));
      md.isTrusted = false;
      md.supportHtml = false;
      return md;
    });

    const lineRange = document.lineAt(position.line).range;
    return new vscode.Hover(contents, lineRange);
  }
}
