import * as path from "path";
import * as vscode from "vscode";
import { AirleanCodeLensProvider, CheckKernelCommandArg } from "./codelens";
import { AirleanDiagnosticsManager } from "./diagnostics";
import { AirleanHoverProvider } from "./hover";
import { parseMetalEntryPoints, resolvePatchEditsForDocument } from "./parser";
import { AirleanQuickFixProvider, ApplyPatchCommandArg, buildWorkspaceEdit } from "./quickfix";

const METAL_SELECTOR: vscode.DocumentSelector = [
  { language: "metal", scheme: "untitled" },
  { scheme: "file", pattern: "**/*.metal" },
];

export function activate(context: vscode.ExtensionContext): void {
  const output = vscode.window.createOutputChannel("AIRLean");
  const diagnostics = new AirleanDiagnosticsManager(output);

  context.subscriptions.push(output, diagnostics);

  context.subscriptions.push(
    vscode.languages.registerCodeLensProvider(METAL_SELECTOR, new AirleanCodeLensProvider()),
    vscode.languages.registerHoverProvider(METAL_SELECTOR, new AirleanHoverProvider(diagnostics)),
    vscode.languages.registerCodeActionsProvider(
      METAL_SELECTOR,
      new AirleanQuickFixProvider(diagnostics),
      { providedCodeActionKinds: AirleanQuickFixProvider.providedCodeActionKinds }
    )
  );

  context.subscriptions.push(
    vscode.commands.registerCommand(
      "airlean.checkKernel",
      async (arg?: CheckKernelCommandArg) => {
        const editor = vscode.window.activeTextEditor;
        const uri = arg?.uri ?? editor?.document.uri;
        if (!uri) {
          void vscode.window.showWarningMessage("AIRLean: Open a .metal file to check a kernel.");
          return;
        }

        let kernelName = arg?.kernelName;
        let buffers = arg?.buffers;

        if (!kernelName && editor && editor.document.uri.fsPath === uri.fsPath) {
          const entries = parseMetalEntryPoints(editor.document.getText());
          if (entries.length === 1) {
            kernelName = entries[0].name;
            buffers = entries[0].buffers;
          } else if (entries.length > 1) {
            const picked = await vscode.window.showQuickPick(
              entries.map((e) => ({
                label: e.name,
                description: `${e.stage} (line ${e.line + 1})`,
                entry: e,
              })),
              { placeHolder: "Select a Metal entry point to check with AIRLean" }
            );
            if (!picked) {
              return;
            }
            kernelName = picked.entry.name;
            buffers = picked.entry.buffers;
          }
        }

        await vscode.window.withProgress(
          {
            location: vscode.ProgressLocation.Notification,
            title: kernelName
              ? `AIRLean: Checking kernel '${kernelName}'...`
              : `AIRLean: Checking ${path.basename(uri.fsPath)}...`,
            cancellable: false,
          },
          async () => {
            try {
              const findings = await diagnostics.runKernelCheck(uri, kernelName, buffers);
              if (findings.length === 0) {
                void vscode.window.showInformationMessage(
                  `AIRLean: No findings for ${kernelName ?? path.basename(uri.fsPath)}.`
                );
              } else {
                void vscode.window.showWarningMessage(
                  `AIRLean: Found ${findings.length} issue(s) in ${kernelName ?? path.basename(uri.fsPath)}.`
                );
              }
            } catch (err) {
              const msg = err instanceof Error ? err.message : String(err);
              output.show(true);
              void vscode.window.showErrorMessage(`AIRLean check failed: ${msg}`);
            }
          }
        );
      }
    )
  );

  context.subscriptions.push(
    vscode.commands.registerCommand("airlean.checkFile", async (uriArg?: vscode.Uri) => {
      const uri = uriArg ?? vscode.window.activeTextEditor?.document.uri;
      if (!uri) {
        void vscode.window.showWarningMessage("AIRLean: Open a .metal file to check.");
        return;
      }

      const doc = await vscode.workspace.openTextDocument(uri);
      const entries = parseMetalEntryPoints(doc.getText());
      if (entries.length === 0) {
        void vscode.window.showInformationMessage(
          `AIRLean: No Metal entry points found in ${path.basename(uri.fsPath)}.`
        );
        return;
      }

      await vscode.window.withProgress(
        {
          location: vscode.ProgressLocation.Notification,
          title: `AIRLean: Checking ${entries.length} entry point(s) in ${path.basename(uri.fsPath)}...`,
          cancellable: false,
        },
        async () => {
          let totalFindings = 0;
          let failed = 0;
          for (const entry of entries) {
            try {
              const findings = await diagnostics.runKernelCheck(uri, entry.name, entry.buffers);
              totalFindings += findings.length;
            } catch (err) {
              failed += 1;
              const msg = err instanceof Error ? err.message : String(err);
              output.appendLine(`Error checking ${entry.name}: ${msg}`);
            }
          }
          if (failed > 0) {
            output.show(true);
            void vscode.window.showWarningMessage(
              `AIRLean: Checked ${entries.length - failed}/${entries.length} entry points (${totalFindings} finding(s), ${failed} error(s)). See AIRLean output.`
            );
          } else if (totalFindings === 0) {
            void vscode.window.showInformationMessage(
              `AIRLean: No findings across ${entries.length} entry point(s).`
            );
          } else {
            void vscode.window.showWarningMessage(
              `AIRLean: Found ${totalFindings} issue(s) across ${entries.length} entry point(s).`
            );
          }
        }
      );
    })
  );

  context.subscriptions.push(
    vscode.commands.registerCommand("airlean.loadFindings", async (uriArg?: vscode.Uri) => {
      let targetUri = uriArg;
      if (!targetUri) {
        const picked = await vscode.window.showOpenDialog({
          canSelectFiles: true,
          canSelectFolders: false,
          canSelectMany: false,
          filters: {
            "AIRLean Findings / SARIF": ["json", "sarif"],
          },
          openLabel: "Load AIRLean Findings",
        });
        if (!picked || picked.length === 0) {
          return;
        }
        targetUri = picked[0];
      }

      const count = await diagnostics.loadFindingsFile(targetUri);
      void vscode.window.showInformationMessage(
        `AIRLean: Loaded ${count} finding(s) from ${path.basename(targetUri.fsPath)}.`
      );
    })
  );

  context.subscriptions.push(
    vscode.commands.registerCommand("airlean.applyPatch", async (arg?: ApplyPatchCommandArg) => {
      const editor = vscode.window.activeTextEditor;
      const uri = arg?.uri ?? editor?.document.uri;
      if (!uri) {
        void vscode.window.showWarningMessage("AIRLean: No active document to apply a patch.");
        return;
      }

      const doc = await vscode.workspace.openTextDocument(uri);
      let finding = arg?.finding;
      if (!finding && editor && editor.document.uri.fsPath === uri.fsPath) {
        const atLine = diagnostics.getFindingsAtPosition(uri, editor.selection.active.line);
        finding = atLine[0] ?? diagnostics.getFindingsForUri(uri)[0];
      }
      if (!finding) {
        void vscode.window.showInformationMessage("AIRLean: No finding found at the current cursor.");
        return;
      }

      const workspaceRoot = vscode.workspace.getWorkspaceFolder(uri)?.uri.fsPath;
      let patch = finding.patch ?? null;
      if (!patch) {
        try {
          patch = await diagnostics.runExplainPatch(finding, workspaceRoot);
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          output.appendLine(`AIRLean patch lookup failed: ${msg}`);
        }
      }

      if (!patch) {
        void vscode.window.showInformationMessage(
          `AIRLean: No automated patch available for ${finding.kind} in ${finding.kernel}.`
        );
        return;
      }

      const workspaceRoots = (vscode.workspace.workspaceFolders ?? []).map((f) => f.uri.fsPath);
      const edits = resolvePatchEditsForDocument(patch, doc.getText(), {
        fallbackLine: finding.line,
        isAirDocument: doc.fileName.endsWith(".ll"),
        documentPath: doc.uri.fsPath || doc.fileName,
        workspaceRoots,
      });

      if (edits.length > 0) {
        try {
          const wsEdit = buildWorkspaceEdit(uri, doc, edits);
          const applied = await vscode.workspace.applyEdit(wsEdit);
          if (applied) {
            void vscode.window.showInformationMessage(`AIRLean: Applied fix — ${patch.summary}`);
          } else {
            void vscode.window.showErrorMessage("AIRLean: Failed to apply workspace edit.");
          }
          return;
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          output.appendLine(`AIRLean patch could not be applied cleanly: ${msg}`);
        }
      }

      // AIR-level advisory patch: show diff in Output channel without corrupting .metal source
      output.appendLine(`--- Advisory patch for ${finding.kind} in ${finding.kernel} ---`);
      output.appendLine(patch.summary);
      for (const line of patch.diff) {
        output.appendLine(line);
      }
      output.show(true);
      void vscode.window.showInformationMessage(
        `AIRLean: Advisory AIR patch displayed in the AIRLean Output panel (${patch.summary}).`
      );
    })
  );

  context.subscriptions.push(
    vscode.workspace.onDidChangeConfiguration((e) => {
      if (e.affectsConfiguration("airlean")) {
        diagnostics.refreshWatchers();
        void diagnostics.loadWorkspaceFindings();
      }
    })
  );

  diagnostics.refreshWatchers();
  void diagnostics.loadWorkspaceFindings();
}

export function deactivate(): void {
  // All resources are cleaned up via context.subscriptions.
}
