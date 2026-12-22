import * as vscode from "vscode";
import { parseMetalEntryPoints } from "./parser";
import { MetalBufferParam, MetalStage } from "./types";

export interface CheckKernelCommandArg {
  uri: vscode.Uri;
  kernelName: string;
  stage: MetalStage;
  buffers: MetalBufferParam[];
}

export class AirleanCodeLensProvider implements vscode.CodeLensProvider {
  public provideCodeLenses(document: vscode.TextDocument): vscode.CodeLens[] {
    const entries = parseMetalEntryPoints(document.getText());
    return entries.map((entry) => {
      const range = new vscode.Range(
        entry.line,
        entry.startCharacter,
        entry.line,
        entry.startCharacter
      );
      const arg: CheckKernelCommandArg = {
        uri: document.uri,
        kernelName: entry.name,
        stage: entry.stage,
        buffers: entry.buffers,
      };
      return new vscode.CodeLens(range, {
        title: "$(shield) Check with AIRLean",
        tooltip: `Run AIRLean on ${entry.stage} function '${entry.name}'`,
        command: "airlean.checkKernel",
        arguments: [arg],
      });
    });
  }
}
