module

public import Lean

/-!
# Memory-bounded elaboration of a large Lean file

A command-line helper, separate from the proof. Uses Lean's own header
processor and top-level command elaborator. Wait for and report the
diagnostics in batches, keeping one continuous parser and command state.
The proof imports only Mathlib. No local proof object is loaded here.

Adapted from Lean.Elab.Frontend / Lean.Language.Lean, Lean 4.36.0-rc1,
Copyright (c) Microsoft Corporation. Apache-2.0.
-/
@[expose] public section
open Lean Lean.Elab

def reportBatch (opts : Options) (msgs : MessageLog)
    (tasks : Array (Language.SnapshotTask Language.SnapshotTree)) : IO Bool := do
  let diagnostics ← Language.Snapshot.Diagnostics.ofMessageLog msgs
  let tree := Language.SnapshotTree.mk { diagnostics } tasks
  tree.runAndReport opts false {}

/-- The input is a fixed file, and imports are restricted to Mathlib.
The initializer call is the one Lean uses for imported elaborators.
It is not part of the input or of its reconstructed proof environment. -/
unsafe def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw <| IO.userError "Run with no arguments"
  initSearchPath (← findSysroot)
  let file := "PartialMixing.lean"
  let options := ({} : Options).setBool `warningAsError true
  let options := Elab.async.set options true
  let options := Lean.internal.cmdlineSnapshots.set options true
  let ictx := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, ps, logs) ← Parser.parseHeader ictx
  unless HeaderSyntax.isModule header && (HeaderSyntax.imports header).all (fun i => (`Mathlib).isPrefixOf i.module || (`Init).isPrefixOf i.module) do
    throw <| IO.userError "Expected a module with only Mathlib imports"
  enableInitializersExecution
  let (env, logs) ← processHeader header options logs ictx
    (mainModule := `PartialMixing)
  if ← reportBatch options logs #[] then throw <| IO.userError "Import failed"
  let mut st : Frontend.State :=
    { parserState := ps, commandState := Command.mkState env {} options, cmdPos := ps.pos }
  let mut batch : Array (Language.SnapshotTask Language.SnapshotTree) := #[]
  let mut logs : MessageLog := {}
  let mut failed := false
  let mut count := 0
  let mut next := 0
  let mut cmds : Array Syntax := #[]
  repeat
    let s := st.commandState
    let scope := s.scopes.head!
    let (cmd, ps, parserMessages) := Parser.parseCommand ictx {env := s.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls} st.parserState {}
    let done := Parser.isTerminalCommand cmd
    let finalCmds := if done then cmds else #[]
    let action := Frontend.runCommandElabM do
      Command.elabCommandTopLevel cmd
      if done then Command.runModuleLintersAsync finalCmds
    let clear := {s with messages := {}, snapshotTasks := #[], codeQualityEntryTasks := #[], traceState := {}}
    let (_, st') ← (action.run {inputCtx := ictx}).run {st with
      commandState := clear, parserState := ps, cmdPos := st.parserState.pos}
    st := st'
    cmds := cmds.push cmd
    batch := batch ++ st.commandState.snapshotTasks
    logs := logs ++ parserMessages ++ st.commandState.messages
    count := count + 1
    if done || count % 128 == 0 then
      let b ← reportBatch options logs batch
      failed := failed || b
      batch := #[]
      logs := {}
      let lineNo := (ictx.fileMap.toPosition ps.pos).line
      if lineNo ≥ next || done || b then
        IO.println s!"Checked through line {lineNo} ({count} commands); errors so far: {failed}"
        (← IO.getStdout).flush
        next := lineNo + 5000
    if done then break
  if failed then throw <| IO.userError "Elaboration failed"
  let env := st.commandState.env
  for name in [`PMix.theoremA,
      `PMix.Lebesgue.theoremA_completed,
      `PMix.Fixed.theoremB,
      `PMix.Fixed.equalityB,
      `PMix.Lebesgue.theoremB_completed,
      `PMix.Lebesgue.theoremB_pressure_completed,
      `PMix.Fixed.theoremC,
      `PMix.Lebesgue.theoremC_completed,
      `PMix.Fixed.Prism.explicitConstant,
      `PMix.Submission.theoremA,
      `PMix.Submission.theoremB,
      `PMix.Submission.theoremC] do
    let some (.thmInfo _) := env.find? name
      | throw <| IO.userError s!"Missing theorem {name}"
  writeModule env "PartialMixing.olean"
  IO.println "Wrote PartialMixing.olean"
