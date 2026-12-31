module

public import Lean

@[expose] public section

/-!
# Local comparison of the two statements

Each file declares the same theorem name, so import them separately.
Reject any project-defined symbols in the published type. Finally ask
the kernel to accept a fresh proof of the challenge type using the
solution declaration. This script is outside the proof library.
-/

open Lean

def targets : List Name := [`PMix.Submission.theoremA, `PMix.Submission.theoremB, `PMix.Submission.theoremC]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let ch ← importModules #[{ module := `Palomar.Challenge, importAll := true }] {}
  let sol ← importModules #[{ module := `Palomar.Solution, importAll := true }] {}
  if ch.allImportedModuleNames.any (fun m =>
      (`PCoeff).isPrefixOf m || (`PMix).isPrefixOf m || (`IET).isPrefixOf m ||
        (`Mixing).isPrefixOf m || m == `PartialMixing || m == `Palomar.Solution) then
    throw (IO.userError "The challenge imported proof code")
  if sol.allImportedModuleNames.contains `Palomar.Challenge then
    throw (IO.userError "The solution imported the challenge")
  for target in targets do
    let some (.thmInfo a) := ch.find? target | throw (IO.userError "Missing challenge theorem")
    let some (.thmInfo b) := sol.find? target | throw (IO.userError "Missing solution theorem")
    unless a.levelParams.isEmpty && b.levelParams.isEmpty do
      throw (IO.userError "Unexpected universe parameters")
    for n in a.type.getUsedConstants do
      let some idx := ch.getModuleIdxFor? n | throw (IO.userError s!"Unknown symbol {n}")
      if ch.allImportedModuleNames[idx.toNat]? == some `Palomar.Challenge then
        throw (IO.userError s!"Challenge-specific symbol in target type {n}")
    unless Kernel.isDefEqGuarded sol {} a.type b.type do
      throw (IO.userError "The target types differ")
    let witness : TheoremVal := {
      name := `Compared ++ target
      levelParams := []
      type := a.type
      value := .const target []
    }
    match sol.toKernelEnv.addDeclCore 0 0 (.thmDecl witness) none with
    | .ok _ => IO.println s!"Kernel accepted {target} at the independent challenge type."
    | .error e => throw (IO.userError (← e.toMessageData {} |>.toString))
