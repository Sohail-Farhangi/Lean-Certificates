module

import all Katznelson
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean Elab Command

/- Multiple modules can emit a proof of the same equation or congruence
lemma. Reconcile the raw module rows with the declarations in the merged
environment. These checks are in addition to the kernel replay. -/
private def certifyInventory (env : Environment) (nModules : Nat) : IO (Nat × Nat × Nat × Nat) := do
  let isOurs (m : Name) : Bool :=
    [`Katznelson,`Covers,`Revision,`NilBohr,`Szemeredi,`Witness,`Palomar].any (fun p => p.isPrefixOf m)
  let mut entries := 0
  let mut modules := 0
  let mut names : NameSet := {}
  let mut other : NameSet := {}
  let mut skipped : NameSet := {}
  let mut used : NameSet := {}
  let mut privates := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if !isOurs m then continue
    modules := modules + 1
    for ci in data.constants do
      let n := ci.name
      entries := entries + 1
      let some j := env.getModuleIdxFor? n
        | throw <| IO.userError s!"Missing module for {n}"
      let owner := env.allImportedModuleNames[j.toNat]!
      let isShared := !isOurs owner
      if names.contains n || isShared || owner != m then
        let some (.thmInfo first) := env.find? n
          | throw <| IO.userError s!"Collision with a non-theorem at {n}"
        let .thmInfo thisOne := ci
          | throw <| IO.userError s!"Not a theorem: {n} in {m}"
        unless first.levelParams == thisOne.levelParams && first.all == thisOne.all &&
               first.type == thisOne.type && first.value == thisOne.value do
          throw <| IO.userError s!"Repeated theorem differs at {n} in {m}"
      if isShared then other := other.insert n
      if !names.contains n && !isShared && isPrivateName n then privates := privates + 1
      names := names.insert n
      if ci.isUnsafe || ci.isPartial then
        unless (n.toString.endsWith "._unsafe_rec" || n.toString.endsWith ".ctorIdx._impl") &&
            !skipped.contains n && !isShared do
          throw <| IO.userError s!"Unexpected compiler implementation {n}"
        skipped := skipped.insert n
      else
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {n}"
        for c in ci.getUsedConstantsAsSet do used := used.insert c
  unless modules == nModules do throw <| IO.userError s!"Expected {nModules} modules, found {modules}"
  for n in skipped do
    if used.contains n then throw <| IO.userError s!"Proof or definition refers to compiler implementation {n}"
  let repeatCount := entries - names.size
  let projectCount := names.size - other.size
  IO.println s!"Inventory: {modules} modules; {entries} rows; {repeatCount} repeats; {other.size} external shared names."
  IO.println s!"Project: {projectCount} names; {privates} private; {skipped.size} compiler implementations, none referenced."
  return (projectCount, privates, entries - skipped.size, skipped.size)


/- Check the transitive kernel dependencies of the project declarations,
including private declarations exported through proof bodies. -/
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut privateChecked : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some modName := env.allImportedModuleNames[idx.toNat]? then
        if modName == `Katznelson then
          let unexpected := (← collectAxioms name).filter fun axiomName ↦ !allowed.contains axiomName
          unless unexpected.isEmpty do
            throwError "Unexpected axioms of {name}: {unexpected}"
          checked := checked + 1
          if Lean.isPrivateName name then
            privateChecked := privateChecked + 1
  unless checked > 0 && privateChecked > 0 do
    throwError "Missing project declarations or private proof declarations"
  let (distinct,priv,_,_) ← certifyInventory env 1
  unless distinct == checked && priv == privateChecked do
    throwError "Audit disagrees with module inventory"
  logInfo m!"Checked {checked} declarations, including {privateChecked} private names. Permitted axioms only."
