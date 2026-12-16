module
import all Glasner
import Lean.Util.FoldConsts

open Lean Elab Command

/- Look through the actual declarations, not just the list of imports. The
external libraries cannot refer back to this project. -/
set_option maxHeartbeats 2000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut pending := [`Katznelson.Glasner.glasner]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail
    if seen.contains name then continue
    let some idx := env.getModuleIdxFor? name | continue
    let some modName := env.allImportedModuleNames[idx.toNat]? | continue
    unless (`Glasner).isPrefixOf modName || (`NilBohr).isPrefixOf modName ||
        (`Katznelson).isPrefixOf modName do continue
    let some ci := env.find? name | throwError "Missing declaration {name}"
    seen := seen.insert name
    for dep in ci.getUsedConstantsAsSet do
      if !seen.contains dep then pending := dep :: pending
  for n in [`Katznelson.Glasner.signal, `Katznelson.Tower.real_word,
      `Katznelson.Tower.hit_simple, `Katznelson.finite_sphere] do
    unless seen.contains n do throwError "Missing proof dependency: {n}"
    logInfo m!"Verified proof dependency: {n}"
  if seen.contains `Katznelson.FiniteRotation.finite_rotations then
    throwError "Proof unexpectedly uses the discrete finite rotation theorem"
