module

public import Lean

@[expose] public section

/-!
# Verification of the paths to the stated results

Load the two local umbrella modules with bodies. Check dependencies in both
types and values. This is additional inspection, not a substitute for the
kernel replay or the axiom audit. The module whitelist delimits where to
stop the traversal; it has no effect on what the kernel checks.
-/
open Lean

def localModule (m : Name) : Bool :=
  (`PCoeff).isPrefixOf m || (`PMix).isPrefixOf m ||
    (`IET).isPrefixOf m || (`Mixing).isPrefixOf m

def traceProof (env : Environment) (root : Name) (required : List Name) : IO Unit := do
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  let mut work : List Name := [root]
  while !work.isEmpty do
    let c := work.head!
    work := work.tail!
    if seen.contains c then continue
    let some idx := env.getModuleIdxFor? c | continue
    let some m := env.allImportedModuleNames[idx.toNat]? | continue
    unless localModule m do continue
    let some ci := env.find? c | throw <| IO.userError s!"Missing declaration: {c}"
    seen := seen.insert c
    used := used.insert m
    for d in ci.getUsedConstantsAsSet do work := d :: work
  for n in root :: required do
    unless seen.contains n do throw <| IO.userError s!"Missing dependency of {root}: {n}"
  for n in [`IET.theoremA, `PMix.GoodSections, `PMix.SmallLossSchemes,
      `PMix.Arithmetic.NormalizedSubspace, `PMix.Arithmetic.lacunary] do
    if seen.contains n then throw <| IO.userError s!"Unexpected dependency of {root}: {n}"
  IO.println s!"{root}: {seen.toList.length} local declarations in {used.toList.length} modules."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `PMix, importAll := true },
    { module := `PCoeff, importAll := true }] {}
  let shared := [`PMix.dimension, `PMix.lengths, `PMix.Normalized, `PMix.Genuine, `PMix.exchange,
    `PMix.PM, `PMix.PR, `PMix.Fixed.P, `PMix.Fixed.D, `PMix.Fixed.Mosaic.reach_shining]
  let completed := [`PMix.Lebesgue.Pdim, `PMix.Lebesgue.Ddim, `PMix.Lebesgue.partialMixing,
    `PMix.Lebesgue.partialRigidity, `PMix.Fixed.pm_sets, `PMix.Fixed.both_sets]
  let b := [`PMix.Fixed.TheoremB, `PMix.Lineage.formula_lit, `PMix.Fixed.pressureZeros,
    `PMix.Fixed.Pressure.IsRoot, `PMix.Fixed.attained] ++ shared
  let c := [`PMix.Fixed.TheoremC, `PMix.Fixed.Expansion, `PMix.Fixed.scale,
    `PMix.Fixed.Prism.Hinge.Strand.Gate.Bay.Walnut.pins, `PMix.Fixed.Prism.Hinge.Strand.Gate.pin_limit,
    `PMix.Fixed.Prism.Hinge.Strand.Gate.Bay.Walnut.Ground.impossible] ++ shared
  traceProof env `PMix.Fixed.theoremB b
  traceProof env `PMix.Fixed.theoremC c
  traceProof env `PMix.Lebesgue.theoremB_pressure_completed
    (`PMix.Fixed.theoremB :: completed ++ b)
  traceProof env `PMix.Lebesgue.theoremC_completed
    (`PMix.Fixed.theoremC :: completed ++ c)
  traceProof env `PMix.Fixed.Prism.explicitConstant
    ([`PMix.Fixed.Prism.minimum_cost, `PMix.Fixed.Prism.chartBudget,
      `PMix.Fixed.Prism.Hinge.Strand.Gate.coefficient] ++ c)
