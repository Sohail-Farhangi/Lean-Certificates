import Lean

/-!
This optional local comparison imports the solution in one environment and
reads the challenge in a separate one. For each target the kernel checks
the solution constant against the challenge type. The comparison also
checks the types and bodies of the shared definitions used in those types.
-/

open Lean

def targets : List Name := [
  `LightMixing.Submission.supportFactor_isSupportGenerated,
  `LightMixing.Submission.trivialSupport_iff_light,
  `LightMixing.Submission.isSupportGenerated,
  `LightMixing.Submission.theoremA_duality,
  `LightMixing.Submission.theoremA_inclusions,
  `LightMixing.Submission.theoremB,
  `LightMixing.Submission.theoremB_no_family_general,
  `LightMixing.Submission.theoremC,
  `LightMixing.Submission.theoremC_sharpness,
  `LightMixing.Submission.theorem2_5,
  `LightMixing.Submission.lemma2_6,
  `LightMixing.Submission.lemma2_7,
  `LightMixing.Submission.lemma2_8,
  `LightMixing.Submission.corollary2_9,
  `LightMixing.Submission.lemma3_1,
  `LightMixing.Submission.lemma3_2,
  `LightMixing.Submission.theorem3_3_standard,
  `LightMixing.Submission.proposition4_1,
  `LightMixing.Submission.theorem4_2_cases,
  `LightMixing.Submission.theorem4_2_cover,
  `LightMixing.Submission.lemma4_3,
  `LightMixing.Submission.theorem4_4,
  `LightMixing.Submission.lemma5_1,
  `LightMixing.Submission.theorem5_2,
  `LightMixing.Submission.continuum_with_lebesgue_component,
  `LightMixing.Submission.proposition5_3,
  `LightMixing.Submission.proposition5_4,
  `LightMixing.Submission.theorem5_5_example,
  `LightMixing.Submission.theorem5_6,
  `LightMixing.Submission.lemma5_7,
  `LightMixing.Submission.proposition5_8,
  `LightMixing.Submission.lemma5_9,
  `LightMixing.Submission.lemma5_10_suspension,
  `LightMixing.Submission.proposition5_11,
  `LightMixing.Submission.proposition5_12,
  `LightMixing.Submission.propositionA_1,
  `LightMixing.Submission.group_theoremA_duality,
  `LightMixing.Submission.affine_counterexample,
  `LightMixing.Submission.chacon_strict,
  `LightMixing.Submission.proposition4_1_nonabelian,
  `LightMixing.Submission.theorem4_2_double,
  `LightMixing.Submission.step_conclusions,
  `LightMixing.Submission.sharpness_by_finite_fields,
  `LightMixing.Submission.theorem2_5_single,
  `LightMixing.Submission.theorem5_5_permutation,
  `LightMixing.Submission.group_theoremA_inclusions,
  `LightMixing.Submission.theorem5_12_concrete,
  `LightMixing.Submission.bounded_gaps,
  `LightMixing.Submission.disjoint_not_spectral,
  `LightMixing.Submission.minimal
]

def generatedProof (n : Name) : Bool :=
  n.toString.contains "._proof_" || n.toString.contains "._auxLemma" || n.isInternal || isPrivateName n

partial def expandAux (ch : Environment) (e : Expr) : Expr :=
  e.replace fun t => do
    let .const n ls := t | none
    let some i := ch.getModuleIdxFor? n | none
    guard (ch.allImportedModuleNames[i.toNat]? == some `Palomar.Challenge)
    let some ci := ch.find? n | none
    -- The compiler can share a generated pattern matcher across sections
    -- when the imported modules are combined in one file.
    guard ((generatedProof n && ci.isTheorem) || n.toString.contains ".match_")
    let some value := ci.value? (allowOpaque := true) | none
    return expandAux ch (value.instantiateLevelParams ci.levelParams ls)

def compareTypes (ch sol : Environment) : IO Unit := do
  let mut needed := targets.toArray
  let mut seen : NameSet := {}
  let mut checked := 0
  let mut defs := 0
  let mut types := 0
  let mut errors := 0
  while !needed.isEmpty do
    let some n := needed.back? | break
    needed := needed.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := ch.getModuleIdxFor? n | continue
    if ch.allImportedModuleNames[idx.toNat]? != some `Palomar.Challenge then continue
    let some a := ch.find? n | throw <| IO.userError s!"Missing challenge declaration {n}"
    if generatedProof n && a.isTheorem then continue
    let ty := expandAux ch a.type
    needed := needed ++ ty.getUsedConstants
    let some b := sol.find? n | do
      IO.println s!"Missing from solution {n}"
      errors := errors + 1
      continue
    let levels := a.levelParams.map Level.param
    let bt := b.type.instantiateLevelParams b.levelParams levels
    if !(a.levelParams.length == b.levelParams.length && Kernel.isDefEqGuarded sol {} ty bt) then
      IO.println s!"Type mismatch {n}"
      errors := errors + 1
      continue
    types := types + 1
    if targets.contains n then
      unless a.isTheorem && b.isTheorem do throw <| IO.userError s!"Expected a theorem for {n}"
      let test : TheoremVal := {
        name := `Compared ++ n
        levelParams := a.levelParams
        type := ty
        value := .const n levels
      }
      match sol.toKernelEnv.addDeclCore 0 0 (.thmDecl test) none with
      | .ok _ => checked := checked + 1
      | .error e =>
        IO.println s!"Kernel rejected {n}: {← e.toMessageData {} |>.toString}"
        errors := errors + 1
    match a, b with
    | .defnInfo x, .defnInfo y =>
      let v := expandAux ch x.value
      needed := needed ++ v.getUsedConstants
      unless Kernel.isDefEqGuarded sol {} v (y.value.instantiateLevelParams y.levelParams levels) do
        IO.println s!"Definition mismatch {n}"
        errors := errors + 1
      defs := defs + 1
    | .inductInfo x, .inductInfo y =>
      unless x.ctors == y.ctors && x.numParams == y.numParams && x.all == y.all do
        throw <| IO.userError s!"Inductive mismatch {n}"
      needed := needed ++ x.ctors.toArray
    | .thmInfo _, .thmInfo _ | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _ => pure ()
    | _, _ => throw <| IO.userError s!"Unexpected declaration kind at {n}"
  IO.println s!"Kernel-checked targets {checked}/{targets.length}, declaration types {types}, definition bodies {defs}, errors {errors}."
  unless errors == 0 && checked == targets.length do throw <| IO.userError "Comparison failed"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `Palomar.Challenge}] {} fun challenge =>
    Lean.withImportModules #[{module := `Palomar.Solution}] {} fun solution =>
      compareTypes (challenge.setExporting false) (solution.setExporting false)
