import Lean

/-!
This optional local comparison imports the solution in one environment and
reads the challenge in a separate one. For each target the kernel checks
the solution constant against the challenge type. The comparison also
checks the types and bodies of the shared definitions used in those types.
-/

open Lean

def targets : List Name := [
  `Sharp.Submission.theorem_1_2,
  `Sharp.Submission.theorem_1_3,
  `Sharp.Submission.nested_section_5,
  `Sharp.Submission.corollary_4_2,
  `Sharp.Submission.question_forrest,
  `Sharp.Submission.question_mountakis,
  `Sharp.Submission.theorem_2_1,
  `Sharp.Submission.lemma_A_1,
  `Sharp.Submission.lemma_A_2,
  `Sharp.Submission.lemma_A_2_sets,
  `Sharp.Submission.lemma_A_3,
  `Sharp.Submission.lemma_A_4,
  `Sharp.Submission.odd_distances,
  `Sharp.Submission.proposition_2_2_power,
  `Sharp.Submission.proposition_2_2_liminf,
  `Sharp.Submission.arbitrary_scales,
  `Sharp.Submission.remark_B_2,
  `Sharp.Submission.lemma_3_1,
  `Sharp.Submission.lemma_3_2,
  `Sharp.Submission.proposition_4_1,
  `Sharp.Submission.proposition_4_1_groups,
  `Sharp.Submission.theorem_B_1,
  `Sharp.Submission.boolean_characters,
  `Sharp.Submission.remark_B_3_atom,
  `Sharp.Submission.remark_B_3_mean,
  `Sharp.Submission.remark_B_3_real,
  `Sharp.Submission.nested_boolean,
  `Sharp.Submission.generators,
  `Sharp.Submission.dual_IP,
  `Sharp.Submission.question_5_2_iff_zelada_1_4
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
