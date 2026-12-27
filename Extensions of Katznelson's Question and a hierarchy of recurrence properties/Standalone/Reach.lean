module

import all Katznelson
import Lean.Util.FoldConsts
open Lean Elab Command

/- Traverse the actual proof terms (including private declarations), rather
than the import graph. Check selected positive dependencies as well as
independence from the earlier conditional formulation of Section 21. -/
run_cmd do
  let env := (← getEnv).setExporting false
  let project := fun (n : Name) =>
    match env.getModuleIdxFor? n with
    | none => false
    | some j =>
      let m := env.allImportedModuleNames[j.toNat]!
      [`Katznelson,`Revision,`NilBohr,`Szemeredi,`Witness,`Palomar].any (fun p => p.isPrefixOf m)
  let tests : List (Name × List Name) := [
    (`Katznelson.Submission.articleA,
      [`Katznelson.Revised.fullA, `Katznelson.Revised.rank_two, `Katznelson.nil_geometric,
       `Katznelson.Revised.cor13_1, `Katznelson.Revised.cor13_2]),
    (`Katznelson.Submission.articleB,
      [`Katznelson.Revised.paperB, `Katznelson.Lifting.fullB,
       `Katznelson.Stack.skew_sharp, `Katznelson.Lifting.compact_height]),
    (`Katznelson.Submission.articleC,
      [`Katznelson.Revised.paperC, `Katznelson.Lifting.skew_proposition20_1,
       `Katznelson.Lifting.Averaging.Positive.proposition21_1,
       `Katznelson.Lifting.Averaging.Positive.joint_iff,
       `Katznelson.Lifting.Averaging.Positive.jointly_intersective,
       `Katznelson.ZeroCase.Sections.square]),
    (`Katznelson.Submission.articleD,
      [`Katznelson.Revised.theoremD, `Katznelson.Paper.prescription, `Katznelson.theoremB])]
  let conditional := [`Katznelson.Lifting.Averaging.Positive.section21_5,
    `Katznelson.Lifting.Averaging.Positive.sufficient,
    `Katznelson.Lifting.Averaging.Positive.RecurrenceInput,
    `Katznelson.Lifting.Averaging.Positive.Structural,
    `Katznelson.Paper.Threshold.conjecture1_2,
    `Katznelson.Paper.Configurations.conjecture29_1]
  for n in conditional do
    unless project n do throwError "Check outdated: no such project declaration {n}"
  -- Include both halves of Lemma 16.2 and all the numbered proofs in the concordance.
  let printed : List Name := [
    `Katznelson.three_colors,
    `Katznelson.Revised.fullA,
    `Katznelson.Revised.paperB,
    `Katznelson.Revised.paperC,
    `Katznelson.Revised.theoremD,
    `Katznelson.dictionary,
    `Katznelson.coding,
    `Katznelson.folner,
    `Katznelson.exact_minima,
    `Katznelson.Flag.free_directions,
    `Katznelson.Flag.catalogue,
    `Katznelson.CentralShift.printed6_1,
    `Katznelson.CentralShift.printed6_2,
    `Katznelson.FiniteRotation.interpolation_circle,
    `Katznelson.FiniteRotation.prescribed_repair,
    `Katznelson.FiniteRotation.Table.heights_near,
    `Katznelson.CentralShift.printed11_1,
    `Katznelson.CentralShift.printed11_3,
    `Katznelson.CompactGrid.printed12_1,
    `Katznelson.Revised.cor13_1,
    `Katznelson.Revised.cor13_2,
    `Katznelson.CentralShift.printed14_1,
    `Katznelson.Lifting.printed16_2_graph,
    `Katznelson.Lifting.printed16_2_cyclic,
    `Katznelson.CentralShift.printed17_1,
    `Katznelson.Sampler.lemma19_1,
    `Katznelson.Sampler.printed19_2,
    `Katznelson.Lifting.skew_proposition20_1,
    `Katznelson.ZeroCase.Record.proposition20_2,
    `Katznelson.Lifting.Averaging.finite_weight_21_1,
    `Katznelson.Lifting.Averaging.finite_weight_21_2,
    `Katznelson.Square.proposition21_3,
    `Katznelson.Archive.cross,
    `Katznelson.force,
    `Katznelson.Carry.carry_test,
    `Katznelson.Routing.color_lemma,
    `Katznelson.Routing.Layout.read_limit,
    `Katznelson.Revised.corollary28,
    `Katznelson.TailBound.proposition29_2,
    `Katznelson.Sphere.cyclic_sphere,
    `Katznelson.Hamming.uniform_exception,
    `Katznelson.Switches.simultaneous]
  for (root,required) in tests ++ printed.map (fun n => (n, [])) do
    unless project root do throwError "Missing proof target {root}"
    let some (.thmInfo _) := env.checked.get.find? root
      | throwError "Expected theorem, not a definition or a postulate, for {root}"
    let mut seen : NameSet := {}
    let mut stack := [root]
    while !stack.isEmpty do
      let n := stack.head!
      stack := stack.tail!
      if !seen.contains n && project n then
        seen := seen.insert n
        let some ci := env.checked.get.find? n | throwError "Missing declaration {n}"
        stack := ci.getUsedConstantsAsSet.toList ++ stack
    for d in required do
      unless seen.contains d do throwError "{root} failed to reach {d}"
    for d in conditional do
      if seen.contains d then throwError "{root} depends on {d}"
    logInfo m!"{root}: {seen.size} project declarations, required dependencies checked."
  logInfo m!"Checked {printed.length} result alignments plus {tests.length} main interfaces."
