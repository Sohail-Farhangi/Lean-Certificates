import Lean.Replay
import Lean

/-!
Replay the modular development in dependency order. Load the external
libraries into a separate environment and pass the project declarations
to the same kernel replay function that leanchecker uses. Both the proposition definitions in
Palomar.Challenge and the proofs in Palomar.Solution are replayed. Adapted
from the Apache-2.0 Alweiss–Farhangi v4 Lean certificate, Replay.lean.
-/

open Lean

/- Multiple modules can emit a proof of the same equation or congruence
lemma. Reconcile the raw module rows with the declarations in the merged
environment. These checks are in addition to the kernel replay. -/
private def certifyInventory (env : Environment) (nModules : Nat) : IO (Nat × Nat × Nat × Nat) := do
  let isOurs (m : Name) : Bool :=
    [`Katznelson,`Revision,`NilBohr,`Szemeredi,`Witness,`Palomar].any (fun p => p.isPrefixOf m)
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

def projectModule (m : Name) : Bool :=
  (`Katznelson).isPrefixOf m || (`NilBohr).isPrefixOf m || (`Palomar).isPrefixOf m || (`Revision).isPrefixOf m || (`Szemeredi).isPrefixOf m || (`Witness).isPrefixOf m

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{ module := `Palomar.Solution, importAll := true }] {}
  let mut external : Array Import := #[]
  let mut mods := #[]
  for m in full.header.moduleNames, data in full.header.moduleData do
    if projectModule m then
      mods := mods.push (m, data)
      for i in data.imports do
        if !projectModule i.module && !external.any (fun j => j.module == i.module) then
          external := external.push { module := i.module }
  let base ← importModules external {}
  if base.header.moduleNames.any projectModule then
    throw <| IO.userError "A project module was present before replay"
  let mut env := base.toKernelEnv
  let mut count := 0
  let mut skipped := 0
  for (m, data) in mods do
    let mut batch := {}
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        -- Match Lean.Kernel.Environment.replay for compiler-only implementations.
        unless ci.name.toString.endsWith "._unsafe_rec" ||
            ci.name.toString.endsWith ".ctorIdx._impl" do
          throw <| IO.userError s!"Unexpected non-kernel declaration {ci.name}"
        skipped := skipped + 1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Axiom declaration {ci.name} in {m}"
      batch := batch.insert ci.name ci
    env ← env.replay batch
    count := count + batch.size
  for n in [`Katznelson.three_colors,
      `Katznelson.Bohr.no_three,
      `Katznelson.System.cover_return,
      `Katznelson.System.cover_translate_return,
      `Katznelson.Paper.three_cover,
      `Katznelson.Revised.fullA,
      `Katznelson.Submission.articleA,
      `Katznelson.Revised.theoremA,
      `Katznelson.Revised.RankTwoWitness,
      `Katznelson.Revised.FourOpen,
      `Katznelson.Revised.PolynomialReturns.FullNil,
      `Katznelson.Revised.PolynomialReturns.full,
      `Katznelson.theoremA,
      `Katznelson.Submission.sharp,
      `Katznelson.Paper.nil_four_translates,
      `Katznelson.Paper.nil_every_sequence,
      `Katznelson.nil_finite_list,
      `Katznelson.nil_infinite,
      `Katznelson.nil_progressions,
      `Katznelson.bohr_corollary,
      `Katznelson.Paper.four_translates,
      `Katznelson.Paper.every_sequence,
      `Katznelson.Revised.paperB,
      `Katznelson.Submission.articleB,
      `Katznelson.Revised.RankObstruction,
      `Katznelson.Lifting.fullB,
      `Katznelson.Stack.Star.equation14_1,
      `Katznelson.Revised.paperC,
      `Katznelson.Submission.articleC,
      `Katznelson.Lifting.fullC,
      `Katznelson.ZeroCase.Sections.StrictObstruction,
      `Katznelson.ZeroCase.Sections.product,
      `Katznelson.ZeroCase.Sections.square,
      `Katznelson.ZeroCase.Window.same_witness,
      `Katznelson.Lifting.Averaging.Positive.joint_iff,
      `Katznelson.Revised.theoremD,
      `Katznelson.Submission.articleD,
      `Katznelson.theoremB,
      `Katznelson.Submission.boundaries,
      `Katznelson.Routing.Layout.necessary,
      `Katznelson.Refresh.moments,
      `Katznelson.Paper.prescription,
      `Katznelson.dictionary,
      `Katznelson.Paper.fixed_colors,
      `Katznelson.Paper.difference_question,
      `Katznelson.Paper.coloring_question,
      `Katznelson.coding,
      `Katznelson.coding_preserving,
      `Katznelson.folner,
      `Katznelson.Paper.folner_density,
      `Katznelson.Paper.positive_iff,
      `Katznelson.Paper.zero_iff,
      `Katznelson.exact_minima,
      `Katznelson.Flag.free_directions,
      `Katznelson.Flag.catalogue,
      `Katznelson.CentralShift.printed6_1,
      `Katznelson.FiniteRotation.torus_rotations,
      `Katznelson.CentralShift.printed6_2,
      `Katznelson.Flag.periodic_word,
      `Katznelson.Tower.real_word,
      `Katznelson.Tower.hit_simple,
      `Katznelson.FiniteRotation.interpolation_circle,
      `Katznelson.FiniteRotation.prescribed_repair,
      `Katznelson.FiniteRotation.Table.heights_near,
      `Katznelson.CentralShift.printed11_1,
      `Katznelson.CentralShift.lemma11_1,
      `Katznelson.CentralShift.printed11_3,
      `Katznelson.CentralShift.lemma11_3,
      `Katznelson.CompactGrid.printed12_1,
      `Katznelson.CompactGrid.spacer,
      `Katznelson.Revised.cor13_1,
      `Katznelson.Revised.Exceptional,
      `Katznelson.Paper.nil_with_frequencies,
      `Katznelson.exceptional,
      `Katznelson.Paper.every_pattern,
      `Katznelson.Paper.with_frequencies,
      `Katznelson.Revised.cor13_2,
      `Katznelson.Revised.Eight,
      `Katznelson.Paper.eight_translates,
      `Katznelson.Double.large,
      `Katznelson.CentralShift.printed14_1,
      `Katznelson.DualGraph.lemma14_1,
      `Katznelson.CentralShift.equation14_3,
      `Katznelson.Lifting.printed16_2_graph,
      `Katznelson.Lifting.printed16_2_cyclic,
      `Katznelson.Lifting.lemma16_2_graph,
      `Katznelson.Lifting.lemma16_2_cyclic,
      `Katznelson.CentralShift.printed17_1,
      `Katznelson.CentralShift.lemma17_1,
      `Katznelson.Sampler.lemma19_1,
      `Katznelson.Sampler.printed19_2,
      `Katznelson.Sampler.lemma19_2,
      `Katznelson.Lifting.skew_proposition20_1,
      `Katznelson.Lifting.proposition20_1,
      `Katznelson.ZeroCase.Record.proposition20_2,
      `Katznelson.Lifting.Averaging.finite_weight_21_1,
      `Katznelson.Lifting.Averaging.printed21_1,
      `Katznelson.Lifting.Averaging.Positive.proposition21_1,
      `Katznelson.Lifting.Averaging.finite_weight_21_2,
      `Katznelson.Lifting.Averaging.lemma21_2_complex,
      `Katznelson.Lifting.Averaging.lemma21_2,
      `Katznelson.Square.proposition21_3,
      `Katznelson.Archive.cross,
      `Katznelson.force,
      `Katznelson.force_cardinal,
      `Katznelson.Paper.forced_support,
      `Katznelson.Carry.carry_test,
      `Katznelson.Carry.low,
      `Katznelson.Carry.high,
      `Katznelson.Carry.quiet_extra,
      `Katznelson.Routing.signed_record,
      `Katznelson.Routing.separated_records,
      `Katznelson.Routing.absolute_records,
      `Katznelson.Routing.color_lemma,
      `Katznelson.Routing.encodes,
      `Katznelson.Palette.Canvas.single,
      `Katznelson.Palette.Canvas.proper,
      `Katznelson.Routing.Layout.read_limit,
      `Katznelson.Reading.Reader.read_limit,
      `Katznelson.Routing.Layout.scan,
      `Katznelson.Routing.Layout.counts,
      `Katznelson.Revised.corollary28,
      `Katznelson.finite_step,
      `Katznelson.countable_step,
      `Katznelson.cantor_step,
      `Katznelson.Examples.printed_finite,
      `Katznelson.Examples.printed_limit,
      `Katznelson.Examples.printed_all,
      `Katznelson.TailBound.Symbols.binary29_2,
      `Katznelson.TailBound.proposition29_2,
      `Katznelson.TailBound.zero_iff,
      `Katznelson.TailBound.Symbols.rate_zero_iff,
      `Katznelson.Sphere.cyclic_sphere,
      `Katznelson.Paper.cyclic_complex,
      `Katznelson.Hamming.uniform_exception,
      `Katznelson.Switches.simultaneous,
      `Katznelson.Switches.Kit.horizontal,
      `Katznelson.Switches.Kit.high,
      `Katznelson.Switches.Kit.high_rev,
      `Katznelson.Switches.Kit.vertical,
      `Katznelson.Switches.Kit.protected_step,
      `Katznelson.Switches.Push.lateral,
      `Katznelson.Switches.return_turn,
      `Katznelson.Channels.product_result,
      `Katznelson.Paper.local_rank,
      `Katznelson.Paper.phase_step,
      `Katznelson.Paper.inverse_step,
      `Katznelson.Paper.later,
      `Katznelson.Paper.vertical_guard,
      `Katznelson.Paper.vertical_values,
      `Katznelson.Paper.horizontal_values,
      `Katznelson.Paper.antipode,
      `Katznelson.Channels.common_max,
      `Katznelson.Paper.local_data,
      `Katznelson.Paper.no_weight,
      `Katznelson.Paper.common_band,
      `Katznelson.Submission.ArticleA,
      `Katznelson.Submission.ArticleB,
      `Katznelson.Submission.ArticleC,
      `Katznelson.Submission.ArticleD,
      `Katznelson.Submission.minima,
      `Katznelson.Submission.budget,
      `Katznelson.Submission.exceptional_word,
      `Katznelson.Correspondence.Kriz.section1_1,
      `Katznelson.Correspondence.Kriz.near_half,
      `Katznelson.Correspondence.Kriz.recurrent,
      `Katznelson.Correspondence.Kriz.windows,
      `Katznelson.Correspondence.Kriz.large_law,
      `Katznelson.Correspondence.Kriz.from_law,
      `Katznelson.Paper.Mixtures.continuum,
      `Katznelson.Lifting.One.GeneratorStep,
      `Katznelson.Lifting.One.generator_iff,
      `Katznelson.Lifting.One.haar_orbit,
      `Katznelson.Lifting.One.homogeneous,
      `Katznelson.Lifting.One.all_times,
      `Katznelson.Lifting.One.iter_add,
      `Katznelson.Flag.remark6_3,
      `Katznelson.Correspondence.MR,
      `Katznelson.Correspondence.Density,
      `Katznelson.Correspondence.correspondence,
      `Katznelson.Correspondence.law,
      `Katznelson.Correspondence.from_symmetric,
      `Katznelson.Correspondence.survives,
      `Katznelson.Correspondence.half,
      `Katznelson.Correspondence.density_syndetic,
      `Katznelson.Correspondence.consequences,
      `Katznelson.Correspondence.Patterns,
      `Katznelson.Correspondence.patterns_iff,
      `Katznelson.Correspondence.bounded_patterns,
      `Katznelson.Paper.Threshold.Multiple,
      `Katznelson.Paper.Threshold.Realization,
      `Katznelson.Paper.Threshold.conjecture1_2,
      `Katznelson.Paper.Threshold.necessary,
      `Katznelson.Paper.Threshold.lower_bound,
      `Katznelson.Paper.Threshold.finite_consequence,
      `Katznelson.Paper.Threshold.vacuous,
      `Katznelson.Paper.Threshold.singleton,
      `Katznelson.Paper.Configurations.invariant,
      `Katznelson.Paper.Configurations.Good,
      `Katznelson.Paper.Configurations.Test,
      `Katznelson.Paper.Configurations.conjecture29_1,
      `Katznelson.Paper.Configurations.Single,
      `Katznelson.Paper.Configurations.block_translate,
      `Katznelson.Paper.Configurations.good_shifts,
      `Katznelson.Paper.Configurations.pairs,
      `Katznelson.Paper.Configurations.pairs_invariant,
      `Katznelson.Paper.Configurations.pairs_card,
      `Katznelson.Paper.Configurations.pairs_iff,
      `Katznelson.Paper.Configurations.pair_test,
      `Katznelson.Paper.Configurations.single_specialization,
      `Katznelson.Steps.nil_chain,
      `Katznelson.Steps.nil_point,
      `Katznelson.Steps.nil_iff_each,
      `Katznelson.Steps.nil_iff_arithmetic,
      `Katznelson.Steps.band_eq,
      `Katznelson.Steps.band_passes,
      `Katznelson.Steps.Skew.impossible,
      `Katznelson.Steps.Skew.exact_class,
      `Katznelson.Steps.Skew.every_orbit,
      `Katznelson.Steps.Skew.binomial_torus,
      `Katznelson.Steps.Skew.jump_formula,
      `Katznelson.Steps.Skew.no_multiple,
      `Katznelson.Steps.square_top,
      `Katznelson.Steps.incomparable,
      `Katznelson.Steps.Bands.mem_iff,
      `Katznelson.Steps.Bands.measurable,
      `Katznelson.Steps.Bands.topological,
      `Katznelson.Steps.Skew.choose_step,
      `Katznelson.Steps.Skew.expand_power,
      `Katznelson.Steps.Skew.character,
      `Katznelson.Steps.Skew.misses_origin,
      `Katznelson.Steps.Skew.ergodic_failure,
      `Katznelson.Lifting.Times.floor_linear,
      `Katznelson.Lifting.Times.product,
      `Katznelson.Lifting.Times.outer,
      `Katznelson.Lifting.Times.ordinary,
      `Katznelson.Lifting.Times.bad_gp,
      `Katznelson.Lifting.Times.bad_time,
      `Katznelson.Lifting.Times.misses,
      `Katznelson.Lifting.Times.excluded,
      `Katznelson.Drive.first_class,
      `Katznelson.Drive.rank_pad,
      `Katznelson.Drive.down,
      `Katznelson.Drive.strict_D,
      `Katznelson.Drive.Distal,
      `Katznelson.Drive.RankLE,
      `Katznelson.Drive.ExactRank,
      `Katznelson.Paper.hierarchy,
      `Katznelson.CentralShift.pivot_order,
      `Katznelson.Revised.Antipodes.remark11_2,
      `Katznelson.Revised.Antipodes.central,
      `Katznelson.Spacer.spacer,
      `Katznelson.Tower.Chain.unique,
      `Katznelson.Stack.Star.slot_flip,
      `Katznelson.Stack.Star.rest_fixed,
      `Katznelson.Stack.Star.negate,
      `Katznelson.Stack.Star.loaded_flip,
      `Katznelson.Stack.Star.sup_test,
      `Katznelson.Stack.Star.captures,
      `Katznelson.Stack.Star.ball_open,
      `Katznelson.Stack.Star.no_hit,
      `Katznelson.Lifting.Process,
      `Katznelson.Lifting.Process.Pos,
      `Katznelson.Lifting.Process.Part,
      `Katznelson.Lifting.Process.Ergodic,
      `Katznelson.Lifting.Mixture,
      `Katznelson.Lifting.Mixture.components,
      `Katznelson.Lifting.FiniteRank,
      `Katznelson.Lifting.JoinedTower,
      `Katznelson.Lifting.joined_of_distal,
      `Katznelson.Lifting.CompactHeight,
      `Katznelson.Lifting.compact_height_iff,
      `Katznelson.Lifting.AdmissibleReturns,
      `Katznelson.Lifting.OpenReturns,
      `Katznelson.ZeroCase.LinearPointwise,
      `Katznelson.ZeroCase.JointPointwise,
      `Katznelson.Expressions.Printed.integer_iff,
      `Katznelson.Expressions.Printed.real_iff,
      `Katznelson.Expressions.Printed.phase_iff,
      `Katznelson.Expressions.Printed.phase_nil,
      `Katznelson.Expressions.Printed.divisible,
      `Katznelson.Expressions.Printed.PrintedGood,
      `Katznelson.Expressions.Printed.printed_iff,
      `Katznelson.Expressions.Printed.two,
      `Katznelson.Expressions.Printed.three,
      `Katznelson.Expressions.Printed.round_column,
      `Katznelson.Expressions.Printed.equation16_1,
      `Katznelson.Expressions.Jets.equation16_6,
      `Katznelson.Lifting.RegisterAction.Stability.equation16_5,
      `Katznelson.Lifting.RegisterAction.Cocycle.equation16_8,
      `Katznelson.Lifting.JointPowers.cyclic,
      `Katznelson.Expressions.Printed.simultaneous_tests,
      `Katznelson.Expressions.Printed.closed_good,
      `Katznelson.ZeroCase.Window.Estimates,
      `Katznelson.ZeroCase.Window.equations,
      `Katznelson.ZeroCase.Window.uniform,
      `Katznelson.ZeroCase.Window.first,
      `Katznelson.ZeroCase.Window.last,
      `Katznelson.ZeroCase.Window.exact_set,
      `Katznelson.ZeroCase.Window.rotation,
      `Katznelson.ZeroCase.Window.nil,
      `Katznelson.Lifting.Averaging.Walsh.uniform,
      `Katznelson.Lifting.Averaging.Joint.limit_of_generated,
      `Katznelson.Lifting.Averaging.Windows.trivial_phase,
      `Katznelson.Lifting.Averaging.Windows.complex_turn,
      `Katznelson.Lifting.Averaging.deviation_max,
      `Katznelson.Lifting.Averaging.deviation_add,
      `Katznelson.Lifting.Averaging.returns_exact,
      `Katznelson.Lifting.Averaging.Joining.equation21_4,
      `Katznelson.Lifting.Averaging.Positive.ordinary_positive,
      `Katznelson.Lifting.Averaging.Plane.of_pair,
      `Katznelson.Lifting.Averaging.Plane.of_pair_axes,
      `Katznelson.Lifting.Averaging.Joint.step_homogeneous,
      `Katznelson.Lifting.Averaging.Plane.fixed_iff,
      `Katznelson.Lifting.Averaging.Plane.projected,
      `Katznelson.Lifting.Averaging.windows,
      `Katznelson.Lifting.Averaging.inside,
      `Katznelson.Lifting.Averaging.Positive.jointly_intersective,
      `Katznelson.Lifting.Averaging.Positive.translatedPair_roots,
      `Katznelson.Lifting.Averaging.Positive.translatedPair_passes,
      `Katznelson.Lifting.Averaging.Weight.as_sum,
      `Katznelson.Lifting.Averaging.Weight.sum_coeff,
      `Katznelson.Lifting.Averaging.Weight.nonneg,
      `Katznelson.Lifting.Averaging.Weight.supported,
      `Katznelson.Lifting.Averaging.Weight.outside,
      `Katznelson.Lifting.Averaging.Weight.Ordinary.display,
      `Katznelson.Lifting.Averaging.FinitePattern.strong,
      `Katznelson.Layers.tower_return,
      `Katznelson.FiniteRotation.finite_rotations,
      `Katznelson.Paper.rotations_complex,
      `Katznelson.Examples.single_distance,
      `Katznelson.Examples.three_distances,
      `Katznelson.Reading.odd_profile,
      `Katznelson.Examples.printed_eight,
      `Katznelson.Examples.seconds,
      `Katznelson.Examples.thirds,
      `Katznelson.Examples.finite_words,
      `Katznelson.Examples.limit_words,
      `Katznelson.Examples.all_words,
      `Katznelson.Examples.table_counts,
      `Katznelson.Examples.lexicographic,
      `Katznelson.Examples.four_batch,
      `Katznelson.Examples.fourth,
      `Katznelson.Examples.separating_sets,
      `Katznelson.Examples.actual_four,
      `Katznelson.Examples.proper_size,
      `Katznelson.Examples.exact_prescription,
      `Katznelson.Rotations.bohr_iff,
      `Katznelson.Paper.equicontinuous_iff,
      `Katznelson.Paper.second_difference,
      `Katznelson.Paper.top_bohr,
      `Katznelson.Paper.complement_test,
      `Katznelson.Paper.minimal_iff,
      `Katznelson.Paper.returns_iff,
      `Katznelson.Paper.invariant_iff,
      `Katznelson.Paper.ergodic_iff,
      `Katznelson.Paper.identifies,
      `Katznelson.Paper.interpolation_example,
      `Katznelson.Paper.frontier_index,
      `Katznelson.Paper.probe_number,
      `Katznelson.Paper.symmetric_bound] do
    if (env.find? n).isNone then
      throw <| IO.userError s!"Missing replay target {n}"
  unless mods.size == 2448 && count > 0 do
    throw <| IO.userError "Replay counts differ from the pinned certificate"
  let (_,_,rows,impl) ← certifyInventory (full.setExporting false) 2448
  unless rows == count && impl == skipped do
    throw <| IO.userError "Module inventory disagrees with kernel replay"
  IO.println s!"Replayed {count} declarations from {mods.size} modules. Skipped {skipped} compiler implementations."
