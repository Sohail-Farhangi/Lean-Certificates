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

def projectModule (m : Name) : Bool :=
  (`NilBohr).isPrefixOf m || (`Katznelson).isPrefixOf m || (`Palomar).isPrefixOf m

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
      `Katznelson.FiniteRotation.torus_rotations,
      `Katznelson.Flag.periodic_word,
      `Katznelson.Tower.real_word,
      `Katznelson.Tower.hit_simple,
      `Katznelson.FiniteRotation.interpolation_circle,
      `Katznelson.FiniteRotation.prescribed_repair,
      `Katznelson.FiniteRotation.Table.heights_near,
      `Katznelson.Spacer.spacer,
      `Katznelson.Tower.Chain.unique,
      `Katznelson.Paper.nil_with_frequencies,
      `Katznelson.exceptional,
      `Katznelson.Paper.every_pattern,
      `Katznelson.Paper.with_frequencies,
      `Katznelson.Paper.eight_translates,
      `Katznelson.Double.large,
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
      `Katznelson.finite_step,
      `Katznelson.countable_step,
      `Katznelson.cantor_step,
      `Katznelson.Examples.printed_finite,
      `Katznelson.Examples.printed_limit,
      `Katznelson.Examples.printed_all,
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
      `Katznelson.Paper.hierarchy,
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
  unless mods.size == 826 && count > 0 do
    throw <| IO.userError "Replay counts differ from the pinned certificate"
  IO.println s!"Replayed {count} declarations from {mods.size} modules. Skipped {skipped} compiler implementations."
