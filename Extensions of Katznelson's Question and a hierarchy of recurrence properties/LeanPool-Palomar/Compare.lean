import Lean

/-!
Compare two independently built environments. No theorem or definition is
added to either environment. Paths must contain the actual .olean files, not
their source trees. The two builds must use the same pinned dependencies.
-/

open Lean

private def targets : List Name := [
    `Katznelson.three_colors,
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
    `Katznelson.Paper.symmetric_bound,
    `Katznelson.Stack.Clock.paperB,
    `Katznelson.Stack.Clock.CoveredRank,
    `Katznelson.Stack.Clock.construction,
    `Katznelson.Stack.Clock.times,
    `Katznelson.Stack.Clock.trial_point,
    `Katznelson.Stack.Clock.select,
    `Katznelson.ShortCover.torus_rank,
    `Katznelson.ShortCover.bohr_of_rank,
    `Katznelson.ShortCover.optimalB,
    `Katznelson.Revised.paperC_four,
    `Katznelson.ZeroCase.Clock.CoveredObstruction,
    `Katznelson.ZeroCase.Clock.obstruction,
    `Katznelson.ZeroCase.Clock.admissible,
    `Katznelson.ZeroCase.Clock.pointwise,
    `Katznelson.ZeroCase.Clock.joint,
    `Katznelson.ShortCover.optimalC,
    `Katznelson.Revised.paperD_eleven,
    `Katznelson.Eleven.Tempo.complete,
    `Katznelson.Eleven.Tempo.antichain_result,
    `Katznelson.Eleven.Tempo.Result,
    `Katznelson.Eleven.Tempo.ElevenHits,
    `Katznelson.Eleven.Tempo.words,
    `Katznelson.ShortCover.lemma14_1,
    `Katznelson.ShortCover.Margin,
    `Katznelson.ShortCover.margin,
    `Katznelson.ShortCover.f,
    `Katznelson.ShortCover.f_cont,
    `Katznelson.ShortCover.relation,
    `Katznelson.ShortCover.not_all_zero,
    `Katznelson.ShortCover.visit,
    `Katznelson.ShortCover.uniform_visit,
    `Katznelson.Stack.Clock.equation14_1,
    `Katznelson.ZeroCase.Clock.times,
    `Katznelson.ZeroCase.Clock.model,
    `Katznelson.ZeroCase.Clock.build,
    `Katznelson.ZeroCase.Clock.delta,
    `Katznelson.ZeroCase.Clock.observable_max,
    `Katznelson.ZeroCase.Clock.window_limit,
    `Katznelson.ZeroCase.Clock.revised_set,
    `Katznelson.ZeroCase.Clock.Estimates,
    `Katznelson.ZeroCase.Clock.equations,
    `Katznelson.ZeroCase.Clock.same_window,
    `Katznelson.ZeroCase.Clock.V,
    `Katznelson.ZeroCase.Clock.subadd,
    `Katznelson.ZeroCase.Clock.fifth_window,
    `Katznelson.ZeroCase.Clock.subwindow,
    `Katznelson.ZeroCase.Clock.exact_windows,
    `Katznelson.ZeroCase.Clock.equation21_2,
    `Katznelson.ZeroCase.Clock.late,
    `Katznelson.Lifting.Averaging.Positive.send_five,
    `Katznelson.Lifting.Averaging.Positive.near_five,
    `Katznelson.Eleven.Tempo.recode,
    `Katznelson.Eleven.Directed,
    `Katznelson.Eleven.Good,
    `Katznelson.Eleven.Directed.cross,
    `Katznelson.Eleven.Directed.unique,
    `Katznelson.Eleven.Directed.cardinal,
    `Katznelson.Eleven.spread,
    `Katznelson.Eleven.gaps,
    `Katznelson.Eleven.lemma22_1,
    `Katznelson.Eleven.Diagram,
    `Katznelson.Eleven.Diagram.common,
    `Katznelson.Eleven.Diagram.start_by,
    `Katznelson.Eleven.ChartsAt,
    `Katznelson.Eleven.separate_tests,
    `Katznelson.Eleven.ChartsAt.test,
    `Katznelson.Eleven.proposition22_2,
    `Katznelson.Eleven.Available.force,
    `Katznelson.Gears.Labels.directed,
    `Katznelson.Gears.Labels.all_tests,
    `Katznelson.Gears.chooseWheel,
    `Katznelson.Stages.Interval.separate,
    `Katznelson.Stages.Interval.lagRead,
    `Katznelson.Stages.schedule,
    `Katznelson.Watch.Flow.single,
    `Katznelson.Watch.Flow.paired,
    `Katznelson.Eleven.Near,
    `Katznelson.Eleven.Program.Runs.jump,
    `Katznelson.Eleven.Program.Runs.comparison,
    `Katznelson.Eleven.Tempo.comparisons,
    `Katznelson.Eleven.Device.Sound.local_step,
    `Katznelson.Eleven.Device.Sound.solo,
    `Katznelson.Eleven.Device.Sound.dual,
    `Katznelson.Eleven.Device.exact_lag,
    `Katznelson.Eleven.Tempo.two_tests,
    `Katznelson.Eleven.Tempo.vanishing,
    `Katznelson.Eleven.Tempo.first,
    `Katznelson.Eleven.Tempo.second,
    `Katznelson.Eleven.Tempo.separate,
    `Katznelson.Eleven.Tempo.positive,
    `Katznelson.FourCopies.update,
    `Katznelson.FourCopies.low_phase,
    `Katznelson.FourCopies.digit_step,
    `Katznelson.FourCopies.lemma25_1,
    `Katznelson.FourCopies.quiet_lag,
    `Katznelson.FourCopies.reverse_phase,
    `Katznelson.Eleven.Tempo.lemma25_2,
    `Katznelson.Eleven.Tempo.pure_one,
    `Katznelson.FourCopies.Radices,
    `Katznelson.FourCopies.Walk,
    `Katznelson.FourCopies.Walk.limited,
    `Katznelson.FourCopies.Walk.cut,
    `Katznelson.FourCopies.Walk.all_ranks,
    `Katznelson.FourCopies.Radices.before_lag,
    `Katznelson.Eleven.Loom.prefix_value,
    `Katznelson.Eleven.Tempo.Checks,
    `Katznelson.Eleven.Tempo.tested_near,
    `Katznelson.Eleven.Tempo.finite_comparison,
    `Katznelson.Eleven.Loom.engine,
    `Katznelson.Eleven.Refreshing.install,
    `Katznelson.Eleven.Tempo.settled_ae,
    `Katznelson.Eleven.Tempo.stable_assignment,
    `Katznelson.Eleven.Tempo.unique_profile,
    `Katznelson.Eleven.Tempo.classify,
    `Katznelson.Eleven.Charts.Atlas,
    `Katznelson.Eleven.Charts.lemma27_1,
    `Katznelson.Eleven.Charts.area_planes,
    `Katznelson.Eleven.Charts.chart_levels,
    `Katznelson.Eleven.Charts.overlap,
    `Katznelson.Eleven.Charts.exclude,
    `Katznelson.Eleven.Tempo.lit,
    `Katznelson.Eleven.Tempo.proposition27_2,
    `Katznelson.Eleven.Tempo.within,
    `Katznelson.Eleven.Tempo.thin,
    `Katznelson.Eleven.Tempo.lemma28_1,
    `Katznelson.Eleven.Tempo.lag_error,
    `Katznelson.Eleven.Tempo.Classifies.recover,
    `Katznelson.Eleven.Tempo.Classifies.transfer,
    `Katznelson.Eleven.Tempo.eleven,
    `Katznelson.Eleven.Tempo.avoids,
    `Katznelson.Eleven.Tempo.Classifies.result,
    `Katznelson.Examples.corollary29_1,
    `Katznelson.Examples.bounded_finite,
    `Katznelson.Examples.bounded_limit,
    `Katznelson.Examples.bounded_all,
    `Katznelson.Eleven.Permit,
    `Katznelson.Eleven.loose,
    `Katznelson.Eleven.consecutive,
    `Katznelson.Eleven.cons11,
    `Katznelson.Eleven.needed_bohr,
    `Katznelson.Eleven.at_least_four,
    `Katznelson.Eleven.coverNumber,
    `Katznelson.Eleven.consecutiveNumber,
    `Katznelson.Eleven.range_cover,
    `Katznelson.Reading.odd_two,
    `Katznelson.Eleven.UniformFour,
    `Katznelson.Eleven.UniformFourConsecutive,
    `Katznelson.Paper.Configurations.conjecture30_1,
    `Katznelson.TailBound.proposition30_2
    ]

private def canonical (c : ConstantInfo) (e : Expr) : Expr :=
  let us := c.levelParams
  e.instantiateLevelParams us ((List.range us.length).map fun i => .param (.num `v i))

private def test (env : Environment) (a b : Expr) : String :=
  match Kernel.check env {} a, Kernel.check env {} b with
  | .ok _, .ok _ =>
    match Kernel.isDefEq env {} a b with
    | .ok true => ""
    | .ok false => "different"
    | .error _ => "conversion failure"
  | .error _, _ => "cannot type-check left"
  | _, .error _ => "cannot type-check right"

private def belongs (env : Environment) (n : Name) : Bool := Id.run do
  let some j := env.getModuleIdxFor? n | return false
  let m := env.allImportedModuleNames[j.toNat]!
  return [`Katznelson,`Covers,`Revision,`NilBohr,`Szemeredi,`Witness,`Palomar].any (fun p => p.isPrefixOf m)

private def generated (k : Name) : Bool :=
  match k with
  | .str _ s => s.startsWith "_proof_" || s.startsWith "match_" ||
      s.startsWith "_simp_" || s.startsWith "_abel_"
  | _ => false

/- Five anonymous local instances receive the package root in their generated
names. The map is explicit and bijective. Both their types and their definition
bodies are compared; references to them are expanded in the donor kernel. -/
private def aliases : List (Name × Name) := [
  (`NilBohr.Alweiss.instMeasureSpaceUnitAddCircle_nilBohr,
   `NilBohr.Alweiss.instMeasureSpaceUnitAddCircle_katznelson),
  (`NilBohr.Alweiss.instIsAddHaarMeasureUnitAddCircleVolume_nilBohr,
   `NilBohr.Alweiss.instIsAddHaarMeasureUnitAddCircleVolume_katznelson),
  (`NilBohr.Alweiss.instIsProbabilityMeasureUnitAddCircleVolume_nilBohr,
   `NilBohr.Alweiss.instIsProbabilityMeasureUnitAddCircleVolume_katznelson),
  (`Katznelson.TailBound.instMeasurableSpaceOption_revision,
   `Katznelson.TailBound.instMeasurableSpaceOption_katznelson),
  (`Katznelson.TailBound.instDiscreteMeasurableSpaceOption_revision,
   `Katznelson.TailBound.instDiscreteMeasurableSpaceOption_katznelson)]

private def visit (env : Environment) (broad : Bool) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut todo := targets
  if broad then
    for m in env.header.moduleNames, data in env.header.moduleData do
      if [`Katznelson,`Covers,`Revision,`NilBohr,`Szemeredi,`Witness,`Palomar].any (fun p => p.isPrefixOf m) then
        for c in data.constants do
          let n := c.name
          if !isPrivateName n && !n.isInternal && !generated n &&
              !c.isUnsafe && !c.isPartial then
            todo := n :: todo
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if !seen.contains n && belongs env n then
      seen := seen.insert n
      let some c := env.find? n | throw <| IO.userError s!"Missing {n}"
      todo := c.type.getUsedConstants.toList ++ todo
      if let .defnInfo d := c then
        todo := d.value.getUsedConstants.toList ++ todo
      if let .thmInfo d := c then
        if generated n then todo := d.value.getUsedConstants.toList ++ todo
      if let .inductInfo d := c then todo := d.ctors ++ todo
  return seen

/- Auxiliary proofs and match expressions can be shared or numbered differently
in the two builds. Expand the project-generated ones at their sites of use.
Check the expansion itself by kernel conversion in the original environment. -/
private def transfer (src : Environment) (e : Expr) : IO Expr := do
  let aux := fun k => (generated k || aliases.any (fun p => p.1 == k || p.2 == k)) && belongs src k
  if !e.getUsedConstants.any aux then return e
  let mut r := e
  for _ in [:100] do
    if !r.getUsedConstants.any aux then break
    r := r.replace fun t => do
      let .const k us := t | none
      guard (aux k)
      let some ci := src.find? k | none
      return (← ci.value? true).instantiateLevelParams ci.levelParams us
  unless !r.getUsedConstants.any aux && test src e r == "" do
    throw <| IO.userError "Expansion in original environment failed"
  return r

set_option maxHeartbeats 1200000 in
def main (args : List String) : IO Unit := do
  let broad := args.head? != some "--indexed-only"
  let [m,s] := (if broad then args else args.drop 1)
    | throw <| IO.userError "Pass modular and standalone build paths"
  unless (← (System.FilePath.mk m / "Palomar" / "Solution.olean").pathExists) &&
      (← (System.FilePath.mk s / "Katznelson.olean").pathExists) do
    throw <| IO.userError "Build both packages first and pass the paths to .lake/build/lib/lean"
  initSearchPath (← findSysroot)
  let base ← searchPathRef.get
  searchPathRef.set (System.FilePath.mk m :: base)
  let left ← importModules #[{module := `Palomar.Solution, importAll := true}] {}
  searchPathRef.set (System.FilePath.mk s :: base)
  let right ← importModules #[{module := `Katznelson, importAll := true}] {}
  searchPathRef.set base
  unless left.header.moduleNames.contains `Palomar.Solution &&
      !right.header.moduleNames.contains `Palomar.Solution do
    throw <| IO.userError "Wrong build products"
  let mut failed := 0
  let mut raw := 0
  let leftReach ← visit left broad
  let rightReach ← visit right broad
  let mut mapping : NameMap Name := {}
  let mut renamed : NameSet := {}
  for (a,b) in aliases do
    if broad || leftReach.contains a || rightReach.contains b then
      unless leftReach.contains a && rightReach.contains b &&
          !belongs left b && !belongs right a && !mapping.contains a && !renamed.contains b do
        throw <| IO.userError s!"Missing or ambiguous local instance: {a} vs {b}"
      mapping := mapping.insert a b
      renamed := renamed.insert b
  for n in targets do
    unless leftReach.contains n && rightReach.contains n do
      throw <| IO.userError s!"Missing indexed target {n}"
  IO.println s!"{targets.length} indexed targets present in each environment."
  let mut compared := 0
  let mut bodies := 0
  let mut aux := 0
  let all := leftReach.toList ++ rightReach.toList.filter
    (fun k => !leftReach.contains k && !renamed.contains k)
  IO.println s!"Reach: modular {leftReach.size}, standalone {rightReach.size}, union {all.length}"
  (← IO.getStdout).flush
  for n in all do
    if generated n && !targets.contains n then
      aux := aux + 1
      continue
    let counterpart := (mapping.find? n).getD n
    if (left.find? n).isNone || (right.find? counterpart).isNone then
      IO.println s!"Missing declaration {n}"
      failed := failed + 1
      continue
    compared := compared + 1
    let some x := left.find? n | throw <| IO.userError s!"No modular {n}"
    let some y := right.find? counterpart | throw <| IO.userError s!"No standalone {counterpart}"
    if counterpart != n then
      match x, y with
      | .defnInfo _, .defnInfo _ => pure ()
      | .thmInfo cx, .thmInfo cy =>
        let tx ← transfer left (canonical x cx.value)
        let ty ← transfer right (canonical y cy.value)
        unless test left tx ty == "" && test right tx ty == "" do
          throw <| IO.userError s!"Local instance proof failed to transfer: {n}"
      | _, _ => throw <| IO.userError s!"Not a matching pair of local instances: {n}"
      IO.println s!"Local instance: {n} vs {counterpart}"
    unless x.levelParams.length == y.levelParams.length && x.isTheorem == y.isTheorem do
      throw <| IO.userError s!"Different declarations for {n}"
    let a := canonical x x.type
    let b := canonical y y.type
    if a == b then raw := raw + 1
    let l := test left (← transfer left a) (← transfer right b)
    let r := test right (← transfer left a) (← transfer right b)
    if l != "" || r != "" then
      IO.println s!"{n}: left [{l}], right [{r}]"
      IO.println s!"missing from left: {b.getUsedConstants.filter (fun k => (left.find? k).isNone)}"
      IO.println s!"missing from right: {a.getUsedConstants.filter (fun k => (right.find? k).isNone)}"
      failed := failed + 1
    if let .defnInfo cx := x then
      let .defnInfo cy := y | throw <| IO.userError s!"Not a definition {n}"
      let u := canonical x cx.value
      let v := canonical y cy.value
      bodies := bodies + 1
      let lu := test left (← transfer left u) (← transfer right v)
      let ru := test right (← transfer left u) (← transfer right v)
      if lu != "" || ru != "" then
        IO.println s!"Body {n}: left [{lu}], right [{ru}]"
        IO.println s!"missing from left: {v.getUsedConstants.filter (fun k => (left.find? k).isNone)}"
        IO.println s!"missing from right: {u.getUsedConstants.filter (fun k => (right.find? k).isNone)}"
        failed := failed + 1
  IO.println s!"{bodies} definitions; {aux} generated auxiliaries expanded at use sites."
  IO.println s!"{compared} signatures; {raw} identical expressions; {failed} unresolved."
  unless failed == 0 do throw <| IO.userError "Signature comparison failed"
