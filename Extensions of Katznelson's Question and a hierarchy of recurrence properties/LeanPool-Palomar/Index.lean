import Palomar.Solution

-- 100-page version, 29 December 2026. Start with Submission.articleA through articleD.
-- The strengthened B, C and D and their auxiliary lemmas are indexed under
-- The 29 December cover revision below. The earlier variants remain accessible.
-- Use only ordinary imports; no dependence on private names.
set_option pp.universes false
set_option pp.fullNames true

-- Proposition 1.1
#check Katznelson.three_colors
#check Katznelson.Bohr.no_three
#check Katznelson.System.cover_return
#check Katznelson.System.cover_translate_return
#check Katznelson.Paper.three_cover

-- Theorem A
#check Katznelson.Revised.fullA
#check Katznelson.Submission.articleA
#check Katznelson.Revised.theoremA
#check Katznelson.Revised.RankTwoWitness
#check Katznelson.Revised.FourOpen
#check Katznelson.Revised.PolynomialReturns.FullNil
#check Katznelson.Revised.PolynomialReturns.full
#check Katznelson.theoremA
#check Katznelson.Submission.sharp
#check Katznelson.Paper.nil_four_translates
#check Katznelson.Paper.nil_every_sequence
#check Katznelson.nil_finite_list
#check Katznelson.nil_infinite
#check Katznelson.nil_progressions
#check Katznelson.bohr_corollary
#check Katznelson.Paper.four_translates
#check Katznelson.Paper.every_sequence

-- Theorem B: current Submission interface with earlier variants
#check Katznelson.Revised.paperB
#check Katznelson.Submission.articleB
#check Katznelson.Revised.RankObstruction
#check Katznelson.Lifting.fullB
#check Katznelson.Stack.Star.equation14_1

-- Theorem C: current Submission interface with earlier variants
#check Katznelson.Revised.paperC
#check Katznelson.Submission.articleC
#check Katznelson.Lifting.fullC
#check Katznelson.ZeroCase.Sections.StrictObstruction
#check Katznelson.ZeroCase.Sections.product
#check Katznelson.ZeroCase.Sections.square
#check Katznelson.ZeroCase.Window.same_witness
#check Katznelson.Lifting.Averaging.Positive.joint_iff

-- Theorem D: current Submission interface with earlier variants
#check Katznelson.Revised.theoremD
#check Katznelson.Submission.articleD
#check Katznelson.theoremB
#check Katznelson.Submission.boundaries
#check Katznelson.Routing.Layout.necessary
#check Katznelson.Refresh.moments
#check Katznelson.Paper.prescription

-- Proposition 2.1
#check Katznelson.dictionary
#check Katznelson.Paper.fixed_colors
#check Katznelson.Paper.difference_question
#check Katznelson.Paper.coloring_question

-- Lemma 2.2
#check Katznelson.coding
#check Katznelson.coding_preserving

-- Proposition 3.1
#check Katznelson.folner
#check Katznelson.Paper.folner_density
#check Katznelson.Paper.positive_iff
#check Katznelson.Paper.zero_iff

-- Corollary 4.1
#check Katznelson.exact_minima

-- Lemma 5.1
#check Katznelson.Flag.free_directions

-- Lemma 5.2
#check Katznelson.Flag.catalogue

-- Lemma 6.1
#check Katznelson.CentralShift.printed6_1
#check Katznelson.FiniteRotation.torus_rotations

-- Proposition 6.2
#check Katznelson.CentralShift.printed6_2
#check Katznelson.Flag.periodic_word
#check Katznelson.Tower.real_word
#check Katznelson.Tower.hit_simple

-- Lemma 7.1
#check Katznelson.FiniteRotation.interpolation_circle

-- Lemma 8.1
#check Katznelson.FiniteRotation.prescribed_repair

-- Lemma 9.1
#check Katznelson.FiniteRotation.Table.heights_near

-- Lemma 11.1
#check Katznelson.CentralShift.printed11_1
#check Katznelson.CentralShift.lemma11_1

-- Lemma 11.3
#check Katznelson.CentralShift.printed11_3
#check Katznelson.CentralShift.lemma11_3

-- Lemma 12.1
#check Katznelson.CompactGrid.printed12_1
#check Katznelson.CompactGrid.spacer

-- Corollary 13.1
#check Katznelson.Revised.cor13_1
#check Katznelson.Revised.Exceptional
#check Katznelson.Paper.nil_with_frequencies
#check Katznelson.exceptional
#check Katznelson.Paper.every_pattern
#check Katznelson.Paper.with_frequencies

-- Corollary 13.2
#check Katznelson.Revised.cor13_2
#check Katznelson.Revised.Eight
#check Katznelson.Paper.eight_translates
#check Katznelson.Double.large

-- Lemma 14.2 (two central graphs)
#check Katznelson.CentralShift.printed14_1
#check Katznelson.DualGraph.lemma14_1
#check Katznelson.CentralShift.equation14_3

-- Lemma 16.2
#check Katznelson.Lifting.printed16_2_graph
#check Katznelson.Lifting.printed16_2_cyclic
#check Katznelson.Lifting.lemma16_2_graph
#check Katznelson.Lifting.lemma16_2_cyclic

-- Lemma 17.1
#check Katznelson.CentralShift.printed17_1
#check Katznelson.CentralShift.lemma17_1

-- Lemma 19.1
#check Katznelson.Sampler.lemma19_1

-- Lemma 19.2
#check Katznelson.Sampler.printed19_2
#check Katznelson.Sampler.lemma19_2

-- Proposition 20.1
#check Katznelson.Lifting.skew_proposition20_1
#check Katznelson.Lifting.proposition20_1

-- Proposition 20.2
#check Katznelson.ZeroCase.Record.proposition20_2

-- Proposition 21.1
#check Katznelson.Lifting.Averaging.finite_weight_21_1
#check Katznelson.Lifting.Averaging.printed21_1
#check Katznelson.Lifting.Averaging.Positive.proposition21_1

-- Lemma 21.2
#check Katznelson.Lifting.Averaging.finite_weight_21_2
#check Katznelson.Lifting.Averaging.lemma21_2_complex
#check Katznelson.Lifting.Averaging.lemma21_2

-- Proposition 21.3
#check Katznelson.Square.proposition21_3

-- Previous version: Lemma 22.1, retained for comparison
#check Katznelson.Archive.cross

-- Previous version: Proposition 22.2, retained for comparison
#check Katznelson.force
#check Katznelson.force_cardinal
#check Katznelson.Paper.forced_support

-- Previous version: Lemma 24.1, retained for comparison
#check Katznelson.Carry.carry_test
#check Katznelson.Carry.low
#check Katznelson.Carry.high
#check Katznelson.Carry.quiet_extra
#check Katznelson.Routing.signed_record
#check Katznelson.Routing.separated_records
#check Katznelson.Routing.absolute_records

-- Previous version: Lemma 25.1, retained for comparison
#check Katznelson.Routing.color_lemma
#check Katznelson.Routing.encodes
#check Katznelson.Palette.Canvas.single
#check Katznelson.Palette.Canvas.proper

-- Previous version: Lemma 27.1, retained for comparison
#check Katznelson.Routing.Layout.read_limit
#check Katznelson.Reading.Reader.read_limit
#check Katznelson.Routing.Layout.scan
#check Katznelson.Routing.Layout.counts

-- Previous version: Corollary 28.1, retained for comparison
#check Katznelson.Revised.corollary28
#check Katznelson.finite_step
#check Katznelson.countable_step
#check Katznelson.cantor_step
#check Katznelson.Examples.printed_finite
#check Katznelson.Examples.printed_limit
#check Katznelson.Examples.printed_all

-- Proposition 30.2 (previous numbering in these names)
#check Katznelson.TailBound.Symbols.binary29_2
#check Katznelson.TailBound.proposition29_2
#check Katznelson.TailBound.zero_iff
#check Katznelson.TailBound.Symbols.rate_zero_iff

-- Lemma A.1
#check Katznelson.Sphere.cyclic_sphere
#check Katznelson.Paper.cyclic_complex

-- Lemma B.1
#check Katznelson.Hamming.uniform_exception

-- Lemma C.1
#check Katznelson.Switches.simultaneous
#check Katznelson.Switches.Kit.horizontal
#check Katznelson.Switches.Kit.high
#check Katznelson.Switches.Kit.high_rev
#check Katznelson.Switches.Kit.vertical
#check Katznelson.Switches.Kit.protected_step
#check Katznelson.Switches.Push.lateral
#check Katznelson.Switches.return_turn
#check Katznelson.Channels.product_result
#check Katznelson.Paper.local_rank
#check Katznelson.Paper.phase_step
#check Katznelson.Paper.inverse_step
#check Katznelson.Paper.later
#check Katznelson.Paper.vertical_guard
#check Katznelson.Paper.vertical_values
#check Katznelson.Paper.horizontal_values
#check Katznelson.Paper.antipode
#check Katznelson.Channels.common_max
#check Katznelson.Paper.local_data
#check Katznelson.Paper.no_weight
#check Katznelson.Paper.common_band

-- The four updated challenge statements
#check Katznelson.Submission.ArticleA
#check Katznelson.Submission.ArticleB
#check Katznelson.Submission.ArticleC
#check Katznelson.Submission.ArticleD

-- Earlier public targets retained for compatibility
#check Katznelson.Submission.minima
#check Katznelson.Submission.budget
#check Katznelson.Submission.exceptional_word

-- Sections 1.1 and 3.2: the near-half independent set
#check Katznelson.Correspondence.Kriz.section1_1
#check Katznelson.Correspondence.Kriz.near_half
#check Katznelson.Correspondence.Kriz.recurrent
#check Katznelson.Correspondence.Kriz.windows
#check Katznelson.Correspondence.Kriz.large_law
#check Katznelson.Correspondence.Kriz.from_law

-- Section 1.2: counting invariant laws
#check Katznelson.Paper.Mixtures.continuum

-- Section 1.5: compact steps from the generator and homogeneous fibres
#check Katznelson.Lifting.One.GeneratorStep
#check Katznelson.Lifting.One.generator_iff
#check Katznelson.Lifting.One.haar_orbit
#check Katznelson.Lifting.One.homogeneous
#check Katznelson.Lifting.One.all_times
#check Katznelson.Lifting.One.iter_add

-- Remark 6.3: the order of approximation
#check Katznelson.Flag.remark6_3

-- Sections 1 and 3: recurrence and density
#check Katznelson.Correspondence.MR
#check Katznelson.Correspondence.Density
#check Katznelson.Correspondence.correspondence
#check Katznelson.Correspondence.law
#check Katznelson.Correspondence.from_symmetric
#check Katznelson.Correspondence.survives
#check Katznelson.Correspondence.half
#check Katznelson.Correspondence.density_syndetic
#check Katznelson.Correspondence.consequences

-- Section 30: full correspondence for configurations
#check Katznelson.Correspondence.Patterns
#check Katznelson.Correspondence.patterns_iff
#check Katznelson.Correspondence.bounded_patterns

-- Section 1.6: statement of Conjecture 1.2 and its elementary consequences (not a proof of the general conjecture)
#check Katznelson.Paper.Threshold.Multiple
#check Katznelson.Paper.Threshold.Realization
#check Katznelson.Paper.Threshold.conjecture1_2
#check Katznelson.Paper.Threshold.necessary
#check Katznelson.Paper.Threshold.lower_bound
#check Katznelson.Paper.Threshold.finite_consequence
#check Katznelson.Paper.Threshold.vacuous
#check Katznelson.Paper.Threshold.singleton

-- Section 30: statement of Conjecture 30.1 and the ordinary specialization (not a proof of the conjecture)
#check Katznelson.Paper.Configurations.invariant
#check Katznelson.Paper.Configurations.Good
#check Katznelson.Paper.Configurations.Test
#check Katznelson.Paper.Configurations.conjecture29_1
#check Katznelson.Paper.Configurations.Single
#check Katznelson.Paper.Configurations.block_translate
#check Katznelson.Paper.Configurations.good_shifts
#check Katznelson.Paper.Configurations.pairs
#check Katznelson.Paper.Configurations.pairs_invariant
#check Katznelson.Paper.Configurations.pairs_card
#check Katznelson.Paper.Configurations.pairs_iff
#check Katznelson.Paper.Configurations.pair_test
#check Katznelson.Paper.Configurations.single_specialization

-- Nilpotency steps and incomparable tests
#check Katznelson.Steps.nil_chain
#check Katznelson.Steps.nil_point
#check Katznelson.Steps.nil_iff_each
#check Katznelson.Steps.nil_iff_arithmetic
#check Katznelson.Steps.band_eq
#check Katznelson.Steps.band_passes
#check Katznelson.Steps.Skew.impossible
#check Katznelson.Steps.Skew.exact_class
#check Katznelson.Steps.Skew.every_orbit
#check Katznelson.Steps.Skew.binomial_torus
#check Katznelson.Steps.Skew.jump_formula
#check Katznelson.Steps.Skew.no_multiple
#check Katznelson.Steps.square_top
#check Katznelson.Steps.incomparable

-- Section 1.4: exact polynomial band and skew shift
#check Katznelson.Steps.Bands.mem_iff
#check Katznelson.Steps.Bands.measurable
#check Katznelson.Steps.Bands.topological
#check Katznelson.Steps.Skew.choose_step
#check Katznelson.Steps.Skew.expand_power
#check Katznelson.Steps.Skew.character
#check Katznelson.Steps.Skew.misses_origin
#check Katznelson.Steps.Skew.ergodic_failure

-- Admissible times and the floor example
#check Katznelson.Lifting.Times.floor_linear
#check Katznelson.Lifting.Times.product
#check Katznelson.Lifting.Times.outer
#check Katznelson.Lifting.Times.ordinary
#check Katznelson.Lifting.Times.bad_gp
#check Katznelson.Lifting.Times.bad_time
#check Katznelson.Lifting.Times.misses
#check Katznelson.Lifting.Times.excluded

-- Distal ranks and the test hierarchies
#check Katznelson.Drive.first_class
#check Katznelson.Drive.rank_pad
#check Katznelson.Drive.down
#check Katznelson.Drive.strict_D
#check Katznelson.Drive.Distal
#check Katznelson.Drive.RankLE
#check Katznelson.Drive.ExactRank
#check Katznelson.Paper.hierarchy

-- Geometric inputs and Remark 11.2
#check Katznelson.CentralShift.pivot_order
#check Katznelson.Revised.Antipodes.remark11_2
#check Katznelson.Revised.Antipodes.central

-- Earlier geometric variants still available
#check Katznelson.Spacer.spacer
#check Katznelson.Tower.Chain.unique

-- Previous Section 14: the ball variant, not (14.1) of this revision
#check Katznelson.Stack.Star.slot_flip
#check Katznelson.Stack.Star.rest_fixed
#check Katznelson.Stack.Star.negate
#check Katznelson.Stack.Star.loaded_flip
#check Katznelson.Stack.Star.sup_test
#check Katznelson.Stack.Star.captures
#check Katznelson.Stack.Star.ball_open
#check Katznelson.Stack.Star.no_hit

-- Measurable towers, returns and exact height
#check Katznelson.Lifting.Process
#check Katznelson.Lifting.Process.Pos
#check Katznelson.Lifting.Process.Part
#check Katznelson.Lifting.Process.Ergodic
#check Katznelson.Lifting.Mixture
#check Katznelson.Lifting.Mixture.components
#check Katznelson.Lifting.FiniteRank
#check Katznelson.Lifting.JoinedTower
#check Katznelson.Lifting.joined_of_distal
#check Katznelson.Lifting.CompactHeight
#check Katznelson.Lifting.compact_height_iff
#check Katznelson.Lifting.AdmissibleReturns
#check Katznelson.Lifting.OpenReturns

-- Pointwise returns at every point
#check Katznelson.ZeroCase.LinearPointwise
#check Katznelson.ZeroCase.JointPointwise

-- Generalized-polynomial tests and Definition 16.1
#check Katznelson.Expressions.Printed.integer_iff
#check Katznelson.Expressions.Printed.real_iff
#check Katznelson.Expressions.Printed.phase_iff
#check Katznelson.Expressions.Printed.phase_nil
#check Katznelson.Expressions.Printed.divisible
#check Katznelson.Expressions.Printed.PrintedGood
#check Katznelson.Expressions.Printed.printed_iff
#check Katznelson.Expressions.Printed.two
#check Katznelson.Expressions.Printed.three
#check Katznelson.Expressions.Printed.round_column
#check Katznelson.Expressions.Printed.equation16_1

-- Section 16: the lifting argument
#check Katznelson.Expressions.Jets.equation16_6
#check Katznelson.Lifting.RegisterAction.Stability.equation16_5
#check Katznelson.Lifting.RegisterAction.Cocycle.equation16_8
#check Katznelson.Lifting.JointPowers.cyclic

-- Section 16: simultaneous phase tests and closedness
#check Katznelson.Expressions.Printed.simultaneous_tests
#check Katznelson.Expressions.Printed.closed_good

-- Previous Section 19: first-power window only
#check Katznelson.ZeroCase.Window.Estimates
#check Katznelson.ZeroCase.Window.equations
#check Katznelson.ZeroCase.Window.uniform
#check Katznelson.ZeroCase.Window.first
#check Katznelson.ZeroCase.Window.last
#check Katznelson.ZeroCase.Window.exact_set
#check Katznelson.ZeroCase.Window.rotation
#check Katznelson.ZeroCase.Window.nil

-- Section 21: uniform limits, offsets and phases
#check Katznelson.Lifting.Averaging.Walsh.uniform
#check Katznelson.Lifting.Averaging.Joint.limit_of_generated
#check Katznelson.Lifting.Averaging.Windows.trivial_phase
#check Katznelson.Lifting.Averaging.Windows.complex_turn
#check Katznelson.Lifting.Averaging.deviation_max
#check Katznelson.Lifting.Averaging.deviation_add
#check Katznelson.Lifting.Averaging.returns_exact
#check Katznelson.Lifting.Averaging.Joining.equation21_4
#check Katznelson.Lifting.Averaging.Positive.ordinary_positive

-- Section 21: the two generators and complex invariant projection
#check Katznelson.Lifting.Averaging.Plane.of_pair
#check Katznelson.Lifting.Averaging.Plane.of_pair_axes
#check Katznelson.Lifting.Averaging.Joint.step_homogeneous
#check Katznelson.Lifting.Averaging.Plane.fixed_iff
#check Katznelson.Lifting.Averaging.Plane.projected
#check Katznelson.Lifting.Averaging.windows
#check Katznelson.Lifting.Averaging.inside

-- Section 21: simultaneous roots and translated example
#check Katznelson.Lifting.Averaging.Positive.jointly_intersective
#check Katznelson.Lifting.Averaging.Positive.translatedPair_roots
#check Katznelson.Lifting.Averaging.Positive.translatedPair_passes

-- Section 21: compression and normalization of the weights
#check Katznelson.Lifting.Averaging.Weight.as_sum
#check Katznelson.Lifting.Averaging.Weight.sum_coeff
#check Katznelson.Lifting.Averaging.Weight.nonneg
#check Katznelson.Lifting.Averaging.Weight.supported
#check Katznelson.Lifting.Averaging.Weight.outside
#check Katznelson.Lifting.Averaging.Weight.Ordinary.display

-- Polynomial tools for Section 21
#check Katznelson.Lifting.Averaging.FinitePattern.strong
#check Katznelson.Layers.tower_return

-- Additional finite rotation forms
#check Katznelson.FiniteRotation.finite_rotations
#check Katznelson.Paper.rotations_complex

-- Worked examples and supporting statements
#check Katznelson.Examples.single_distance
#check Katznelson.Examples.three_distances
#check Katznelson.Reading.odd_profile
#check Katznelson.Examples.printed_eight
#check Katznelson.Examples.seconds
#check Katznelson.Examples.thirds
#check Katznelson.Examples.finite_words
#check Katznelson.Examples.limit_words
#check Katznelson.Examples.all_words
#check Katznelson.Examples.table_counts
#check Katznelson.Examples.lexicographic
#check Katznelson.Examples.four_batch
#check Katznelson.Examples.fourth
#check Katznelson.Examples.separating_sets
#check Katznelson.Examples.actual_four
#check Katznelson.Examples.proper_size
#check Katznelson.Examples.exact_prescription
#check Katznelson.Rotations.bohr_iff
#check Katznelson.Paper.equicontinuous_iff
#check Katznelson.Paper.second_difference
#check Katznelson.Paper.top_bohr
#check Katznelson.Paper.complement_test
#check Katznelson.Paper.minimal_iff
#check Katznelson.Paper.returns_iff
#check Katznelson.Paper.invariant_iff
#check Katznelson.Paper.ergodic_iff
#check Katznelson.Paper.identifies
#check Katznelson.Paper.interpolation_example
#check Katznelson.Paper.frontier_index
#check Katznelson.Paper.probe_number
#check Katznelson.Paper.symmetric_bound

/-! ## The 29 December cover revision -/

-- B: the exact rank and a four-cover
#check Katznelson.Stack.Clock.paperB
#check Katznelson.Stack.Clock.CoveredRank
#check Katznelson.Stack.Clock.construction
#check Katznelson.Stack.Clock.times
#check Katznelson.Stack.Clock.trial_point
#check Katznelson.Stack.Clock.select
#check Katznelson.ShortCover.torus_rank
#check Katznelson.ShortCover.bohr_of_rank
#check Katznelson.ShortCover.optimalB

-- C: point tests, measure tests and a single four-cover
#check Katznelson.Revised.paperC_four
#check Katznelson.ZeroCase.Clock.CoveredObstruction
#check Katznelson.ZeroCase.Clock.obstruction
#check Katznelson.ZeroCase.Clock.admissible
#check Katznelson.ZeroCase.Clock.pointwise
#check Katznelson.ZeroCase.Clock.joint
#check Katznelson.ShortCover.optimalC

-- D: realizing the boundary with eleven consecutive translates
#check Katznelson.Revised.paperD_eleven
#check Katznelson.Eleven.Tempo.complete
#check Katznelson.Eleven.Tempo.antichain_result
#check Katznelson.Eleven.Tempo.Result
#check Katznelson.Eleven.Tempo.ElevenHits
#check Katznelson.Eleven.Tempo.words

-- Lemma 14.1 and the new window in (14.1)
#check Katznelson.ShortCover.lemma14_1
#check Katznelson.ShortCover.Margin
#check Katznelson.ShortCover.margin
#check Katznelson.ShortCover.f
#check Katznelson.ShortCover.f_cont
#check Katznelson.ShortCover.relation
#check Katznelson.ShortCover.not_all_zero
#check Katznelson.ShortCover.visit
#check Katznelson.ShortCover.uniform_visit
#check Katznelson.Stack.Clock.equation14_1

-- Section 19: (19.1) to (19.5) on the observed words
#check Katznelson.ZeroCase.Clock.times
#check Katznelson.ZeroCase.Clock.model
#check Katznelson.ZeroCase.Clock.build
#check Katznelson.ZeroCase.Clock.delta
#check Katznelson.ZeroCase.Clock.observable_max
#check Katznelson.ZeroCase.Clock.window_limit
#check Katznelson.ZeroCase.Clock.revised_set
#check Katznelson.ZeroCase.Clock.Estimates
#check Katznelson.ZeroCase.Clock.equations
#check Katznelson.ZeroCase.Clock.same_window

-- Section 21: the observed windows, phase at one and placement at five
#check Katznelson.ZeroCase.Clock.V
#check Katznelson.ZeroCase.Clock.subadd
#check Katznelson.ZeroCase.Clock.fifth_window
#check Katznelson.ZeroCase.Clock.subwindow
#check Katznelson.ZeroCase.Clock.exact_windows
#check Katznelson.ZeroCase.Clock.equation21_2
#check Katznelson.ZeroCase.Clock.late
#check Katznelson.Lifting.Averaging.Positive.send_five
#check Katznelson.Lifting.Averaging.Positive.near_five

-- Lemma 22.1, Proposition 22.2: directed restrictions and arbitrary dilation
#check Katznelson.Eleven.Tempo.recode
#check Katznelson.Eleven.Directed
#check Katznelson.Eleven.Good
#check Katznelson.Eleven.Directed.cross
#check Katznelson.Eleven.Directed.unique
#check Katznelson.Eleven.Directed.cardinal
#check Katznelson.Eleven.spread
#check Katznelson.Eleven.gaps
#check Katznelson.Eleven.lemma22_1
#check Katznelson.Eleven.Diagram
#check Katznelson.Eleven.Diagram.common
#check Katznelson.Eleven.Diagram.start_by
#check Katznelson.Eleven.ChartsAt
#check Katznelson.Eleven.separate_tests
#check Katznelson.Eleven.ChartsAt.test
#check Katznelson.Eleven.proposition22_2
#check Katznelson.Eleven.Available.force

-- Sections 23 and 24: simultaneous comparison devices
#check Katznelson.Gears.Labels.directed
#check Katznelson.Gears.Labels.all_tests
#check Katznelson.Gears.chooseWheel
#check Katznelson.Stages.Interval.separate
#check Katznelson.Stages.Interval.lagRead
#check Katznelson.Stages.schedule
#check Katznelson.Watch.Flow.single
#check Katznelson.Watch.Flow.paired

-- Section 25: alternative uniform comparison and two tests
#check Katznelson.Eleven.Near
#check Katznelson.Eleven.Program.Runs.jump
#check Katznelson.Eleven.Program.Runs.comparison
#check Katznelson.Eleven.Tempo.comparisons
#check Katznelson.Eleven.Device.Sound.local_step
#check Katznelson.Eleven.Device.Sound.solo
#check Katznelson.Eleven.Device.Sound.dual
#check Katznelson.Eleven.Device.exact_lag
#check Katznelson.Eleven.Tempo.two_tests
#check Katznelson.Eleven.Tempo.vanishing
#check Katznelson.Eleven.Tempo.first
#check Katznelson.Eleven.Tempo.second
#check Katznelson.Eleven.Tempo.separate
#check Katznelson.Eleven.Tempo.positive
#check Katznelson.FourCopies.update
#check Katznelson.FourCopies.low_phase
#check Katznelson.FourCopies.digit_step
#check Katznelson.FourCopies.lemma25_1
#check Katznelson.FourCopies.quiet_lag
#check Katznelson.FourCopies.reverse_phase
#check Katznelson.Eleven.Tempo.lemma25_2
#check Katznelson.Eleven.Tempo.pure_one
#check Katznelson.FourCopies.Radices
#check Katznelson.FourCopies.Walk
#check Katznelson.FourCopies.Walk.limited
#check Katznelson.FourCopies.Walk.cut
#check Katznelson.FourCopies.Walk.all_ranks
#check Katznelson.FourCopies.Radices.before_lag
#check Katznelson.Eleven.Loom.prefix_value
#check Katznelson.Eleven.Tempo.Checks
#check Katznelson.Eleven.Tempo.tested_near
#check Katznelson.Eleven.Tempo.finite_comparison

-- Section 26: profile assignment and uniqueness
#check Katznelson.Eleven.Loom.engine
#check Katznelson.Eleven.Refreshing.install
#check Katznelson.Eleven.Tempo.settled_ae
#check Katznelson.Eleven.Tempo.stable_assignment
#check Katznelson.Eleven.Tempo.unique_profile
#check Katznelson.Eleven.Tempo.classify

-- Lemma 27.1 and Proposition 27.2: sphere tests and common bits
#check Katznelson.Eleven.Charts.Atlas
#check Katznelson.Eleven.Charts.lemma27_1
#check Katznelson.Eleven.Charts.area_planes
#check Katznelson.Eleven.Charts.chart_levels
#check Katznelson.Eleven.Charts.overlap
#check Katznelson.Eleven.Charts.exclude
#check Katznelson.Eleven.Tempo.lit
#check Katznelson.Eleven.Tempo.proposition27_2
#check Katznelson.Eleven.Tempo.within
#check Katznelson.Eleven.Tempo.thin

-- Lemma 28.1 and the coding of measures
#check Katznelson.Eleven.Tempo.lemma28_1
#check Katznelson.Eleven.Tempo.lag_error
#check Katznelson.Eleven.Tempo.Classifies.recover
#check Katznelson.Eleven.Tempo.Classifies.transfer
#check Katznelson.Eleven.Tempo.eleven
#check Katznelson.Eleven.Tempo.avoids
#check Katznelson.Eleven.Tempo.Classifies.result

-- Corollary 29.1 and Question 29.2 (bounds only)
#check Katznelson.Examples.corollary29_1
#check Katznelson.Examples.bounded_finite
#check Katznelson.Examples.bounded_limit
#check Katznelson.Examples.bounded_all
#check Katznelson.Eleven.Permit
#check Katznelson.Eleven.loose
#check Katznelson.Eleven.consecutive
#check Katznelson.Eleven.cons11
#check Katznelson.Eleven.needed_bohr
#check Katznelson.Eleven.at_least_four
#check Katznelson.Eleven.coverNumber
#check Katznelson.Eleven.consecutiveNumber
#check Katznelson.Eleven.range_cover
#check Katznelson.Reading.odd_two
#check Katznelson.Eleven.UniformFour
#check Katznelson.Eleven.UniformFourConsecutive

-- Section 30: open statement and proved measurable result
#check Katznelson.Paper.Configurations.conjecture30_1
#check Katznelson.TailBound.proposition30_2

-- Kernel dependencies of the main statements
#print axioms Katznelson.three_colors
#print axioms Katznelson.Revised.fullA
#print axioms Katznelson.Revised.paperB
#print axioms Katznelson.Revised.paperC
#print axioms Katznelson.Revised.theoremD
#print axioms Katznelson.dictionary
#print axioms Katznelson.coding
#print axioms Katznelson.folner
#print axioms Katznelson.exact_minima
#print axioms Katznelson.Flag.free_directions
#print axioms Katznelson.Flag.catalogue
#print axioms Katznelson.CentralShift.printed6_1
#print axioms Katznelson.CentralShift.printed6_2
#print axioms Katznelson.FiniteRotation.interpolation_circle
#print axioms Katznelson.FiniteRotation.prescribed_repair
#print axioms Katznelson.FiniteRotation.Table.heights_near
#print axioms Katznelson.CentralShift.printed11_1
#print axioms Katznelson.CentralShift.printed11_3
#print axioms Katznelson.CompactGrid.printed12_1
#print axioms Katznelson.Revised.cor13_1
#print axioms Katznelson.Revised.cor13_2
#print axioms Katznelson.CentralShift.printed14_1
#print axioms Katznelson.Lifting.printed16_2_graph
#print axioms Katznelson.CentralShift.printed17_1
#print axioms Katznelson.Sampler.lemma19_1
#print axioms Katznelson.Sampler.printed19_2
#print axioms Katznelson.Lifting.skew_proposition20_1
#print axioms Katznelson.ZeroCase.Record.proposition20_2
#print axioms Katznelson.Lifting.Averaging.finite_weight_21_1
#print axioms Katznelson.Lifting.Averaging.finite_weight_21_2
#print axioms Katznelson.Square.proposition21_3
#print axioms Katznelson.Archive.cross
#print axioms Katznelson.force
#print axioms Katznelson.Carry.carry_test
#print axioms Katznelson.Routing.color_lemma
#print axioms Katznelson.Routing.Layout.read_limit
#print axioms Katznelson.Revised.corollary28
#print axioms Katznelson.TailBound.Symbols.binary29_2
#print axioms Katznelson.Sphere.cyclic_sphere
#print axioms Katznelson.Hamming.uniform_exception
#print axioms Katznelson.Switches.simultaneous
#print axioms Katznelson.Submission.articleA
#print axioms Katznelson.Submission.articleB
#print axioms Katznelson.Submission.articleC
#print axioms Katznelson.Submission.articleD
#print axioms Katznelson.Lifting.printed16_2_cyclic
#print axioms Katznelson.Lifting.Averaging.lemma21_2
#print axioms Katznelson.Revised.Antipodes.remark11_2
#print axioms Katznelson.Correspondence.correspondence
#print axioms Katznelson.Correspondence.consequences
#print axioms Katznelson.Correspondence.survives
#print axioms Katznelson.Correspondence.Kriz.section1_1
#print axioms Katznelson.Paper.Mixtures.continuum
#print axioms Katznelson.Flag.remark6_3
#print axioms Katznelson.Lifting.One.generator_iff
#print axioms Katznelson.Lifting.One.homogeneous
#print axioms Katznelson.Lifting.Averaging.Joint.step_homogeneous
#print axioms Katznelson.Lifting.Averaging.Plane.projected
#print axioms Katznelson.Paper.Threshold.singleton
#print axioms Katznelson.Paper.Threshold.finite_consequence
#print axioms Katznelson.Paper.Configurations.pairs_iff
#print axioms Katznelson.Paper.Configurations.single_specialization
#print axioms Katznelson.Steps.Bands.measurable
#print axioms Katznelson.Steps.Bands.topological
#print axioms Katznelson.Steps.Skew.ergodic_failure
#print axioms Katznelson.Lifting.Averaging.Positive.joint_iff
#print axioms Katznelson.TailBound.proposition29_2
#print axioms Katznelson.TailBound.zero_iff
#print axioms Katznelson.Stack.Star.equation14_1
#print axioms Katznelson.ZeroCase.Window.same_witness
#print axioms Katznelson.theoremA
#print axioms Katznelson.theoremB
#print axioms Katznelson.FiniteRotation.torus_rotations
#print axioms Katznelson.Flag.periodic_word
#print axioms Katznelson.Spacer.spacer
#print axioms Katznelson.Tower.Chain.unique
#print axioms Katznelson.Paper.nil_with_frequencies
#print axioms Katznelson.Paper.eight_translates
#print axioms Katznelson.finite_step
#print axioms Katznelson.Paper.nil_four_translates
#print axioms Katznelson.Paper.nil_every_sequence
#print axioms Katznelson.Paper.prescription
#print axioms Katznelson.Steps.incomparable
#print axioms Katznelson.Steps.nil_chain
#print axioms Katznelson.Steps.Skew.no_multiple
#print axioms Katznelson.countable_step
#print axioms Katznelson.cantor_step

#print axioms Katznelson.Stack.Clock.paperB
#print axioms Katznelson.Stack.Clock.construction
#print axioms Katznelson.Stack.Clock.trial_point
#print axioms Katznelson.Stack.Clock.select
#print axioms Katznelson.ShortCover.torus_rank
#print axioms Katznelson.ShortCover.bohr_of_rank
#print axioms Katznelson.ShortCover.optimalB
#print axioms Katznelson.Revised.paperC_four
#print axioms Katznelson.ZeroCase.Clock.obstruction
#print axioms Katznelson.ZeroCase.Clock.admissible
#print axioms Katznelson.ZeroCase.Clock.pointwise
#print axioms Katznelson.ZeroCase.Clock.joint
#print axioms Katznelson.ShortCover.optimalC
#print axioms Katznelson.Revised.paperD_eleven
#print axioms Katznelson.Eleven.Tempo.complete
#print axioms Katznelson.Eleven.Tempo.antichain_result
#print axioms Katznelson.Eleven.Tempo.words
#print axioms Katznelson.ShortCover.lemma14_1
#print axioms Katznelson.ShortCover.margin
#print axioms Katznelson.ShortCover.f_cont
#print axioms Katznelson.ShortCover.relation
#print axioms Katznelson.ShortCover.not_all_zero
#print axioms Katznelson.ShortCover.visit
#print axioms Katznelson.ShortCover.uniform_visit
#print axioms Katznelson.Stack.Clock.equation14_1
#print axioms Katznelson.ZeroCase.Clock.model
#print axioms Katznelson.ZeroCase.Clock.build
#print axioms Katznelson.ZeroCase.Clock.observable_max
#print axioms Katznelson.ZeroCase.Clock.window_limit
#print axioms Katznelson.ZeroCase.Clock.revised_set
#print axioms Katznelson.ZeroCase.Clock.equations
#print axioms Katznelson.ZeroCase.Clock.same_window
#print axioms Katznelson.ZeroCase.Clock.subadd
#print axioms Katznelson.ZeroCase.Clock.fifth_window
#print axioms Katznelson.ZeroCase.Clock.subwindow
#print axioms Katznelson.ZeroCase.Clock.exact_windows
#print axioms Katznelson.ZeroCase.Clock.equation21_2
#print axioms Katznelson.ZeroCase.Clock.late
#print axioms Katznelson.Lifting.Averaging.Positive.send_five
#print axioms Katznelson.Lifting.Averaging.Positive.near_five
#print axioms Katznelson.Eleven.Tempo.recode
#print axioms Katznelson.Eleven.Directed.cross
#print axioms Katznelson.Eleven.Directed.unique
#print axioms Katznelson.Eleven.Directed.cardinal
#print axioms Katznelson.Eleven.lemma22_1
#print axioms Katznelson.Eleven.Diagram.common
#print axioms Katznelson.Eleven.Diagram.start_by
#print axioms Katznelson.Eleven.separate_tests
#print axioms Katznelson.Eleven.ChartsAt.test
#print axioms Katznelson.Eleven.proposition22_2
#print axioms Katznelson.Eleven.Available.force
#print axioms Katznelson.Gears.Labels.directed
#print axioms Katznelson.Gears.Labels.all_tests
#print axioms Katznelson.Gears.chooseWheel
#print axioms Katznelson.Stages.Interval.separate
#print axioms Katznelson.Stages.Interval.lagRead
#print axioms Katznelson.Stages.schedule
#print axioms Katznelson.Watch.Flow.single
#print axioms Katznelson.Watch.Flow.paired
#print axioms Katznelson.Eleven.Program.Runs.jump
#print axioms Katznelson.Eleven.Program.Runs.comparison
#print axioms Katznelson.Eleven.Tempo.comparisons
#print axioms Katznelson.Eleven.Device.Sound.local_step
#print axioms Katznelson.Eleven.Device.Sound.solo
#print axioms Katznelson.Eleven.Device.Sound.dual
#print axioms Katznelson.Eleven.Device.exact_lag
#print axioms Katznelson.Eleven.Tempo.two_tests
#print axioms Katznelson.Eleven.Tempo.vanishing
#print axioms Katznelson.Eleven.Tempo.first
#print axioms Katznelson.Eleven.Tempo.second
#print axioms Katznelson.Eleven.Tempo.separate
#print axioms Katznelson.Eleven.Tempo.positive
#print axioms Katznelson.FourCopies.update
#print axioms Katznelson.FourCopies.low_phase
#print axioms Katznelson.FourCopies.digit_step
#print axioms Katznelson.FourCopies.lemma25_1
#print axioms Katznelson.FourCopies.quiet_lag
#print axioms Katznelson.FourCopies.reverse_phase
#print axioms Katznelson.Eleven.Tempo.lemma25_2
#print axioms Katznelson.Eleven.Tempo.pure_one
#print axioms Katznelson.FourCopies.Walk.limited
#print axioms Katznelson.FourCopies.Walk.cut
#print axioms Katznelson.FourCopies.Walk.all_ranks
#print axioms Katznelson.FourCopies.Radices.before_lag
#print axioms Katznelson.Eleven.Loom.prefix_value
#print axioms Katznelson.Eleven.Tempo.tested_near
#print axioms Katznelson.Eleven.Tempo.finite_comparison
#print axioms Katznelson.Eleven.Loom.engine
#print axioms Katznelson.Eleven.Refreshing.install
#print axioms Katznelson.Eleven.Tempo.settled_ae
#print axioms Katznelson.Eleven.Tempo.stable_assignment
#print axioms Katznelson.Eleven.Tempo.unique_profile
#print axioms Katznelson.Eleven.Tempo.classify
#print axioms Katznelson.Eleven.Charts.lemma27_1
#print axioms Katznelson.Eleven.Charts.area_planes
#print axioms Katznelson.Eleven.Charts.chart_levels
#print axioms Katznelson.Eleven.Charts.overlap
#print axioms Katznelson.Eleven.Charts.exclude
#print axioms Katznelson.Eleven.Tempo.proposition27_2
#print axioms Katznelson.Eleven.Tempo.within
#print axioms Katznelson.Eleven.Tempo.thin
#print axioms Katznelson.Eleven.Tempo.lemma28_1
#print axioms Katznelson.Eleven.Tempo.lag_error
#print axioms Katznelson.Eleven.Tempo.Classifies.recover
#print axioms Katznelson.Eleven.Tempo.Classifies.transfer
#print axioms Katznelson.Eleven.Tempo.eleven
#print axioms Katznelson.Eleven.Tempo.avoids
#print axioms Katznelson.Eleven.Tempo.Classifies.result
#print axioms Katznelson.Examples.corollary29_1
#print axioms Katznelson.Examples.bounded_finite
#print axioms Katznelson.Examples.bounded_limit
#print axioms Katznelson.Examples.bounded_all
#print axioms Katznelson.Eleven.cons11
#print axioms Katznelson.Eleven.needed_bohr
#print axioms Katznelson.Eleven.at_least_four
#print axioms Katznelson.Eleven.range_cover
#print axioms Katznelson.Reading.odd_two
#print axioms Katznelson.TailBound.proposition30_2

/-! ## Literal readings of the headline results
These examples use the four theorems, with ordinary imports and no extra assumptions.
The return and nonreturn conditions are printed out in the statements for comparison
with pp. 5, 7, 8 and 9. The full theorems above also provide additional conclusions. -/
namespace Katznelson.Reader
open MeasureTheory Set Filter Topology TopologicalSpace
open Drive CentralShift Lifting Paper Revised ZeroCase
open scoped Tower.Chain
open scoped Matrix.Norms.L2Operator Drive

-- Theorem A. One set of positive distances. The rank assertion is on the
-- compact extension, not on the subshift. The offsets are 0, 1, 2, 3.
example :
    ∃ (R : Set ℕ) (Y : Binary), 0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧
      (∀ (X : Type) [TopologicalSpace X] (T : X ≃ₜ X), NilBohr.NilSystems.IsNil X T →
        ∀ (x : X) (V : Set X), IsOpen V → x ∈ V →
          {r : ℕ | r ∈ R ∧ T^[r] x ∈ V}.Infinite) ∧
      (∀ {ι : Type} [Finite ι] (X : ι → Type) [∀ i, TopologicalSpace (X i)]
        (T : ∀ i, X i ≃ₜ X i), (∀ i, NilBohr.NilSystems.IsNil (X i) (T i)) →
        ∀ (x : ∀ i, X i) (V : ∀ i, Set (X i)), (∀ i, IsOpen (V i)) → (∀ i, x i ∈ V i) →
        ∀ p : ι → ℤ → ℤ, (∀ i, ∃ q : Polynomial ℝ, q.eval 0 = 0 ∧
          ∀ n : ℤ, q.eval (n : ℝ) = (p i n : ℝ)) →
        {r : ℕ | r ∈ R ∧ ∀ i, (T i ^ p i r) (x i) ∈ V i}.Infinite) ∧
      (∃ (p : ℕ) (_ : NeZero p), 2 ≤ p ∧
        ∃ (P : Periods) (T : P.Base × Twin p ≃ₜ P.Base × Twin p),
          (∃ A : P.Base → Twin p, Continuous A ∧ ∀ x g, T (x,g) = (P.shift 1 x,A x * g)) ∧
          Strict T ∧ Distal (action T) ∧ ExactRank 2 (action T) ∧
          ∃ U, IsOpen U ∧ U.Nonempty ∧
            (⋃ i : Fin 4, (T : _ → _)^[i.val] ⁻¹' U) = univ ∧
            ∀ r ∈ R, U ∩ (T : _ → _)^[r] ⁻¹' U = ∅) ∧
      (∀ x, Dense (Set.range (fun n : ℤ => (shift Y ^ n) x))) ∧
      (∃! μ : ProbabilityMeasure Y.states, MeasurePreserving (shift Y) (μ : Measure _) μ) ∧
      IsClopen Y.one ∧ Y.one.Nonempty ∧
      (⋃ i : Fin 4, (shift Y : _ → _)^[i.val] ⁻¹' Y.one) = univ ∧
      ∀ r ∈ R, Y.one ∩ (shift Y : _ → _)^[r] ⁻¹' Y.one = ∅ := by
  obtain ⟨R,Y,h0,h4,_,hn,_,hr,hp,_,_,hc,⟨hm,hu⟩,⟨_,hne,he,hf⟩,_⟩ := Submission.articleA
  exact ⟨R,Y,h0,h4,hn,hp,hr,hm,hu,hc,hne,he,hf⟩

-- The same positive-measure test occurs in B and C. In particular, it is
-- not an intersection with an event that is allowed to depend on the time.
private theorem read_measure {R : Set ℕ} {Y : Process} (h : AdmissibleReturns R Y) :
    ∀ A : Set Y.Y, MeasurableSet A → 0 < Y.μ A →
    ∀ (k : ℕ) (q : Fin k → ℤ → ℤ), (∀ i, Witness.Admissible (q i)) →
    ∀ L : ℕ, ∃ t ∈ R, L < t ∧ 0 < Y.μ (A ∩ ⋂ i, Y.R (q i t) ⁻¹' A) := by
  intro A hm ha k q hq L
  obtain ⟨t,ht,hl,_,hp⟩ := h A ⟨hm,ha⟩ k q hq L
  refine ⟨t,ht,hl,lt_of_lt_of_le hp (measure_mono ?_)⟩
  intro x hx
  obtain ⟨hxA,hxq⟩ := Y.mem.mp hx
  exact ⟨hxA,mem_iInter.mpr (fun i => hxq (q i) ⟨i,rfl⟩)⟩

-- Theorem B. The two rank bounds, including their strictness at n+1,
-- refer to the same transformation that fails the return test.
example : ∀ n : ℕ, 0 < n → ∃ D : Set ℕ, 0 ∉ D ∧
      (∀ Y, Mixture (FiniteRank n) Y →
        ∀ A : Set Y.Y, MeasurableSet A → 0 < Y.μ A →
        ∀ (k : ℕ) (q : Fin k → ℤ → ℤ), (∀ i, Witness.Admissible (q i)) →
        ∀ L : ℕ, ∃ t ∈ D, L < t ∧ 0 < Y.μ (A ∩ ⋂ i, Y.R (q i t) ⁻¹' A)) ∧
      (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
        (T : System Z), T.Minimal → RankLE n T →
        ∀ V, IsOpen V → V.Nonempty → ∀ (k : ℕ) (q : Fin k → ℤ → ℤ),
          (∀ i, Witness.Admissible (q i)) → ∀ L : ℕ,
          ∃ t ∈ D, L < t ∧ ∃ x ∈ V, ∀ i, T (q i t) x ∈ V) ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
        (_ : MeasurableSpace X) (_ : BorelSpace X) (T : X ≃ₜ X) (U : Set X)
        (μ : ProbabilityMeasure X) (he : (action T).ErgodicLaw μ),
        Strict T ∧ Distal (action T) ∧ RankLE (n+1) (action T) ∧ ¬ RankLE n (action T) ∧
        IsOpen U ∧ U.Nonempty ∧ 0 < (μ : Measure X) U ∧
        (⋃ i : Fin 4, (T : X → X)^[i.val] ⁻¹' U) = Set.univ ∧
        (∀ t ∈ D, U ∩ (T : X → X)^[t] ⁻¹' U = ∅) ∧
        Ergodic T (μ : Measure X) ∧ CompactHeight (n+1) (measured he.1) ∧
        ¬ Mixture (FiniteRank n) (measured he.1) := by
  intro n hn
  obtain ⟨D,h0,h1,h2,X,τ,c,m,b,hb,T,U,μ,he,hs,hd,⟨hr,hl⟩,⟨ho,hu,hcover,hmiss⟩,rest⟩ := Submission.articleB n hn
  exact ⟨D,h0,fun Y hY => read_measure (h1 Y hY),@h2,X,τ,c,m,b,hb,T,U,μ,he,
    hs,hd,hr,hl (Nat.succ_ne_zero _),ho,hu,
    (positive_open ((minimal_iff T).mpr hs.1) he.1 ho hu).2,hcover,hmiss,rest⟩

open Dynamics UniformSpace
open scoped Uniformity

-- Theorem C. The positive claims hold on the same S; the point y is
-- fixed before t is chosen. The entropy below is topological entropy.
example : ∃ S : Set ℕ, 0 ∉ S ∧
      (∀ Y, Mixture JoinedTower Y →
        ∀ A : Set Y.Y, MeasurableSet A → 0 < Y.μ A →
        ∀ (k : ℕ) (q : Fin k → ℤ → ℤ), (∀ i, Witness.Admissible (q i)) →
        ∀ L : ℕ, ∃ t ∈ S, L < t ∧ 0 < Y.μ (A ∩ ⋂ i, Y.R (q i t) ⁻¹' A)) ∧
      (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
        (T : System Z), T.Minimal → Distal T →
        ∀ V, IsOpen V → V.Nonempty → ∀ (k : ℕ) (q : Fin k → ℤ → ℤ),
          (∀ i, Witness.Admissible (q i)) → ∀ L : ℕ,
          ∃ t ∈ S, L < t ∧ ∃ x ∈ V, ∀ i, T (q i t) x ∈ V) ∧
      (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
        (T : System Z), T.Minimal → Distal T → ∀ (y : Z) (V : Set Z), V ∈ 𝓝 y →
        ∀ ℓ L : ℕ, ∃ t ∈ S, L < t ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ ℓ → T ((j:ℤ)*t) y ∈ V) ∧
      ∃ (X : Set Ω) (_ : IsClosed X) (_ : X.Nonempty) (T : X ≃ₜ X)
        (μ : ProbabilityMeasure X) (U : Set X),
        Strict T ∧
        (∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧
          ∀ W ∈ 𝓤 X, ∀ᶠ i in atTop, ∀ x, (x,T^[n i] x) ∈ W) ∧
        Ergodic T (μ : Measure X) ∧
        Ergodic (Prod.map T T) ((μ : Measure X).prod (μ : Measure X)) ∧
        coverEntropy T Set.univ = 0 ∧ IsOpen U ∧ U.Nonempty ∧ 0 < (μ : Measure X) U ∧
        (⋃ i : Fin 4, (T : X → X)^[i.val] ⁻¹' U) = Set.univ ∧
        ∀ t ∈ S, U ∩ (T : X → X)^[t] ⁻¹' U = ∅ := by
  obtain ⟨S,h0,h1,h2,h3,_,_,X,hc,hne,T,μ,U,hs,hr,hw,hsq,hent,ho,hu,hcover,hf⟩ := Submission.articleC
  refine ⟨S,h0,fun Y hY => read_measure (h1 Y hY),@h2,?_,X,hc,hne,T,μ,U,hs,hr,hw.1,hsq,hent,ho,hu,
    (positive_open ((minimal_iff T).mpr hs.1) ((ergodic_iff T μ).mpr hw.1).1 ho hu).2,hcover,hf⟩
  intro Z τ c m A _ hd y V hv ℓ L
  obtain ⟨t,ht,hl,hq⟩ := h3 A hd y V hv (ℓ+1) (fun i => (i.val : ℤ)) (L+1)
  exact ⟨t,ht,hl,fun j _ hj => hq ⟨j,Nat.lt_succ_of_le hj⟩⟩

-- Theorem D. Only an injection is forced, but the particular witness
-- realizes the entire parameter space up to homeomorphism.
example : ∀ P : Set (ℕ → Bool), P.Nonempty → IsClosed P →
    ∃ R : Set ℕ, 0 ∉ R ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
        [Nonempty X] [MeasurableSpace X] [BorelSpace X] (T : X ≃ₜ X),
        (∀ x, Dense (Set.range (fun n : ℤ => (T ^ n) x))) →
        (∃ U, IsOpen U ∧ U.Nonempty ∧ ∀ r ∈ R, U ∩ (T : X → X)^[r] ⁻¹' U = ∅) →
        Nonempty (P ↪ {μ : ProbabilityMeasure X // Ergodic T (μ : Measure X)})) ∧
      ∃ Y : Binary, (∀ x, Dense (Set.range (fun n : ℤ => (shift Y ^ n) x))) ∧
        Nonempty (P ≃ₜ {μ : ProbabilityMeasure Y.states // Ergodic (shift Y) (μ : Measure _)}) ∧
        Y.one.Nonempty ∧ (∀ r ∈ R, Y.one ∩ (shift Y : _ → _)^[r] ⁻¹' Y.one = ∅) ∧
        (⋃ i : Fin 11, (shift Y : _ → _)^[i.val] ⁻¹' Y.one) = Set.univ :=
  Submission.articleD

end Katznelson.Reader

namespace Katznelson.CheckC
open Set Palette Spin FiniteRotation Switches
open scoped Real

/-! ## Reading the guards and both orientations of Lemma C.1
The following checks use the output of the lemma, with the same order m
for both directions. Inverse rotation is multiplication by twist m (-1).
The statement is valid before making any specialized choice of m. -/
example {B m : ℕ} {b : Fin B} {ε δ : ℝ} {f g : Line B}
    (h : Push b m ε f g) (he : 0 ≤ ε) (hp : max (π/2 * ε) ε < δ) :
    (∀ i, |scores g i - scores f i| < δ ∧
      dist (angle (scores g) i) (angle (scores f) i) < δ) ∧
    (∀ i ≠ b, scores g i = scores f i) ∧
    (∀ i ≤ b, angle (scores g) i = angle (scores f) i) ∧
    (∀ i < b, (g i).phase = (f i).phase) ∧
    dist (rot (g b).phase) (twist m 1 * rot (f b).phase) < δ ∧
    dist (rot (f b).phase) (twist m (-1) * rot (g b).phase) < δ ∧
    ∀ j > b, (angle (scores f) j ≠ shut ∨ angle (scores g) j ≠ shut) →
      dist (rot (g j).phase) (rot (f j).phase) < δ := by
  have hl := (le_max_right _ _).trans_lt hp
  refine ⟨fun i => ⟨(h.score i).trans_lt hl, (angle_close he h.score).trans_lt
    ((le_max_left _ _).trans_lt hp)⟩,fun i hi => (h.same i hi).1,fun _ hi => h.start hi,
    h.early,h.phase.trans_lt hl,?_,?_⟩
  · rw [← spin_left (twist m 1),← mul_assoc,← twist_add,add_neg_cancel,twist_zero,
      one_mul,dist_comm]
    exact h.phase.trans_lt hl
  intro j hj ha
  apply lt_of_le_of_lt _ hl
  apply h.late j hj
  rcases ha with hf|hg
  · exact Or.inl (lt_of_not_ge fun h3 => hf (dark hj h3))
  · exact Or.inr (lt_of_not_ge fun h3 => hg (dark hj h3))

-- Equality at threshold 2 belongs to the protected case. With all
-- previous scores strictly below 2, both copies of the gate have full angle.
example {I : Type} {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ} (C : Kit B w β K U δ)
    {i : I} {b : Fin (B i)} {x : C.X} {y z : C.MasksAt}
    (h : Lift i b (w i b) C.η (C.board x y) (C.board x z)) :
    ((∃ j < b, 2 ≤ scores (C.board x y i) j) →
      C.P x z = C.P x y ∧ C.bad x z = false ∧ C.bad x y = false) ∧
    ((∀ j < b, scores (C.board x y i) j < 2) →
      angle (scores (C.board x y i)) b = full ∧ angle (scores (C.board x z i)) b = full) ∧
    ((C.bad x y = true ∨ C.bad x z = true) →
      angle (scores (C.board x y i)) b = full ∧ angle (scores (C.board x z i)) b = full) := by
  have a : (∀ j < b, scores (C.board x y i) j < 2) →
      angle (scores (C.board x y i)) b = full ∧ angle (scores (C.board x z i)) b = full :=
    fun low => ⟨lit (fun j hj => (low j hj).le), (h.action.start le_rfl).trans
      (lit fun j hj => (low j hj).le)⟩
  refine ⟨C.protected_step h, a, fun bad => a fun j hj => ?_⟩
  rcases bad with ha|ha
  · exact (light_iff _).mp ha i j
  · rw [← (h.action.same j hj.ne).1]
    exact (light_iff _).mp ha i j

end Katznelson.CheckC
