# Extensions of Katznelson's Question and a hierarchy of recurrence properties

Lean 4 formalization of the **16 December 2026** manuscript (submitting contributor: Sohail Farhangi). OpenAI Codex produced the proofs. This is a formalization for review, not a claim of independent review of the manuscript.

**Theorem A.** One set of positive multiples of four returns every prescribed point to every neighborhood infinitely often in every finite-step nilsystem. In a strictly ergodic binary subshift the same set misses all returns to a nonempty cylinder whose first four inverse translates cover the space. The proof includes the lower bound for three colors.

**Theorem B.** Given a nonempty closed subset of Cantor space, we construct return tests for which every minimal obstruction needs at least that many ergodic probabilities. The constructed binary witness has the prescribed *topological* space of ergodic probabilities. The universal bound is by cardinality, not by continuous embedding.

## Replay

Start with elan and a short checkout path. This directory contains the Lake project. Use Lean 4.36.0-rc1 and the supplied lockfile. From here:

```
lake exe cache get
lake build Katznelson Palomar.Solution
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Index.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

`Palomar/Challenge.lean` gives selected targets as propositions. `Palomar/Solution.lean` proves them. `Index.lean` prints the signatures of the mapped declarations. `Audit.lean` checks the transitive axiom dependencies of all project declarations, including private names, and rejects any dependency beyond `propext`, `Classical.choice`, and `Quot.sound`. `Replay.lean` starts with the external libraries and replays kernel declarations from all 826 project modules, then checks that the 145 indexed names are present. These checks are complementary: an axiom audit cannot identify a mistranscribed statement.

## Reading the results

The 27 rows below are in manuscript order. Names are relative to `Katznelson`. The TeX numbers are line numbers in the dated manuscript, not result numbers. Each type, including all its hypotheses, can be inspected in `Index.lean`. The table distinguishes the main assertions from the extra examples below.

| Manuscript | Lean declarations | What is checked |
|---|---|---|
| Proposition 1.1 (TeX 243) | `three_colors`, `Bohr.no_three`, `System.cover_return`, `System.cover_translate_return`, `Paper.three_cover` | Single character, signed shifts, and covers of size at most three. |
| Theorem A (TeX 261) | `theoremA`, `Submission.sharp`, `Paper.nil_four_translates`, `Paper.nil_every_sequence`, `nil_finite_list`, `nil_progressions` | One set of positive multiples of four. Infinitely many point returns in every finite-step nilsystem, but a strictly ergodic counterexample with a four-translate clopen cover. Includes the exact chromatic number. |
| Theorem B (TeX 378) | `theoremB`, `Submission.boundaries`, `Routing.Layout.necessary`, `Refresh.moments`, `Paper.prescription` | All nonempty closed profile sets: a cardinal lower bound on every minimal obstruction and a binary witness with exactly the prescribed topological ergodic boundary. No external diagram or averaging assumption. |
| Proposition 2.1 (TeX 451) | `dictionary`, `Paper.fixed_colors`, `Paper.difference_question`, `Paper.coloring_question` | Topological, syndetic-difference and chromatic recurrence. Also the fixed-color and complement reformulations. |
| Lemma 2.2 (TeX 515) | `coding`, `coding_preserving` | Includes the fixed finite translate cover when the boundary is null. |
| Proposition 3.1 (TeX 615) | `folner`, `Paper.folner_density`, `Paper.positive_iff`, `Paper.zero_iff` | The exceptional part of a basic Bohr neighborhood has upper Banach density zero. Includes the limsup of suprema over intervals. |
| Corollary 4.1 (TeX 907) | `exact_minima` | Both finite and infinite minima. |
| Lemma 5.1 (TeX 947) | `Flag.free_directions` | The codimension is at most the real dimension of the Lie group. The same plane works in every positive tail, at an arbitrary point. |
| Lemma 5.2 (TeX 1003) | `Flag.catalogue` | A countable cofinal list of compact families of tests, with arbitrary repetitions. The point and compatible metric are in the data. |
| Lemma 6.1 (TeX 1115) | `FiniteRotation.torus_rotations` | A continuous sphere-valued map on a torus and an **open** set hitting every subspace of codimension ≤ d. The pointwise bound δ/2 gives the strict supremum bound. |
| Proposition 6.2 (TeX 1133) | `Flag.periodic_word` | One period and one finite set of shifts for the whole parameter family, with the two divisibility constraints and strict error bounds. |
| Lemma 7.1 (TeX 1208) | `FiniteRotation.interpolation_circle` | Both divisibilities and the prescribed finite window. The multiplier exponent may be any integer. |
| Lemma 8.1 (TeX 1349) | `FiniteRotation.prescribed_repair` | A real lift of the required displacement, before reduction modulo the periods. The main vectors are arbitrary; at most d scalar coordinates need repair. |
| Lemma 9.1 (TeX 1417) | `FiniteRotation.Table.heights_near` | The printed lower bound on P, all sufficiently large M, the log M norm bound and the fourth-root threshold. Heights on real lifts agree on equivalent representatives. |
| Lemma 11.1 (TeX 1718) | `Spacer.spacer` | Uniform translates coupled to Haar measure. |
| Proposition 12.1 (TeX 1819) | `Tower.Chain.unique` | Unique invariant probability on the compact tower. |
| Corollary 13.1 (TeX 1884) | `Paper.nil_with_frequencies`, `NilTest.mem`, `Paper.every_pattern` | One uniformly recurrent sequence with uniform word frequencies, gaps at most four and nil-Bohr recurrent exceptions; a basic Bohr neighborhood has null exceptional part. |
| Corollary 13.2 (TeX 1913) | `Paper.eight_translates`, `Double.large` | A syndetic 2-large set of chromatic number eight and a strictly ergodic obstruction with a clopen cover by its first eight inverse translates. |
| Lemma 14.1 (TeX 2026) | `Archive.cross` | Disjointness of the two limiting graph relations. |
| Proposition 14.2 (TeX 2078) | `force`, `force_cardinal`, `Paper.forced_support` | The diagram is a hypothesis here. The conclusion includes topological support of the graph laws, not just an almost-everywhere assertion. |
| Lemma 16.1 (TeX 2404) | `Carry.carry_test`, `Carry.low`, `Carry.high`, `Carry.quiet_extra`, `Routing.signed_record`, `Routing.separated_records`, `Routing.absolute_records` | Signed mixed radix moves, either order, all unintended digits and truncation. The bounds on the designated places are explicit. |
| Lemma 17.1 (TeX 2627) | `Routing.color_lemma`, `Routing.encodes`, `Palette.Canvas.single`, `Palette.Canvas.proper` | Both conclusions for all integers and every cutoff containing the records. Includes signed differences, the carry test, actual digit addresses and gates. |
| Lemma 19.1 (TeX 2972) | `Routing.Layout.read_limit`, `Reading.Reader.read_limit`, `Routing.Layout.scan`, `Routing.Layout.counts` | The reader and the graph-law limit at prescribed eventual profiles for every invariant measure on the constructed model. No uniqueness premise. |
| Corollary 20.1 (TeX 3083) | `finite_step`, `countable_step`, `cantor_step`, `Examples.printed_finite`, `Examples.printed_limit`, `Examples.printed_all` | The three separations, both abstractly and for the printed schedules. The countable boundary includes its limit. In the last case every minimal obstruction has continuum many ergodic probabilities. |
| Lemma A.1 (TeX 3124) | `Sphere.cyclic_sphere`, `Paper.cyclic_complex` | A power of the requested order, via a direct homotopy. |
| Lemma B.1 (TeX 3192) | `Hamming.uniform_exception` | All admissible exception budgets, via finite cochains instead of Dold. |
| Lemma C.1 (TeX 3348) | `Switches.simultaneous`, `Switches.Kit.horizontal`, `Switches.Kit.high`, `Switches.Kit.high_rev`, `Switches.Kit.vertical`, `Switches.Kit.protected_step`, `Switches.Push.lateral`, `Switches.return_turn`, `Channels.product_result`, `Paper.local_rank`, `Paper.phase_step`, `Paper.inverse_step`, `Paper.later`, `Paper.vertical_guard`, `Paper.vertical_values`, `Paper.horizontal_values`, `Paper.antipode`, `Channels.common_max`, `Paper.local_data`, `Paper.no_weight`, `Paper.common_band` | One finite rank for all channels, orders, precisions and forbidden factors. Includes the two conditional rarity estimates, motion controls, and common-band spectral and independence bounds. |

## Worked examples

* In the introduction, `Steps.nil_chain` proves equality with Bohr recurrence at step one and the strict inclusions at all higher steps. `Steps.band_eq` checks the exact closed interval [1/4,3/4]. The proof of `Steps.band_passes` is a direct orbit-closure argument, not an application of the multiple measurable recurrence theorem of Frantzikinakis–Lesigne–Wierdl. `Steps.Skew.impossible` gives the next-step obstruction, using a polynomial jet with a rescaled first coordinate rather than the character at the origin in the text.
* For the displayed skew shift itself, `Steps.Skew.exact_class`, `every_orbit`, `binomial_torus`, `jump_formula` and `no_multiple` check the nilpotency class, minimality, binomial orbit, order-k finite difference with arbitrary stride, and nonreturn to a small box. `Steps.square_top` uses a two-coordinate orbit closure and the coloring criterion; `Steps.incomparable` gives both separations. The imported literature as a whole is not being certified.
* Section 3, TeX 784: `Paper.interpolation_example` is the interpolation argument credited to J. T. Griesmer (Proposition 2.3 in [Special cases and equivalent forms of Katznelson’s problem on recurrence](https://doi.org/10.1007/s00605-022-01770-6)). The hypothesis uses almost periodicity in the form of uniform approximation by trigonometric polynomials.
* Section 18 and Appendix C: `Paper.frontier_index`, `Paper.probe_number` and `Paper.symmetric_bound` check the index and parameter illustrations. The proof of Lemma C.1 itself uses another route.
* Sections 4 and 14: `Examples.single_distance`, `Examples.three_distances`, `Reading.odd_profile`, `Examples.printed_eight`, `Examples.seconds`, and `Examples.thirds`.
* Section 20: `Examples.finite_words`, `Examples.limit_words`, `Examples.all_words`, `Examples.table_counts`, `Examples.lexicographic`, `Examples.four_batch`, `Examples.fourth`, and `Examples.separating_sets`. The queue enumerates every admissible prefix once per stage, in lexicographic order, and extends by zeros. `Examples.actual_four` checks 0100 at the four active ranks. `Examples.proper_size` counts the retained roles and `Examples.exact_prescription` verifies prescription after the unused roles are removed.

## Statements for direct comparison

* **Theorem A.** In `Paper.nil_four_translates` the set is the actual one-cylinder, the four inverse iterates are indexed by `Fin 4`, and the witness has exactly one invariant probability. `Paper.nil_every_sequence` gives the common frequencies, uniformly in the point of the same subshift and the starting position.
* **Theorem B.** `Paper.prescription` uses a homeomorphism and the standard Mathlib `Ergodic` condition. The map in the universal part is an **injection of sets**, with no continuity requirement. It is the **constructed subshift** whose ergodic probabilities have the prescribed topology. The universal conclusion is not a topological embedding assertion.
* **Introduction and Sections 2–3.** `Paper.hierarchy` proves the chain of recurrence tests by numbers of measures as one statement. `Rotations.bohr_iff` and `Paper.equicontinuous_iff` identify the rotation and equicontinuous tests. The latter uses `Paper.second_difference` instead of classifying equicontinuous systems. `Paper.fixed_colors` distinguishes an open cover by different sets from translates of one set. `Paper.difference_question` and `Paper.coloring_question` give the two complement reformulations. `Paper.folner_density` uses the supremum over translates before the limsup in the length.
* **Appendix C.** `Paper.local_rank` gives the three numerical probability inequalities. For the same data see `Paper.local_data`, `Paper.horizontal_values`, `Paper.antipode`, `Paper.vertical_values`, `Paper.vertical_guard`, and `Paper.no_weight`. The last statement includes independence of the entire gate from an input of zero weight. `Paper.common_band` specializes the product result to the actual ranks: their channel sets may vary, the selected band count agrees and the samples are conditionally independent.

## Reading the formalization

Start with `Katznelson/Defs.lean`, `Dynamics.lean`, `Binary.lean`, and `Statements.lean` in the modular project. Distances are positive naturals by convention. An action is indexed by the integers. Minimality is stated on the underlying compact metrizable space, and probabilities are Borel probabilities in the topology of weak convergence. `System.ergodic_iff` identifies the predicate with Mathlib ergodicity. `Boundary` is the space of ergodic probabilities, not the set of all invariant measures. `Four` uses the actual consecutive translates 0 through 3 of the one-cylinder.

### Reading the nil-Bohr proof

1. **Which tests?** In `NilGeometry`, `NilReturns` quantifies over all systems conjugate to translations on compact quotients of finite-dimensional nilpotent real Lie groups by discrete subgroups. It tests every point, not just the identity coset or a transitive point. No connectedness or minimality assumption is imposed. The arithmetic predicate `NilBohr.NilBohrRecurrent` uses simultaneous tests by special generalized polynomials. The implication to point returns goes through `NilTest.mem`, `nil_infinite` and `nil_geometric`; `Steps.nil_iff_arithmetic` also proves the converse. `nil_finite_list` allows unrelated systems in one test, and `nil_progressions` treats all the first k powers at once.
2. **Two ways to organize the finite inputs.** The geometric statements in Sections 5–6 are proved separately. `Vertical` obtains the free directions in the joint orbit over the given base point; `Catalogue` codes countably many compact test families. `TorusRotation` produces the open set of shifts. `FamilyWord` combines these ingredients into the periodic word of Proposition 6.2. In the proof of Theorem A itself, it is more convenient to schedule **bounded arithmetic complexity** instead of the geometric catalogue. Thus a proof of a numbered lemma need not occur on the dependency path of the final theorem.
3. **The continuous rotation argument.** `CircleInterpolation` uses the stated circle and finite tape. `Displacement` proves Lemma 8.1 in the real covering space, where a correction supported on d coordinates gives at most d resets. In `HeightsNear`, real lifts representing one point give the same height. The W coordinates are not needed for the estimate; a move may even reset an entire row. The finite counting argument uses signs, product interpolation weights and small-ball bounds rather than a Gaussian draw. `TorusRotation` uses a continuous construction with overlapping weighted charts. It does not assume that a map on a finite cyclic grid already extends continuously.
4. **The one set of shifts.** `FreePhases` and `UniformHits` supply the simultaneous tests. `RealWord` and `NilWord` produce continuous and integer words. The proofs in `NilChain` and `NilFour` impose all the tests while preserving the estimates used by the strictly ergodic construction. `TheoremA` packages both conclusions about the same set. `bohr_corollary` forgets the extra nil-Bohr conclusion.
5. **The two corollaries.** `NilWordConclusion` treats arbitrary members of the arithmetic neighborhood filter, hence all geometric neighborhoods by `NilTest.mem`. For Corollary 13.2, `DoublePalette` separates the two parity classes and `DoubleLarge` proves 2-largeness using Theorem 1.7(ii) of the included nil-Bohr formalization. The witness is a two-level tower, not the square of the original shift. `EightTranslates` states minimality, unique ergodicity, the clopen cover and nonreturn together.

### Auxiliary finite arguments

For Appendix B, follow `Cochain` → `Prism` → `Contracts` → `Chart` → `Descent`, then the array argument in `Wall` through `Hamming`. Appendix B is a discrete replacement proof, not a formalization of the general Dold theorem.

For Appendix C, the witness in `Switches.simultaneous` is a single `Kit` (defined in `SwitchKit`), with one `Channel` per index. Read `Slide`, `Push` and `Lift` together with `Kit.high`, `Kit.high_rev` and `Kit.protected_step` for orientations and endpoint guards. Angles use `crest`, the maximum of earlier statuses or zero. We use a clipped cutoff peaking at the first status at least 3/2. Unit phases are stored in the circle and act by `Spin.rot`; `spin_dist` is the chord identity. Rarity uses finite-count inequalities over arbitrary subsets of an event. `Channels.product_result` takes any upper bound for the participating tolerances, including their maximum. The formal proof uses translated finite probes and counts compressed walks instead of invoking a local lemma.

### The hierarchy by number of measures

For Sections 15–17, start with `RouteBlock`, `RouteFleet` and `RouteDiagram`. The question at zero-based position i is v₂(i+1), with questions also numbered from zero. In the general construction batch n has n+1 slots, filled in reverse order. For the printed schedule the first two batches are unused and exactly the m roles of a length-m task are retained. `PrintedArchive` keeps their lower-bound diagrams, and `PrintedSets` passes nonreturn to the smaller set. The discrete realization is slightly different from the paper: the structural digit at rank l contributes the quotient by 128 times one generator for its high vertex and all earlier masks. The physical mask is the sum of these contributions from higher ranks and the projections of the randomizing digits. This permits a low increment of one, and avoids any assumption on the prime factors of the digit radices. `GrayDigit` constructs a uniform reflected enumeration for the carry tags. `RouteColor` uses `RouteCompare` and `RouteAddress` to obtain the two conclusions at every finite cutoff. The proofs do not assume the existence of a limiting law.

Section 18 uses an equivalent finite-block argument rather than taking limits of all hidden quaternion coordinates. The Match modules convert a coupling into a permutation with a controlled defect, by Hall’s theorem. They also prove that the signed-coordinate walls are Haar null. The List modules construct all randomizing digits, match their incoming rotations and control rounding. One permutation must work simultaneously for all low positions; the budget permits a different exceptional set at each position.

The implication in Section 14 uses a compact face of invariant probabilities in place of selecting a component of a decomposition. `Refresh.moments` discharges the finite averaging criterion, and `TheoremB.lean` combines the prescription with the deductions of `Thresholds.lean` to give all three results of Section 20. The notes and bibliography have not been formalized as mathematical statements. Kernel verification of formal statements is not a peer review of their correspondence with the manuscript.

## Dependencies and provenance

This project is self-contained apart from Lean and the pinned Mathlib packages. It includes **208 unchanged source files** from [the Alweiss–Farhangi v4 nil-Bohr certificate](https://github.com/Sohail-Farhangi/Lean-Certificates/tree/6f40ef0514a74dd320da9ba1a0d9baa77f3a9732/NilBohr) at commit `6f40ef0514a74dd320da9ba1a0d9baa77f3a9732`. They are checked as part of this project; there is no external nilsystem axiom. The directory `NilBohr/` contains those inputs, while the new arguments are in `Katznelson/`. Loading a second copy of `NilBohr` in the same Lean environment would define the same names twice.

The manuscript credits the earlier Alweiss four-color work. The proof of Proposition 1.1 is included here even though the manuscript cites that result. `Katznelson/Extreme.lean` adapts the compact maximizer argument from `Szemeredi/Maximize.lean` in Lean-Certificates. The included Lean sources are distributed under Apache 2.0; see LICENSE. The bibliography and historical assertions are not formal statements of this project.
