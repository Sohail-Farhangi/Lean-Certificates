# Review record: Katznelson’s question

This is a locally checked Lean formalization of the **15 December 2026, 44-page** manuscript. The table below points to the proofs themselves. See the [reading guide](README.md) for the differences in proof and notation. No independent mathematical review or registry approval is implied.

## What to compare first

For a first pass, read [Theorem A](LeanPool-Palomar/Katznelson/Literal.lean#L58) and [Theorem B](LeanPool-Palomar/Katznelson/Literal.lean#L72) in `Literal.lean`. These state the conclusions using powers of one homeomorphism, inverse images, and standard Mathlib measure predicates. Compare them with the input definitions in `Defs.lean`, `Binary.lean` and `Statements.lean`. The occurrence of `↪` rather than `≃ₜ` in the *universal* part of Theorem B is intentional. The topology is prescribed only for the supplied counterexample.

Then compare [the three constructions](LeanPool-Palomar/Katznelson/PrintedSteps.lean) with Corollary 14.1. The notation `P` there stands for a plan, not the set of profiles. `exactSet P` is obtained by retaining the active records and taking the authorized differences across **all** batches. [PrintedSets.lean](LeanPool-Palomar/Katznelson/PrintedSets.lean) re-establishes the lower bound for the smaller archive rather than inferring it from the larger one.

Proposition 8.2 explicitly assumes the finite diagrams. Lemma 13.1 assumes the stated almost-sure eventual profile. Those are hypotheses of the corresponding statements, not additional assumptions in either main theorem. In particular, `theoremB` constructs the finite inputs and applies `Refresh.moments`; it does not assume an averaging theorem as an axiom.

## Local verification

* Lean **4.36.0-rc1**, Mathlib commit `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`. The two projects include their own toolchain pin, manifest and build configuration. The nine dependency checkouts matched their pinned revisions and reported no tracked changes. Do not combine their search paths.
* Modular project: 459 modules. Rebuilt from source in dependency order using the pinned Mathlib packages, with warnings treated as errors. For the final additions, previously rebuilt modules were reused only when the source, recursive dependency key and compiled object hash matched. The modular audit found **5,994 declarations**, including 716 private names.
* Standalone: 27,655 lines in one proof file. The audit found **5,896 declarations**, including 698 private names. The files have different counts because Lean also generates declarations per file and for private auxiliaries. Both versions use the same mathematical source, with section boundaries replacing imports between local modules in the single file.
* Both audits import all proof declarations and check their transitive axiom dependencies. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. No project axioms, unfinished proofs or native decision shortcuts are used.
* 113 distinct entries in `Index.lean` were checked in the modular environment. The index includes some definitions needed to interpret multipart results; it is not a count of theorems.
* The standalone project was also checked in a separate Lake environment using local copies of the pinned packages. The direct compilation and audit commands in [the standalone instructions](Standalone/README.txt) were followed by `lake env leanchecker -v Katznelson`. This replays the declarations with Lean’s kernel relative to their imports. It is not an independent implementation of the kernel. No fresh public download or hosted CI run is claimed.
* The source-to-proof correspondence remains a human review step. This is a proof of each indexed formal result, not certification of every line of the informal proofs, every bibliographic attribution, or the histories of the cited questions.

### Identifying the files

| Artifact | SHA-256 |
|---|---|
| Manuscript PDF | `6eea0f1d39d42927b9df885e004c161e90c4bf78a9c90ad721ebbc018c9d0511` |
| Manuscript TeX | `5c779702b19c357414e226540b9ecce6e23ddd05a2ea6eaa28690b087fa0bcaa` |
| Standalone Lean | `432bad770c250c9cf75d6d8daedc90293c7695cf83efa97a70e236e0dea571ed` |

The source manuscript is identified above, not redistributed inside the certificate. [SHA256SUMS](SHA256SUMS) covers every other file in the review directory. The checksums refer to the exported bytes, before any Git line-ending conversions. Use the [modular instructions](LeanPool-Palomar/README.md#replay) or the [single-file instructions](Standalone/README.txt).

## The twenty results

The page and source line identify the start of the manuscript statement. Click either Lean link to read a declaration. The first entry for a result is its principal proof; the other entries expose consequences, components of a multipart result, or comparisons with the printed notation. Treat the lines as pointers into this edition.

| Paper | Entry point in namespace `Katznelson` | Modular source | Single file |
|---|---|---|---:|
| **Proposition 1.1** (p. 3, TeX 202) | `three_colors` | [Katznelson.Character.lean:56](LeanPool-Palomar/Katznelson/Character.lean#L56) | [L331](Standalone/Katznelson.lean#L331) |
| ↳ | `Bohr.no_three` | [Katznelson.Dynamics.lean:103](LeanPool-Palomar/Katznelson/Dynamics.lean#L103) | [L470](Standalone/Katznelson.lean#L470) |
| ↳ | `System.cover_return` | [Katznelson.Dynamics.lean:64](LeanPool-Palomar/Katznelson/Dynamics.lean#L64) | [L431](Standalone/Katznelson.lean#L431) |
| ↳ | `System.cover_translate_return` | [Katznelson.Dynamics.lean:75](LeanPool-Palomar/Katznelson/Dynamics.lean#L75) | [L442](Standalone/Katznelson.lean#L442) |
| ↳ | `Paper.three_cover` | [Katznelson.CoverTest.lean:33](LeanPool-Palomar/Katznelson/CoverTest.lean#L33) | [L27309](Standalone/Katznelson.lean#L27309) |
| **Theorem A** (p. 4, TeX 220) | `theoremA` | [Katznelson.TheoremA.lean:12](LeanPool-Palomar/Katznelson/TheoremA.lean#L12) | [L9924](Standalone/Katznelson.lean#L9924) |
| ↳ | `Submission.sharp` | [Palomar.Solution.lean:8](LeanPool-Palomar/Palomar/Solution.lean#L8) | [L27643](Standalone/Katznelson.lean#L27643) |
| ↳ | `Paper.four_translates` | [Katznelson.Literal.lean:58](LeanPool-Palomar/Katznelson/Literal.lean#L58) | [L26111](Standalone/Katznelson.lean#L26111) |
| ↳ | `Paper.every_sequence` | [Katznelson.SharedFrequencies.lean:29](LeanPool-Palomar/Katznelson/SharedFrequencies.lean#L29) | [L26174](Standalone/Katznelson.lean#L26174) |
| **Theorem B** (p. 4, TeX 252) | `theoremB` | [Katznelson.TheoremB.lean:12](LeanPool-Palomar/Katznelson/TheoremB.lean#L12) | [L25226](Standalone/Katznelson.lean#L25226) |
| ↳ | `Submission.boundaries` | [Palomar.Solution.lean:12](LeanPool-Palomar/Palomar/Solution.lean#L12) | [L27647](Standalone/Katznelson.lean#L27647) |
| ↳ | `Routing.Layout.necessary` | [Katznelson.RouteRead.lean:29](LeanPool-Palomar/Katznelson/RouteRead.lean#L29) | [L22301](Standalone/Katznelson.lean#L22301) |
| ↳ | `Refresh.moments` | [Katznelson.ListMoment.lean:31](LeanPool-Palomar/Katznelson/ListMoment.lean#L31) | [L25204](Standalone/Katznelson.lean#L25204) |
| ↳ | `Paper.prescription` | [Katznelson.Literal.lean:72](LeanPool-Palomar/Katznelson/Literal.lean#L72) | [L26125](Standalone/Katznelson.lean#L26125) |
| **Proposition 2.1** (p. 5, TeX 325) | `dictionary` | [Katznelson.Dictionary.lean:91](LeanPool-Palomar/Katznelson/Dictionary.lean#L91) | [L1381](Standalone/Katznelson.lean#L1381) |
| ↳ | `Paper.fixed_colors` | [Katznelson.CoverTest.lean:20](LeanPool-Palomar/Katznelson/CoverTest.lean#L20) | [L27296](Standalone/Katznelson.lean#L27296) |
| ↳ | `Paper.difference_question` | [Katznelson.Complements.lean:49](LeanPool-Palomar/Katznelson/Complements.lean#L49) | [L27369](Standalone/Katznelson.lean#L27369) |
| ↳ | `Paper.coloring_question` | [Katznelson.Complements.lean:72](LeanPool-Palomar/Katznelson/Complements.lean#L72) | [L27392](Standalone/Katznelson.lean#L27392) |
| **Lemma 2.2** (p. 6, TeX 389) | `coding` | [Katznelson.Coding.lean:92](LeanPool-Palomar/Katznelson/Coding.lean#L92) | [L1735](Standalone/Katznelson.lean#L1735) |
| ↳ | `coding_preserving` | [Katznelson.Coding.lean:102](LeanPool-Palomar/Katznelson/Coding.lean#L102) | [L1745](Standalone/Katznelson.lean#L1745) |
| **Proposition 3.1** (p. 8, TeX 489) | `folner` | [Katznelson.Folner.lean:13](LeanPool-Palomar/Katznelson/Folner.lean#L13) | [L3632](Standalone/Katznelson.lean#L3632) |
| ↳ | `Paper.folner_density` | [Katznelson.Banach.lean:76](LeanPool-Palomar/Katznelson/Banach.lean#L76) | [L25908](Standalone/Katznelson.lean#L25908) |
| ↳ | `Paper.positive_iff` | [Katznelson.Banach.lean:52](LeanPool-Palomar/Katznelson/Banach.lean#L52) | [L25884](Standalone/Katznelson.lean#L25884) |
| ↳ | `Paper.zero_iff` | [Katznelson.Banach.lean:71](LeanPool-Palomar/Katznelson/Banach.lean#L71) | [L25903](Standalone/Katznelson.lean#L25903) |
| **Corollary 4.1** (p. 11, TeX 771) | `exact_minima` | [Katznelson.TheoremA.lean:17](LeanPool-Palomar/Katznelson/TheoremA.lean#L17) | [L9929](Standalone/Katznelson.lean#L9929) |
| **Lemma 5.1** (p. 12, TeX 822) | `FiniteRotation.finite_rotations` | [Katznelson.FiniteInput.lean:29](LeanPool-Palomar/Katznelson/FiniteInput.lean#L29) | [L8031](Standalone/Katznelson.lean#L8031) |
| ↳ | `Paper.rotations_complex` | [Katznelson.SpherePair.lean:41](LeanPool-Palomar/Katznelson/SpherePair.lean#L41) | [L26503](Standalone/Katznelson.lean#L26503) |
| **Lemma 5.2** (p. 13, TeX 878) | `Spacer.spacer` | [Katznelson.Spacer.lean:11](LeanPool-Palomar/Katznelson/Spacer.lean#L11) | [L8515](Standalone/Katznelson.lean#L8515) |
| **Proposition 6.1** (p. 15, TeX 991) | `Tower.Chain.unique` | [Katznelson.UniqueTower.lean:51](LeanPool-Palomar/Katznelson/UniqueTower.lean#L51) | [L9905](Standalone/Katznelson.lean#L9905) |
| **Corollary 7.1** (p. 15, TeX 1056) | `exceptional` | [Katznelson.TheoremA.lean:22](LeanPool-Palomar/Katznelson/TheoremA.lean#L22) | [L9934](Standalone/Katznelson.lean#L9934) |
| ↳ | `Paper.every_pattern` | [Katznelson.WordConclusion.lean:15](LeanPool-Palomar/Katznelson/WordConclusion.lean#L15) | [L25928](Standalone/Katznelson.lean#L25928) |
| ↳ | `Paper.with_frequencies` | [Katznelson.WordConclusion.lean:26](LeanPool-Palomar/Katznelson/WordConclusion.lean#L26) | [L25939](Standalone/Katznelson.lean#L25939) |
| **Lemma 8.1** (p. 17, TeX 1154) | `Archive.cross` | [Katznelson.Cross.lean:73](LeanPool-Palomar/Katznelson/Cross.lean#L73) | [L2307](Standalone/Katznelson.lean#L2307) |
| **Proposition 8.2** (p. 18, TeX 1206) | `force` | [Katznelson.Rectangles.lean:116](LeanPool-Palomar/Katznelson/Rectangles.lean#L116) | [L2225](Standalone/Katznelson.lean#L2225) |
| ↳ | `force_cardinal` | [Katznelson.Force.lean:40](LeanPool-Palomar/Katznelson/Force.lean#L40) | [L2368](Standalone/Katznelson.lean#L2368) |
| ↳ | `Paper.forced_support` | [Katznelson.Support.lean:17](LeanPool-Palomar/Katznelson/Support.lean#L17) | [L26201](Standalone/Katznelson.lean#L26201) |
| **Lemma 10.1** (p. 22, TeX 1532) | `Carry.carry_test` | [Katznelson.CarryRoute.lean:106](LeanPool-Palomar/Katznelson/CarryRoute.lean#L106) | [L11708](Standalone/Katznelson.lean#L11708) |
| ↳ | `Carry.low` | [Katznelson.CarryPlaces.lean:39](LeanPool-Palomar/Katznelson/CarryPlaces.lean#L39) | [L11763](Standalone/Katznelson.lean#L11763) |
| ↳ | `Carry.high` | [Katznelson.CarryPlaces.lean:26](LeanPool-Palomar/Katznelson/CarryPlaces.lean#L26) | [L11750](Standalone/Katznelson.lean#L11750) |
| ↳ | `Carry.quiet_extra` | [Katznelson.CarryDials.lean:54](LeanPool-Palomar/Katznelson/CarryDials.lean#L54) | [L11366](Standalone/Katznelson.lean#L11366) |
| ↳ | `Routing.signed_record` | [Katznelson.SignedTags.lean:27](LeanPool-Palomar/Katznelson/SignedTags.lean#L27) | [L26812](Standalone/Katznelson.lean#L26812) |
| ↳ | `Routing.separated_records` | [Katznelson.SignedTags.lean:34](LeanPool-Palomar/Katznelson/SignedTags.lean#L34) | [L26819](Standalone/Katznelson.lean#L26819) |
| ↳ | `Routing.absolute_records` | [Katznelson.SignedTags.lean:46](LeanPool-Palomar/Katznelson/SignedTags.lean#L46) | [L26831](Standalone/Katznelson.lean#L26831) |
| **Lemma 11.1** (p. 25, TeX 1755) | `Routing.color_lemma` | [Katznelson.RouteColor.lean:19](LeanPool-Palomar/Katznelson/RouteColor.lean#L19) | [L21615](Standalone/Katznelson.lean#L21615) |
| ↳ | `Routing.encodes` | [Katznelson.RouteColor.lean:32](LeanPool-Palomar/Katznelson/RouteColor.lean#L32) | [L21628](Standalone/Katznelson.lean#L21628) |
| ↳ | `Palette.Canvas.single` | [Katznelson.GateRule.lean:15](LeanPool-Palomar/Katznelson/GateRule.lean#L15) | [L13514](Standalone/Katznelson.lean#L13514) |
| ↳ | `Palette.Canvas.proper` | [Katznelson.GateRule.lean:35](LeanPool-Palomar/Katznelson/GateRule.lean#L35) | [L13534](Standalone/Katznelson.lean#L13534) |
| **Lemma 13.1** (p. 30, TeX 2100) | `Routing.Layout.read_limit` | [Katznelson.RouteRead.lean:21](LeanPool-Palomar/Katznelson/RouteRead.lean#L21) | [L22293](Standalone/Katznelson.lean#L22293) |
| ↳ | `Reading.Reader.read_limit` | [Katznelson.ReadEstimate.lean:71](LeanPool-Palomar/Katznelson/ReadEstimate.lean#L71) | [L11968](Standalone/Katznelson.lean#L11968) |
| ↳ | `Routing.Layout.scan` | [Katznelson.RouteWash.lean:47](LeanPool-Palomar/Katznelson/RouteWash.lean#L47) | [L21915](Standalone/Katznelson.lean#L21915) |
| ↳ | `Routing.Layout.counts` | [Katznelson.RouteCounts.lean:19](LeanPool-Palomar/Katznelson/RouteCounts.lean#L19) | [L22191](Standalone/Katznelson.lean#L22191) |
| **Corollary 14.1** (p. 32, TeX 2211) | `finite_step` | [Katznelson.TheoremB.lean:21](LeanPool-Palomar/Katznelson/TheoremB.lean#L21) | [L25235](Standalone/Katznelson.lean#L25235) |
| ↳ | `countable_step` | [Katznelson.TheoremB.lean:27](LeanPool-Palomar/Katznelson/TheoremB.lean#L27) | [L25241](Standalone/Katznelson.lean#L25241) |
| ↳ | `cantor_step` | [Katznelson.TheoremB.lean:34](LeanPool-Palomar/Katznelson/TheoremB.lean#L34) | [L25248](Standalone/Katznelson.lean#L25248) |
| ↳ | `Examples.printed_finite` | [Katznelson.PrintedSteps.lean:10](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L10) | [L26371](Standalone/Katznelson.lean#L26371) |
| ↳ | `Examples.printed_limit` | [Katznelson.PrintedSteps.lean:24](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L24) | [L26385](Standalone/Katznelson.lean#L26385) |
| ↳ | `Examples.printed_all` | [Katznelson.PrintedSteps.lean:40](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L40) | [L26401](Standalone/Katznelson.lean#L26401) |
| **Lemma A.1** (p. 32, TeX 2252) | `Sphere.cyclic_sphere` | [Katznelson.Sphere.lean:38](LeanPool-Palomar/Katznelson/Sphere.lean#L38) | [L5317](Standalone/Katznelson.lean#L5317) |
| ↳ | `Paper.cyclic_complex` | [Katznelson.SpherePair.lean:23](LeanPool-Palomar/Katznelson/SpherePair.lean#L23) | [L26485](Standalone/Katznelson.lean#L26485) |
| **Lemma B.1** (p. 33, TeX 2320) | `Hamming.uniform_exception` | [Katznelson.Hamming.lean:43](LeanPool-Palomar/Katznelson/Hamming.lean#L43) | [L10971](Standalone/Katznelson.lean#L10971) |
| **Lemma C.1** (p. 36, TeX 2476) | `Switches.simultaneous` | [Katznelson.LocalLemma.lean:17](LeanPool-Palomar/Katznelson/LocalLemma.lean#L17) | [L19200](Standalone/Katznelson.lean#L19200) |
| ↳ | `Switches.Kit.horizontal` | [Katznelson.SwitchMotion.lean:21](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L21) | [L19114](Standalone/Katznelson.lean#L19114) |
| ↳ | `Switches.Kit.high` | [Katznelson.SwitchMotion.lean:27](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L27) | [L19120](Standalone/Katznelson.lean#L19120) |
| ↳ | `Switches.Kit.high_rev` | [Katznelson.SwitchMotion.lean:34](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L34) | [L19127](Standalone/Katznelson.lean#L19127) |
| ↳ | `Switches.Kit.vertical` | [Katznelson.SwitchMotion.lean:43](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L43) | [L19136](Standalone/Katznelson.lean#L19136) |
| ↳ | `Switches.Kit.protected_step` | [Katznelson.SwitchMotion.lean:53](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L53) | [L19146](Standalone/Katznelson.lean#L19146) |
| ↳ | `Switches.Push.lateral` | [Katznelson.SwitchTurn.lean:16](LeanPool-Palomar/Katznelson/SwitchTurn.lean#L16) | [L17608](Standalone/Katznelson.lean#L17608) |
| ↳ | `Switches.return_turn` | [Katznelson.SwitchTurn.lean:38](LeanPool-Palomar/Katznelson/SwitchTurn.lean#L38) | [L17630](Standalone/Katznelson.lean#L17630) |
| ↳ | `Channels.product_result` | [Katznelson.LocalSpectrum.lean:14](LeanPool-Palomar/Katznelson/LocalSpectrum.lean#L14) | [L19240](Standalone/Katznelson.lean#L19240) |
| ↳ | `Paper.local_rank` | [Katznelson.RankResult.lean:43](LeanPool-Palomar/Katznelson/RankResult.lean#L43) | [L26741](Standalone/Katznelson.lean#L26741) |
| ↳ | `Paper.phase_step` | [Katznelson.ComplexPhase.lean:19](LeanPool-Palomar/Katznelson/ComplexPhase.lean#L19) | [L26538](Standalone/Katznelson.lean#L26538) |
| ↳ | `Paper.inverse_step` | [Katznelson.ComplexPhase.lean:25](LeanPool-Palomar/Katznelson/ComplexPhase.lean#L25) | [L26544](Standalone/Katznelson.lean#L26544) |
| ↳ | `Paper.later` | [Katznelson.ComplexPhase.lean:37](LeanPool-Palomar/Katznelson/ComplexPhase.lean#L37) | [L26556](Standalone/Katznelson.lean#L26556) |
| ↳ | `Paper.vertical_guard` | [Katznelson.StatusChecks.lean:14](LeanPool-Palomar/Katznelson/StatusChecks.lean#L14) | [L26609](Standalone/Katznelson.lean#L26609) |
| ↳ | `Paper.vertical_values` | [Katznelson.StatusChecks.lean:30](LeanPool-Palomar/Katznelson/StatusChecks.lean#L30) | [L26625](Standalone/Katznelson.lean#L26625) |
| ↳ | `Paper.horizontal_values` | [Katznelson.HorizontalValues.lean:16](LeanPool-Palomar/Katznelson/HorizontalValues.lean#L16) | [L26665](Standalone/Katznelson.lean#L26665) |
| ↳ | `Paper.antipode` | [Katznelson.HorizontalValues.lean:40](LeanPool-Palomar/Katznelson/HorizontalValues.lean#L40) | [L26689](Standalone/Katznelson.lean#L26689) |
| ↳ | `Channels.common_max` | [Katznelson.CommonMaximum.lean:13](LeanPool-Palomar/Katznelson/CommonMaximum.lean#L13) | [L26769](Standalone/Katznelson.lean#L26769) |
| ↳ | `Paper.local_data` | [Katznelson.ActualBand.lean:49](LeanPool-Palomar/Katznelson/ActualBand.lean#L49) | [L27460](Standalone/Katznelson.lean#L27460) |
| ↳ | `Paper.no_weight` | [Katznelson.ActualBand.lean:63](LeanPool-Palomar/Katznelson/ActualBand.lean#L63) | [L27474](Standalone/Katznelson.lean#L27474) |
| ↳ | `Paper.common_band` | [Katznelson.ActualBand.lean:32](LeanPool-Palomar/Katznelson/ActualBand.lean#L32) | [L27443](Standalone/Katznelson.lean#L27443) |

## Examples and further checks

| Paper | Entry point in namespace `Katznelson` | Modular source | Single file |
|---|---|---|---:|
| Introduction, (1.1) | `Paper.hierarchy` | [Katznelson.Hierarchy.lean:14](LeanPool-Palomar/Katznelson/Hierarchy.lean#L14) | [L27071](Standalone/Katznelson.lean#L27071) |
| Sections 1–2, dictionary of conventions | `Paper.minimal_iff` | [Katznelson.Generator.lean:43](LeanPool-Palomar/Katznelson/Generator.lean#L43) | [L26002](Standalone/Katznelson.lean#L26002) |
| ↳ | `Paper.returns_iff` | [Katznelson.Generator.lean:54](LeanPool-Palomar/Katznelson/Generator.lean#L54) | [L26013](Standalone/Katznelson.lean#L26013) |
| ↳ | `Paper.invariant_iff` | [Katznelson.Generator.lean:66](LeanPool-Palomar/Katznelson/Generator.lean#L66) | [L26025](Standalone/Katznelson.lean#L26025) |
| ↳ | `Paper.ergodic_iff` | [Katznelson.Generator.lean:72](LeanPool-Palomar/Katznelson/Generator.lean#L72) | [L26031](Standalone/Katznelson.lean#L26031) |
| ↳ | `Paper.identifies` | [Katznelson.Generator.lean:91](LeanPool-Palomar/Katznelson/Generator.lean#L91) | [L26050](Standalone/Katznelson.lean#L26050) |
| Sections 2–3 | `Rotations.bohr_iff` | [Katznelson.RotationTest.lean:51](LeanPool-Palomar/Katznelson/RotationTest.lean#L51) | [L27054](Standalone/Katznelson.lean#L27054) |
| ↳ | `Paper.equicontinuous_iff` | [Katznelson.Equicontinuity.lean:45](LeanPool-Palomar/Katznelson/Equicontinuity.lean#L45) | [L27255](Standalone/Katznelson.lean#L27255) |
| ↳ | `Paper.top_bohr` | [Katznelson.CoverTest.lean:40](LeanPool-Palomar/Katznelson/CoverTest.lean#L40) | [L27316](Standalone/Katznelson.lean#L27316) |
| ↳ | `Paper.complement_test` | [Katznelson.Complements.lean:15](LeanPool-Palomar/Katznelson/Complements.lean#L15) | [L27335](Standalone/Katznelson.lean#L27335) |
| ↳ | `Paper.second_difference` | [Katznelson.SecondDifference.lean:36](LeanPool-Palomar/Katznelson/SecondDifference.lean#L36) | [L27193](Standalone/Katznelson.lean#L27193) |
| Section 3, interpolation | `Paper.interpolation_example` | [Katznelson.Interpolate.lean:52](LeanPool-Palomar/Katznelson/Interpolate.lean#L52) | [L27536](Standalone/Katznelson.lean#L27536) |
| Section 4, finite examples | `Examples.single_distance` | [Katznelson.ExampleFinite.lean:10](LeanPool-Palomar/Katznelson/ExampleFinite.lean#L10) | [L25633](Standalone/Katznelson.lean#L25633) |
| ↳ | `Examples.three_distances` | [Katznelson.ExampleFinite.lean:23](LeanPool-Palomar/Katznelson/ExampleFinite.lean#L23) | [L25646](Standalone/Katznelson.lean#L25646) |
| Section 8, indices and profiles | `Examples.printed_eight` | [Katznelson.ExampleIndices.lean:21](LeanPool-Palomar/Katznelson/ExampleIndices.lean#L21) | [L25534](Standalone/Katznelson.lean#L25534) |
| ↳ | `Examples.seconds` | [Katznelson.ExamplePairs.lean:12](LeanPool-Palomar/Katznelson/ExamplePairs.lean#L12) | [L25564](Standalone/Katznelson.lean#L25564) |
| ↳ | `Examples.thirds` | [Katznelson.ExamplePairs.lean:22](LeanPool-Palomar/Katznelson/ExamplePairs.lean#L22) | [L25574](Standalone/Katznelson.lean#L25574) |
| ↳ | `Reading.odd_profile` | [Katznelson.ReadOdd.lean:53](LeanPool-Palomar/Katznelson/ReadOdd.lean#L53) | [L12611](Standalone/Katznelson.lean#L12611) |
| Section 12, frontier index | `Paper.frontier_index` | [Katznelson.Illustrations.lean:13](LeanPool-Palomar/Katznelson/Illustrations.lean#L13) | [L27578](Standalone/Katznelson.lean#L27578) |
| Section 14, prefixes and queue | `Examples.finite_words` | [Katznelson.ExampleTable.lean:12](LeanPool-Palomar/Katznelson/ExampleTable.lean#L12) | [L25310](Standalone/Katznelson.lean#L25310) |
| ↳ | `Examples.limit_words` | [Katznelson.ExampleTable.lean:26](LeanPool-Palomar/Katznelson/ExampleTable.lean#L26) | [L25324](Standalone/Katznelson.lean#L25324) |
| ↳ | `Examples.all_words` | [Katznelson.ExampleTable.lean:38](LeanPool-Palomar/Katznelson/ExampleTable.lean#L38) | [L25336](Standalone/Katznelson.lean#L25336) |
| ↳ | `Examples.table_counts` | [Katznelson.ExampleTable.lean:45](LeanPool-Palomar/Katznelson/ExampleTable.lean#L45) | [L25343](Standalone/Katznelson.lean#L25343) |
| ↳ | `Examples.lexicographic` | [Katznelson.ExampleLex.lean:37](LeanPool-Palomar/Katznelson/ExampleLex.lean#L37) | [L25405](Standalone/Katznelson.lean#L25405) |
| Section 14, the 0100 task | `Examples.four_batch` | [Katznelson.ExampleFour.lean:22](LeanPool-Palomar/Katznelson/ExampleFour.lean#L22) | [L25605](Standalone/Katznelson.lean#L25605) |
| ↳ | `Examples.fourth` | [Katznelson.ExampleIndices.lean:26](LeanPool-Palomar/Katznelson/ExampleIndices.lean#L26) | [L25539](Standalone/Katznelson.lean#L25539) |
| ↳ | `Examples.actual_four` | [Katznelson.PrintedFour.lean:15](LeanPool-Palomar/Katznelson/PrintedFour.lean#L15) | [L26434](Standalone/Katznelson.lean#L26434) |
| Section 14, active roles | `Examples.proper_size` | [Katznelson.PrintedSets.lean:34](LeanPool-Palomar/Katznelson/PrintedSets.lean#L34) | [L26351](Standalone/Katznelson.lean#L26351) |
| ↳ | `Examples.exact_prescription` | [Katznelson.PrintedSets.lean:22](LeanPool-Palomar/Katznelson/PrintedSets.lean#L22) | [L26339](Standalone/Katznelson.lean#L26339) |
| ↳ | `Examples.separating_sets` | [Katznelson.ExampleSets.lean:25](LeanPool-Palomar/Katznelson/ExampleSets.lean#L25) | [L25676](Standalone/Katznelson.lean#L25676) |
| Appendix C, choice of parameters | `Paper.probe_number` | [Katznelson.Illustrations.lean:22](LeanPool-Palomar/Katznelson/Illustrations.lean#L22) | [L27587](Standalone/Katznelson.lean#L27587) |
| ↳ | `Paper.symmetric_bound` | [Katznelson.Illustrations.lean:34](LeanPool-Palomar/Katznelson/Illustrations.lean#L34) | [L27599](Standalone/Katznelson.lean#L27599) |
