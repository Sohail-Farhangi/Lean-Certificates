# Proof index and verification record

**Extensions of Katznelson's Question and a hierarchy of recurrence properties** — 16 December 2026. See the [reading guide](README.md) for the hypotheses and changes in proof. All 27 numbered results appear below, followed by the additional tests and examples. Names are relative to `Katznelson`.

## Where to start

* **Theorem A.** [NilLiteral](LeanPool-Palomar/Katznelson/NilLiteral.lean#L13) gives the statement with inverse images of a cylinder, the powers of a homeomorphism and a unique invariant probability. [NilGeometry](LeanPool-Palomar/Katznelson/NilGeometry.lean) spells out the quantifiers over actual nilsystems. [NilFrequencies](LeanPool-Palomar/Katznelson/NilFrequencies.lean) keeps the set and the subshift together when adding common frequencies. [TheoremA](LeanPool-Palomar/Katznelson/TheoremA.lean#L12) includes the exact chromatic number.
* **Theorem B.** [Literal](LeanPool-Palomar/Katznelson/Literal.lean#L72) uses the ordinary Mathlib ergodicity predicate. The cardinal obstruction for all minimal witnesses uses an injection, not a topological embedding. Only the witness produced in the second part has its boundary prescribed up to homeomorphism.
* **Corollary 20.1.** [PrintedSteps](LeanPool-Palomar/Katznelson/PrintedSteps.lean) and [PrintedSets](LeanPool-Palomar/Katznelson/PrintedSets.lean) account for the printed schedules, including the retained roles. The lower bound is proved again for the reduced archive. Proposition 14.2 assumes finite diagrams and Lemma 19.1 assumes the appropriate almost-sure eventual profile. The main theorem constructs its inputs; those intermediate hypotheses are not unproved assumptions of Theorem B.

## Verification

Local checks used **Lean 4.36.0-rc1** with Mathlib at `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`. The nine dependency checkouts matched their pinned commits with no tracked changes. Lake resolved the packages using local copies of those checkouts. The two editions used separate search paths. This was not a test of a fresh public download.

| Edition | Project declarations audited | Private names included | Replay |
|---|---:|---:|---|
| [Modular](LeanPool-Palomar/README.md) | 10,905 | 1,637 | 10,893 kernel declarations across 826 modules |
| [Standalone](Standalone/README.txt) | 10,687 | 1,554 | `leanchecker -v Katznelson` on one 65,117-line file |

* **Compilation.** Project modules were built from source with warnings treated as errors. Previously checked project modules were reused only on matching source hashes, recursive dependency keys and object hashes. All source and object hashes were verified again when staging the modular Lake check. The standalone file was compiled separately. Its local imports have been consolidated and replaced by scoped sections; no project object files are needed to compile it.
* **Axioms.** Both editions use `import all` in their [audits](LeanPool-Palomar/Audit.lean), including private auxiliaries. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. No local axioms, unfinished proofs, native decision shortcuts or external theorem postulates were used.
* **Public interface.** The ordinary imports of the [modular index](LeanPool-Palomar/Index.lean) and [standalone index](Standalone/Index.lean) resolve all 145 names. Lean printed identical types and 35 matching axiom reports in the two editions.
* **Kernel replay.** [Replay.lean](LeanPool-Palomar/Replay.lean) loads the external libraries, checks that this environment contains no project modules, and replays the project declarations in dependency order. It rejects project axioms, omits 42 compiler-only implementation entries as described in the script, and requires all indexed targets in the resulting environment. The audit counts names in the imported environment; replay processes records from the individual modules. The two counts need not agree. The standalone replay uses Lean's own `leanchecker` against its imports. These tests are not an independent kernel implementation or an external mathematical review.
* **Fresh replay.** After compiling the standalone version, we also ran `lake env leanchecker --fresh -v Katznelson` in the standalone project. This replays the proof **and its imports** into an empty kernel environment. It passed. The command can be much slower than the ordinary replay. It is a kernel check, not a reinstall of the toolchain or a new download of Mathlib.
* **Lake build.** In a separate test directory with isolated local copies of the pinned dependencies, `lake build Katznelson` from the standalone project also passed, as did its audit and public index.

## Identifying the files

| Artifact | SHA-256 |
|---|---|
| Manuscript PDF | `24bef2426a97f0d3afc51d58cbfddb82cffd9fcea8ee912c3980629234473ea8` |
| Manuscript TeX | `93da1de38aadb03462308331ea55d3c85441037f5382e4dc9c141c5b1309ca17` |
| Standalone Lean | `76509c559dfb7720069a284d302fc10519241d84ccfd1ff6bdf400e36c2954cf` |

The manuscripts are identified for comparison but are not included. The [file manifest](SHA256SUMS) covers all other files under this directory. To verify it with GNU coreutils run `sha256sum -c SHA256SUMS` here. Checksums identify files, not the correctness of mathematical translations.

## Declarations in both editions

Names below are relative to `Katznelson`. Each link points to a declaration, not merely to its import.

### Proposition 1.1 (TeX 243)

| Declaration | Module | Standalone |
|---|---|---|
| `three_colors` | [Katznelson.Character.lean:56](LeanPool-Palomar/Katznelson/Character.lean#L56) | [L435](Standalone/Katznelson.lean#L435) |
| `Bohr.no_three` | [Katznelson.Dynamics.lean:103](LeanPool-Palomar/Katznelson/Dynamics.lean#L103) | [L574](Standalone/Katznelson.lean#L574) |
| `System.cover_return` | [Katznelson.Dynamics.lean:64](LeanPool-Palomar/Katznelson/Dynamics.lean#L64) | [L535](Standalone/Katznelson.lean#L535) |
| `System.cover_translate_return` | [Katznelson.Dynamics.lean:75](LeanPool-Palomar/Katznelson/Dynamics.lean#L75) | [L546](Standalone/Katznelson.lean#L546) |
| `Paper.three_cover` | [Katznelson.CoverTest.lean:33](LeanPool-Palomar/Katznelson/CoverTest.lean#L33) | [L44796](Standalone/Katznelson.lean#L44796) |

### Theorem A (TeX 261)

| Declaration | Module | Standalone |
|---|---|---|
| `theoremA` | [Katznelson.TheoremA.lean:12](LeanPool-Palomar/Katznelson/TheoremA.lean#L12) | [L27406](Standalone/Katznelson.lean#L27406) |
| `Submission.sharp` | [Palomar.Solution.lean:8](LeanPool-Palomar/Palomar/Solution.lean#L8) | [L65105](Standalone/Katznelson.lean#L65105) |
| `Paper.nil_four_translates` | [Katznelson.NilLiteral.lean:13](LeanPool-Palomar/Katznelson/NilLiteral.lean#L13) | [L49642](Standalone/Katznelson.lean#L49642) |
| `Paper.nil_every_sequence` | [Katznelson.NilFrequencies.lean:12](LeanPool-Palomar/Katznelson/NilFrequencies.lean#L12) | [L49668](Standalone/Katznelson.lean#L49668) |
| `nil_finite_list` | [Katznelson.NilGeometry.lean:50](LeanPool-Palomar/Katznelson/NilGeometry.lean#L50) | [L27389](Standalone/Katznelson.lean#L27389) |
| `nil_infinite` | [Katznelson.NilGeometry.lean:38](LeanPool-Palomar/Katznelson/NilGeometry.lean#L38) | [L27377](Standalone/Katznelson.lean#L27377) |
| `nil_progressions` | [Katznelson.NilProgressions.lean:19](LeanPool-Palomar/Katznelson/NilProgressions.lean#L19) | [L65023](Standalone/Katznelson.lean#L65023) |
| `bohr_corollary` | [Katznelson.TheoremA.lean:17](LeanPool-Palomar/Katznelson/TheoremA.lean#L17) | [L27411](Standalone/Katznelson.lean#L27411) |
| `Paper.four_translates` | [Katznelson.Literal.lean:58](LeanPool-Palomar/Katznelson/Literal.lean#L58) | [L43598](Standalone/Katznelson.lean#L43598) |
| `Paper.every_sequence` | [Katznelson.SharedFrequencies.lean:29](LeanPool-Palomar/Katznelson/SharedFrequencies.lean#L29) | [L43661](Standalone/Katznelson.lean#L43661) |

### Theorem B (TeX 378)

| Declaration | Module | Standalone |
|---|---|---|
| `theoremB` | [Katznelson.TheoremB.lean:12](LeanPool-Palomar/Katznelson/TheoremB.lean#L12) | [L42713](Standalone/Katznelson.lean#L42713) |
| `Submission.boundaries` | [Palomar.Solution.lean:12](LeanPool-Palomar/Palomar/Solution.lean#L12) | [L65109](Standalone/Katznelson.lean#L65109) |
| `Routing.Layout.necessary` | [Katznelson.RouteRead.lean:29](LeanPool-Palomar/Katznelson/RouteRead.lean#L29) | [L39788](Standalone/Katznelson.lean#L39788) |
| `Refresh.moments` | [Katznelson.ListMoment.lean:31](LeanPool-Palomar/Katznelson/ListMoment.lean#L31) | [L42691](Standalone/Katznelson.lean#L42691) |
| `Paper.prescription` | [Katznelson.Literal.lean:72](LeanPool-Palomar/Katznelson/Literal.lean#L72) | [L43612](Standalone/Katznelson.lean#L43612) |

### Proposition 2.1 (TeX 451)

| Declaration | Module | Standalone |
|---|---|---|
| `dictionary` | [Katznelson.Dictionary.lean:91](LeanPool-Palomar/Katznelson/Dictionary.lean#L91) | [L1485](Standalone/Katznelson.lean#L1485) |
| `Paper.fixed_colors` | [Katznelson.CoverTest.lean:20](LeanPool-Palomar/Katznelson/CoverTest.lean#L20) | [L44783](Standalone/Katznelson.lean#L44783) |
| `Paper.difference_question` | [Katznelson.Complements.lean:49](LeanPool-Palomar/Katznelson/Complements.lean#L49) | [L44856](Standalone/Katznelson.lean#L44856) |
| `Paper.coloring_question` | [Katznelson.Complements.lean:72](LeanPool-Palomar/Katznelson/Complements.lean#L72) | [L44879](Standalone/Katznelson.lean#L44879) |

### Lemma 2.2 (TeX 515)

| Declaration | Module | Standalone |
|---|---|---|
| `coding` | [Katznelson.Coding.lean:92](LeanPool-Palomar/Katznelson/Coding.lean#L92) | [L1839](Standalone/Katznelson.lean#L1839) |
| `coding_preserving` | [Katznelson.Coding.lean:102](LeanPool-Palomar/Katznelson/Coding.lean#L102) | [L1849](Standalone/Katznelson.lean#L1849) |

### Proposition 3.1 (TeX 615)

| Declaration | Module | Standalone |
|---|---|---|
| `folner` | [Katznelson.Folner.lean:13](LeanPool-Palomar/Katznelson/Folner.lean#L13) | [L3736](Standalone/Katznelson.lean#L3736) |
| `Paper.folner_density` | [Katznelson.Banach.lean:76](LeanPool-Palomar/Katznelson/Banach.lean#L76) | [L43395](Standalone/Katznelson.lean#L43395) |
| `Paper.positive_iff` | [Katznelson.Banach.lean:52](LeanPool-Palomar/Katznelson/Banach.lean#L52) | [L43371](Standalone/Katznelson.lean#L43371) |
| `Paper.zero_iff` | [Katznelson.Banach.lean:71](LeanPool-Palomar/Katznelson/Banach.lean#L71) | [L43390](Standalone/Katznelson.lean#L43390) |

### Corollary 4.1 (TeX 907)

| Declaration | Module | Standalone |
|---|---|---|
| `exact_minima` | [Katznelson.TheoremA.lean:22](LeanPool-Palomar/Katznelson/TheoremA.lean#L22) | [L27416](Standalone/Katznelson.lean#L27416) |

### Lemma 5.1 (TeX 947)

| Declaration | Module | Standalone |
|---|---|---|
| `Flag.free_directions` | [Katznelson.Vertical.lean:44](LeanPool-Palomar/Katznelson/Vertical.lean#L44) | [L47443](Standalone/Katznelson.lean#L47443) |

### Lemma 5.2 (TeX 1003)

| Declaration | Module | Standalone |
|---|---|---|
| `Flag.catalogue` | [Katznelson.Catalogue.lean:41](LeanPool-Palomar/Katznelson/Catalogue.lean#L41) | [L47915](Standalone/Katznelson.lean#L47915) |

### Lemma 6.1 (TeX 1115)

| Declaration | Module | Standalone |
|---|---|---|
| `FiniteRotation.torus_rotations` | [Katznelson.TorusRotation.lean:24](LeanPool-Palomar/Katznelson/TorusRotation.lean#L24) | [L9561](Standalone/Katznelson.lean#L9561) |

### Proposition 6.2 (TeX 1133)

| Declaration | Module | Standalone |
|---|---|---|
| `Flag.periodic_word` | [Katznelson.FamilyWord.lean:28](LeanPool-Palomar/Katznelson/FamilyWord.lean#L28) | [L48062](Standalone/Katznelson.lean#L48062) |
| `Tower.real_word` | [Katznelson.RealWord.lean:26](LeanPool-Palomar/Katznelson/RealWord.lean#L26) | [L20846](Standalone/Katznelson.lean#L20846) |
| `Tower.hit_simple` | [Katznelson.SimpleTests.lean:11](LeanPool-Palomar/Katznelson/SimpleTests.lean#L11) | [L21678](Standalone/Katznelson.lean#L21678) |

### Lemma 7.1 (TeX 1208)

| Declaration | Module | Standalone |
|---|---|---|
| `FiniteRotation.interpolation_circle` | [Katznelson.CircleInterpolation.lean:11](LeanPool-Palomar/Katznelson/CircleInterpolation.lean#L11) | [L48186](Standalone/Katznelson.lean#L48186) |

### Lemma 8.1 (TeX 1349)

| Declaration | Module | Standalone |
|---|---|---|
| `FiniteRotation.prescribed_repair` | [Katznelson.Displacement.lean:11](LeanPool-Palomar/Katznelson/Displacement.lean#L11) | [L48227](Standalone/Katznelson.lean#L48227) |

### Lemma 9.1 (TeX 1417)

| Declaration | Module | Standalone |
|---|---|---|
| `FiniteRotation.Table.heights_near` | [Katznelson.HeightsNear.lean:14](LeanPool-Palomar/Katznelson/HeightsNear.lean#L14) | [L49599](Standalone/Katznelson.lean#L49599) |

### Lemma 11.1 (TeX 1718)

| Declaration | Module | Standalone |
|---|---|---|
| `Spacer.spacer` | [Katznelson.Spacer.lean:11](LeanPool-Palomar/Katznelson/Spacer.lean#L11) | [L21411](Standalone/Katznelson.lean#L21411) |

### Proposition 12.1 (TeX 1819)

| Declaration | Module | Standalone |
|---|---|---|
| `Tower.Chain.unique` | [Katznelson.UniqueTower.lean:51](LeanPool-Palomar/Katznelson/UniqueTower.lean#L51) | [L22906](Standalone/Katznelson.lean#L22906) |

### Corollary 13.1 (TeX 1884)

| Declaration | Module | Standalone |
|---|---|---|
| `Paper.nil_with_frequencies` | [Katznelson.NilWordConclusion.lean:14](LeanPool-Palomar/Katznelson/NilWordConclusion.lean#L14) | [L49693](Standalone/Katznelson.lean#L49693) |
| `exceptional` | [Katznelson.TheoremA.lean:27](LeanPool-Palomar/Katznelson/TheoremA.lean#L27) | [L27421](Standalone/Katznelson.lean#L27421) |
| `Paper.every_pattern` | [Katznelson.WordConclusion.lean:15](LeanPool-Palomar/Katznelson/WordConclusion.lean#L15) | [L43415](Standalone/Katznelson.lean#L43415) |
| `Paper.with_frequencies` | [Katznelson.WordConclusion.lean:26](LeanPool-Palomar/Katznelson/WordConclusion.lean#L26) | [L43426](Standalone/Katznelson.lean#L43426) |

### Corollary 13.2 (TeX 1913)

| Declaration | Module | Standalone |
|---|---|---|
| `Paper.eight_translates` | [Katznelson.EightTranslates.lean:14](LeanPool-Palomar/Katznelson/EightTranslates.lean#L14) | [L62946](Standalone/Katznelson.lean#L62946) |
| `Double.large` | [Katznelson.DoubleLarge.lean:18](LeanPool-Palomar/Katznelson/DoubleLarge.lean#L18) | [L62719](Standalone/Katznelson.lean#L62719) |

### Lemma 14.1 (TeX 2026)

| Declaration | Module | Standalone |
|---|---|---|
| `Archive.cross` | [Katznelson.Cross.lean:73](LeanPool-Palomar/Katznelson/Cross.lean#L73) | [L2411](Standalone/Katznelson.lean#L2411) |

### Proposition 14.2 (TeX 2078)

| Declaration | Module | Standalone |
|---|---|---|
| `force` | [Katznelson.Rectangles.lean:116](LeanPool-Palomar/Katznelson/Rectangles.lean#L116) | [L2329](Standalone/Katznelson.lean#L2329) |
| `force_cardinal` | [Katznelson.Force.lean:40](LeanPool-Palomar/Katznelson/Force.lean#L40) | [L2472](Standalone/Katznelson.lean#L2472) |
| `Paper.forced_support` | [Katznelson.Support.lean:17](LeanPool-Palomar/Katznelson/Support.lean#L17) | [L43688](Standalone/Katznelson.lean#L43688) |

### Lemma 16.1 (TeX 2404)

| Declaration | Module | Standalone |
|---|---|---|
| `Carry.carry_test` | [Katznelson.CarryRoute.lean:106](LeanPool-Palomar/Katznelson/CarryRoute.lean#L106) | [L29195](Standalone/Katznelson.lean#L29195) |
| `Carry.low` | [Katznelson.CarryPlaces.lean:39](LeanPool-Palomar/Katznelson/CarryPlaces.lean#L39) | [L29250](Standalone/Katznelson.lean#L29250) |
| `Carry.high` | [Katznelson.CarryPlaces.lean:26](LeanPool-Palomar/Katznelson/CarryPlaces.lean#L26) | [L29237](Standalone/Katznelson.lean#L29237) |
| `Carry.quiet_extra` | [Katznelson.CarryDials.lean:54](LeanPool-Palomar/Katznelson/CarryDials.lean#L54) | [L28853](Standalone/Katznelson.lean#L28853) |
| `Routing.signed_record` | [Katznelson.SignedTags.lean:27](LeanPool-Palomar/Katznelson/SignedTags.lean#L27) | [L44299](Standalone/Katznelson.lean#L44299) |
| `Routing.separated_records` | [Katznelson.SignedTags.lean:34](LeanPool-Palomar/Katznelson/SignedTags.lean#L34) | [L44306](Standalone/Katznelson.lean#L44306) |
| `Routing.absolute_records` | [Katznelson.SignedTags.lean:46](LeanPool-Palomar/Katznelson/SignedTags.lean#L46) | [L44318](Standalone/Katznelson.lean#L44318) |

### Lemma 17.1 (TeX 2627)

| Declaration | Module | Standalone |
|---|---|---|
| `Routing.color_lemma` | [Katznelson.RouteColor.lean:19](LeanPool-Palomar/Katznelson/RouteColor.lean#L19) | [L39102](Standalone/Katznelson.lean#L39102) |
| `Routing.encodes` | [Katznelson.RouteColor.lean:32](LeanPool-Palomar/Katznelson/RouteColor.lean#L32) | [L39115](Standalone/Katznelson.lean#L39115) |
| `Palette.Canvas.single` | [Katznelson.GateRule.lean:15](LeanPool-Palomar/Katznelson/GateRule.lean#L15) | [L31001](Standalone/Katznelson.lean#L31001) |
| `Palette.Canvas.proper` | [Katznelson.GateRule.lean:35](LeanPool-Palomar/Katznelson/GateRule.lean#L35) | [L31021](Standalone/Katznelson.lean#L31021) |

### Lemma 19.1 (TeX 2972)

| Declaration | Module | Standalone |
|---|---|---|
| `Routing.Layout.read_limit` | [Katznelson.RouteRead.lean:21](LeanPool-Palomar/Katznelson/RouteRead.lean#L21) | [L39780](Standalone/Katznelson.lean#L39780) |
| `Reading.Reader.read_limit` | [Katznelson.ReadEstimate.lean:71](LeanPool-Palomar/Katznelson/ReadEstimate.lean#L71) | [L29455](Standalone/Katznelson.lean#L29455) |
| `Routing.Layout.scan` | [Katznelson.RouteWash.lean:47](LeanPool-Palomar/Katznelson/RouteWash.lean#L47) | [L39402](Standalone/Katznelson.lean#L39402) |
| `Routing.Layout.counts` | [Katznelson.RouteCounts.lean:19](LeanPool-Palomar/Katznelson/RouteCounts.lean#L19) | [L39678](Standalone/Katznelson.lean#L39678) |

### Corollary 20.1 (TeX 3083)

| Declaration | Module | Standalone |
|---|---|---|
| `finite_step` | [Katznelson.TheoremB.lean:21](LeanPool-Palomar/Katznelson/TheoremB.lean#L21) | [L42722](Standalone/Katznelson.lean#L42722) |
| `countable_step` | [Katznelson.TheoremB.lean:27](LeanPool-Palomar/Katznelson/TheoremB.lean#L27) | [L42728](Standalone/Katznelson.lean#L42728) |
| `cantor_step` | [Katznelson.TheoremB.lean:34](LeanPool-Palomar/Katznelson/TheoremB.lean#L34) | [L42735](Standalone/Katznelson.lean#L42735) |
| `Examples.printed_finite` | [Katznelson.PrintedSteps.lean:10](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L10) | [L43858](Standalone/Katznelson.lean#L43858) |
| `Examples.printed_limit` | [Katznelson.PrintedSteps.lean:24](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L24) | [L43872](Standalone/Katznelson.lean#L43872) |
| `Examples.printed_all` | [Katznelson.PrintedSteps.lean:40](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L40) | [L43888](Standalone/Katznelson.lean#L43888) |

### Lemma A.1 (TeX 3124)

| Declaration | Module | Standalone |
|---|---|---|
| `Sphere.cyclic_sphere` | [Katznelson.Sphere.lean:38](LeanPool-Palomar/Katznelson/Sphere.lean#L38) | [L5421](Standalone/Katznelson.lean#L5421) |
| `Paper.cyclic_complex` | [Katznelson.SpherePair.lean:23](LeanPool-Palomar/Katznelson/SpherePair.lean#L23) | [L43972](Standalone/Katznelson.lean#L43972) |

### Lemma B.1 (TeX 3192)

| Declaration | Module | Standalone |
|---|---|---|
| `Hamming.uniform_exception` | [Katznelson.Hamming.lean:43](LeanPool-Palomar/Katznelson/Hamming.lean#L43) | [L28458](Standalone/Katznelson.lean#L28458) |

### Lemma C.1 (TeX 3348)

| Declaration | Module | Standalone |
|---|---|---|
| `Switches.simultaneous` | [Katznelson.LocalLemma.lean:17](LeanPool-Palomar/Katznelson/LocalLemma.lean#L17) | [L36687](Standalone/Katznelson.lean#L36687) |
| `Switches.Kit.horizontal` | [Katznelson.SwitchMotion.lean:21](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L21) | [L36601](Standalone/Katznelson.lean#L36601) |
| `Switches.Kit.high` | [Katznelson.SwitchMotion.lean:27](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L27) | [L36607](Standalone/Katznelson.lean#L36607) |
| `Switches.Kit.high_rev` | [Katznelson.SwitchMotion.lean:34](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L34) | [L36614](Standalone/Katznelson.lean#L36614) |
| `Switches.Kit.vertical` | [Katznelson.SwitchMotion.lean:43](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L43) | [L36623](Standalone/Katznelson.lean#L36623) |
| `Switches.Kit.protected_step` | [Katznelson.SwitchMotion.lean:53](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L53) | [L36633](Standalone/Katznelson.lean#L36633) |
| `Switches.Push.lateral` | [Katznelson.SwitchTurn.lean:16](LeanPool-Palomar/Katznelson/SwitchTurn.lean#L16) | [L35095](Standalone/Katznelson.lean#L35095) |
| `Switches.return_turn` | [Katznelson.SwitchTurn.lean:38](LeanPool-Palomar/Katznelson/SwitchTurn.lean#L38) | [L35117](Standalone/Katznelson.lean#L35117) |
| `Channels.product_result` | [Katznelson.LocalSpectrum.lean:14](LeanPool-Palomar/Katznelson/LocalSpectrum.lean#L14) | [L36727](Standalone/Katznelson.lean#L36727) |
| `Paper.local_rank` | [Katznelson.RankResult.lean:43](LeanPool-Palomar/Katznelson/RankResult.lean#L43) | [L44228](Standalone/Katznelson.lean#L44228) |
| `Paper.phase_step` | [Katznelson.ComplexPhase.lean:19](LeanPool-Palomar/Katznelson/ComplexPhase.lean#L19) | [L44025](Standalone/Katznelson.lean#L44025) |
| `Paper.inverse_step` | [Katznelson.ComplexPhase.lean:25](LeanPool-Palomar/Katznelson/ComplexPhase.lean#L25) | [L44031](Standalone/Katznelson.lean#L44031) |
| `Paper.later` | [Katznelson.ComplexPhase.lean:37](LeanPool-Palomar/Katznelson/ComplexPhase.lean#L37) | [L44043](Standalone/Katznelson.lean#L44043) |
| `Paper.vertical_guard` | [Katznelson.StatusChecks.lean:14](LeanPool-Palomar/Katznelson/StatusChecks.lean#L14) | [L44096](Standalone/Katznelson.lean#L44096) |
| `Paper.vertical_values` | [Katznelson.StatusChecks.lean:30](LeanPool-Palomar/Katznelson/StatusChecks.lean#L30) | [L44112](Standalone/Katznelson.lean#L44112) |
| `Paper.horizontal_values` | [Katznelson.HorizontalValues.lean:16](LeanPool-Palomar/Katznelson/HorizontalValues.lean#L16) | [L44152](Standalone/Katznelson.lean#L44152) |
| `Paper.antipode` | [Katznelson.HorizontalValues.lean:40](LeanPool-Palomar/Katznelson/HorizontalValues.lean#L40) | [L44176](Standalone/Katznelson.lean#L44176) |
| `Channels.common_max` | [Katznelson.CommonMaximum.lean:13](LeanPool-Palomar/Katznelson/CommonMaximum.lean#L13) | [L44256](Standalone/Katznelson.lean#L44256) |
| `Paper.local_data` | [Katznelson.ActualBand.lean:49](LeanPool-Palomar/Katznelson/ActualBand.lean#L49) | [L44947](Standalone/Katznelson.lean#L44947) |
| `Paper.no_weight` | [Katznelson.ActualBand.lean:63](LeanPool-Palomar/Katznelson/ActualBand.lean#L63) | [L44961](Standalone/Katznelson.lean#L44961) |
| `Paper.common_band` | [Katznelson.ActualBand.lean:32](LeanPool-Palomar/Katznelson/ActualBand.lean#L32) | [L44930](Standalone/Katznelson.lean#L44930) |

### Nilpotency steps and incomparable tests (introduction)

| Declaration | Module | Standalone |
|---|---|---|
| `Steps.nil_chain` | [Katznelson.OneStep.lean:47](LeanPool-Palomar/Katznelson/OneStep.lean#L47) | [L64681](Standalone/Katznelson.lean#L64681) |
| `Steps.nil_point` | [Katznelson.PointBridge.lean:13](LeanPool-Palomar/Katznelson/PointBridge.lean#L13) | [L64699](Standalone/Katznelson.lean#L64699) |
| `Steps.nil_iff_each` | [Katznelson.PointEquality.lean:26](LeanPool-Palomar/Katznelson/PointEquality.lean#L26) | [L65065](Standalone/Katznelson.lean#L65065) |
| `Steps.nil_iff_arithmetic` | [Katznelson.PointEquality.lean:29](LeanPool-Palomar/Katznelson/PointEquality.lean#L29) | [L65068](Standalone/Katznelson.lean#L65068) |
| `Steps.band_eq` | [Katznelson.StepsStrict.lean:15](LeanPool-Palomar/Katznelson/StepsStrict.lean#L15) | [L64611](Standalone/Katznelson.lean#L64611) |
| `Steps.band_passes` | [Katznelson.PowerTest.lean:31](LeanPool-Palomar/Katznelson/PowerTest.lean#L31) | [L63716](Standalone/Katznelson.lean#L63716) |
| `Steps.Skew.impossible` | [Katznelson.ShearMiss.lean:15](LeanPool-Palomar/Katznelson/ShearMiss.lean#L15) | [L64575](Standalone/Katznelson.lean#L64575) |
| `Steps.Skew.exact_class` | [Katznelson.ShearClass.lean:27](LeanPool-Palomar/Katznelson/ShearClass.lean#L27) | [L64760](Standalone/Katznelson.lean#L64760) |
| `Steps.Skew.every_orbit` | [Katznelson.ShearMinimal.lean:37](LeanPool-Palomar/Katznelson/ShearMinimal.lean#L37) | [L64958](Standalone/Katznelson.lean#L64958) |
| `Steps.Skew.binomial_torus` | [Katznelson.ShearCalculations.lean:24](LeanPool-Palomar/Katznelson/ShearCalculations.lean#L24) | [L64998](Standalone/Katznelson.lean#L64998) |
| `Steps.Skew.jump_formula` | [Katznelson.ShearDiff.lean:37](LeanPool-Palomar/Katznelson/ShearDiff.lean#L37) | [L64807](Standalone/Katznelson.lean#L64807) |
| `Steps.Skew.no_multiple` | [Katznelson.ShearBox.lean:12](LeanPool-Palomar/Katznelson/ShearBox.lean#L12) | [L64900](Standalone/Katznelson.lean#L64900) |
| `Steps.square_top` | [Katznelson.SquareTop.lean:44](LeanPool-Palomar/Katznelson/SquareTop.lean#L44) | [L63865](Standalone/Katznelson.lean#L63865) |
| `Steps.incomparable` | [Katznelson.Incomparable.lean:12](LeanPool-Palomar/Katznelson/Incomparable.lean#L12) | [L64723](Standalone/Katznelson.lean#L64723) |

### Additional finite rotation forms

| Declaration | Module | Standalone |
|---|---|---|
| `FiniteRotation.finite_rotations` | [Katznelson.FiniteInput.lean:29](LeanPool-Palomar/Katznelson/FiniteInput.lean#L29) | [L8145](Standalone/Katznelson.lean#L8145) |
| `Paper.rotations_complex` | [Katznelson.SpherePair.lean:41](LeanPool-Palomar/Katznelson/SpherePair.lean#L41) | [L43990](Standalone/Katznelson.lean#L43990) |

### Worked examples and supporting statements

| Declaration | Module | Standalone |
|---|---|---|
| `Examples.single_distance` | [Katznelson.ExampleFinite.lean:10](LeanPool-Palomar/Katznelson/ExampleFinite.lean#L10) | [L43120](Standalone/Katznelson.lean#L43120) |
| `Examples.three_distances` | [Katznelson.ExampleFinite.lean:23](LeanPool-Palomar/Katznelson/ExampleFinite.lean#L23) | [L43133](Standalone/Katznelson.lean#L43133) |
| `Reading.odd_profile` | [Katznelson.ReadOdd.lean:53](LeanPool-Palomar/Katznelson/ReadOdd.lean#L53) | [L30098](Standalone/Katznelson.lean#L30098) |
| `Examples.printed_eight` | [Katznelson.ExampleIndices.lean:21](LeanPool-Palomar/Katznelson/ExampleIndices.lean#L21) | [L43021](Standalone/Katznelson.lean#L43021) |
| `Examples.seconds` | [Katznelson.ExamplePairs.lean:12](LeanPool-Palomar/Katznelson/ExamplePairs.lean#L12) | [L43051](Standalone/Katznelson.lean#L43051) |
| `Examples.thirds` | [Katznelson.ExamplePairs.lean:22](LeanPool-Palomar/Katznelson/ExamplePairs.lean#L22) | [L43061](Standalone/Katznelson.lean#L43061) |
| `Examples.finite_words` | [Katznelson.ExampleTable.lean:12](LeanPool-Palomar/Katznelson/ExampleTable.lean#L12) | [L42797](Standalone/Katznelson.lean#L42797) |
| `Examples.limit_words` | [Katznelson.ExampleTable.lean:26](LeanPool-Palomar/Katznelson/ExampleTable.lean#L26) | [L42811](Standalone/Katznelson.lean#L42811) |
| `Examples.all_words` | [Katznelson.ExampleTable.lean:38](LeanPool-Palomar/Katznelson/ExampleTable.lean#L38) | [L42823](Standalone/Katznelson.lean#L42823) |
| `Examples.table_counts` | [Katznelson.ExampleTable.lean:45](LeanPool-Palomar/Katznelson/ExampleTable.lean#L45) | [L42830](Standalone/Katznelson.lean#L42830) |
| `Examples.lexicographic` | [Katznelson.ExampleLex.lean:37](LeanPool-Palomar/Katznelson/ExampleLex.lean#L37) | [L42892](Standalone/Katznelson.lean#L42892) |
| `Examples.four_batch` | [Katznelson.ExampleFour.lean:22](LeanPool-Palomar/Katznelson/ExampleFour.lean#L22) | [L43092](Standalone/Katznelson.lean#L43092) |
| `Examples.fourth` | [Katznelson.ExampleIndices.lean:26](LeanPool-Palomar/Katznelson/ExampleIndices.lean#L26) | [L43026](Standalone/Katznelson.lean#L43026) |
| `Examples.separating_sets` | [Katznelson.ExampleSets.lean:25](LeanPool-Palomar/Katznelson/ExampleSets.lean#L25) | [L43163](Standalone/Katznelson.lean#L43163) |
| `Examples.actual_four` | [Katznelson.PrintedFour.lean:15](LeanPool-Palomar/Katznelson/PrintedFour.lean#L15) | [L43921](Standalone/Katznelson.lean#L43921) |
| `Examples.proper_size` | [Katznelson.PrintedSets.lean:34](LeanPool-Palomar/Katznelson/PrintedSets.lean#L34) | [L43838](Standalone/Katznelson.lean#L43838) |
| `Examples.exact_prescription` | [Katznelson.PrintedSets.lean:22](LeanPool-Palomar/Katznelson/PrintedSets.lean#L22) | [L43826](Standalone/Katznelson.lean#L43826) |
| `Paper.hierarchy` | [Katznelson.Hierarchy.lean:14](LeanPool-Palomar/Katznelson/Hierarchy.lean#L14) | [L44558](Standalone/Katznelson.lean#L44558) |
| `Rotations.bohr_iff` | [Katznelson.RotationTest.lean:51](LeanPool-Palomar/Katznelson/RotationTest.lean#L51) | [L44541](Standalone/Katznelson.lean#L44541) |
| `Paper.equicontinuous_iff` | [Katznelson.Equicontinuity.lean:45](LeanPool-Palomar/Katznelson/Equicontinuity.lean#L45) | [L44742](Standalone/Katznelson.lean#L44742) |
| `Paper.second_difference` | [Katznelson.SecondDifference.lean:36](LeanPool-Palomar/Katznelson/SecondDifference.lean#L36) | [L44680](Standalone/Katznelson.lean#L44680) |
| `Paper.top_bohr` | [Katznelson.CoverTest.lean:40](LeanPool-Palomar/Katznelson/CoverTest.lean#L40) | [L44803](Standalone/Katznelson.lean#L44803) |
| `Paper.complement_test` | [Katznelson.Complements.lean:15](LeanPool-Palomar/Katznelson/Complements.lean#L15) | [L44822](Standalone/Katznelson.lean#L44822) |
| `Paper.minimal_iff` | [Katznelson.Generator.lean:43](LeanPool-Palomar/Katznelson/Generator.lean#L43) | [L43489](Standalone/Katznelson.lean#L43489) |
| `Paper.returns_iff` | [Katznelson.Generator.lean:54](LeanPool-Palomar/Katznelson/Generator.lean#L54) | [L43500](Standalone/Katznelson.lean#L43500) |
| `Paper.invariant_iff` | [Katznelson.Generator.lean:66](LeanPool-Palomar/Katznelson/Generator.lean#L66) | [L43512](Standalone/Katznelson.lean#L43512) |
| `Paper.ergodic_iff` | [Katznelson.Generator.lean:72](LeanPool-Palomar/Katznelson/Generator.lean#L72) | [L43518](Standalone/Katznelson.lean#L43518) |
| `Paper.identifies` | [Katznelson.Generator.lean:91](LeanPool-Palomar/Katznelson/Generator.lean#L91) | [L43537](Standalone/Katznelson.lean#L43537) |
| `Paper.interpolation_example` | [Katznelson.Interpolate.lean:52](LeanPool-Palomar/Katznelson/Interpolate.lean#L52) | [L45023](Standalone/Katznelson.lean#L45023) |
| `Paper.frontier_index` | [Katznelson.Illustrations.lean:13](LeanPool-Palomar/Katznelson/Illustrations.lean#L13) | [L45065](Standalone/Katznelson.lean#L45065) |
| `Paper.probe_number` | [Katznelson.Illustrations.lean:22](LeanPool-Palomar/Katznelson/Illustrations.lean#L22) | [L45074](Standalone/Katznelson.lean#L45074) |
| `Paper.symmetric_bound` | [Katznelson.Illustrations.lean:34](LeanPool-Palomar/Katznelson/Illustrations.lean#L34) | [L45086](Standalone/Katznelson.lean#L45086) |
