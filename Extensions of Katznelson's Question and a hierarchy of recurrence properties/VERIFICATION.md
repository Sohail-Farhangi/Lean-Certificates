# Verification and paper-to-Lean index

**Extensions of Katznelson's Question and a hierarchy of recurrence properties** · [Reproduction guide](README.md) · [Challenge](LeanPool-Palomar/Palomar/Challenge.lean) · [Solution](LeanPool-Palomar/Palomar/Solution.lean)

| Input | Pinned value |
|---|---|
| Manuscript | 100 pages, 29 December 2026; `Extensions_of_Katznelsons_Question_and_a_hierarchy_of_recurrence_properties.pdf` |
| PDF SHA-256 | `d7ebc3a1878a15294ef14aef5c7631daea49d6f70e3bae00f88a53e9bf9e12bb` |
| TeX SHA-256 | `a46f12fd27e9ea97f5defec261ef7e794cc2a9079fd1e1c8d5894e4f7b16832f` |
| Previous certificate | [95-page version](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties/tree/ad6fbee87f8639ff218f30ad956750fd4d2f56af) · [previous modular branch snapshot](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties/tree/6781ff4ebddda7213b74a2a3a813d52d8aa30d4c) |
| Lean | `leanprover/lean4:v4.36.0-rc1` |
| Mathlib | [`3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`](https://github.com/leanprover-community/mathlib4/tree/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6) |
| Lake dependency manifest | [Modular](LeanPool-Palomar/lake-manifest.json) and [standalone](Standalone/lake-manifest.json), identical |
| Proof sources | 2,696 modules (173,417 lines), or one file (174,710 lines) |
| Single-file SHA-256 | `e19d2d8f8f1818ee2d9b2bd2866033132a1eb3110b16a18cc4022a99c0239ce3` |
| Package checksums | [SHA256SUMS](SHA256SUMS), paths relative to this directory |

From this directory, `sha256sum -c SHA256SUMS` checks the files of both editions against the manifest. It does not run Lean. For the build, axiom checks and kernel replay, follow the [reproduction commands](README.md).

The previous manuscript and this one have the same filename. Match the file hash before using page numbers. The new challenge interfaces require the same missed set to cover in four consecutive inverse translates in B and C, and the binary one-cylinder to cover in eleven in D. The earlier versions are not substituted for these assertions.

## Local verification record

All 44 numbered results are indexed in both editions, with two entries for Lemma 16.2. [Index.lean](LeanPool-Palomar/Index.lean) checks 510 distinct names and reports the axioms of 205 individual targets. The previous 361 names and all 87 previous axiom queries remain. Both indexes derive the main statements in expanded notation, and check the reverse phase and threshold cases in Appendix C. The two conjectures and the proposed four-cover strengthenings in Question 29.2 are statements only. The bounds and examples around that question are proved.

The builds used Lean 4.36.0-rc1 on x86-64 Windows and local copies of all nine locked dependencies. We checked 9,982 Lean files and 27 configuration inputs against the pinned Git objects, allowing CRLF normalization. For the modular build we verified the old source and object hashes before reusing 2,445 unchanged modules. The 248 new `Covers` modules, the root and both `Palomar` modules were compiled for this revision. The 174,710-line single-file project was built independently from source. See the [reproduction commands](README.md). These are local checks, not a third-party review or registry decision.

| Edition | Modules | Declaration entries | Repeat entries | Also external | Project names | Private | Compiler-only |
|---|---:|---:|---:|---:|---:|---:|---:|
| Modular | 2,696 | 26,909 | 67 | 1 | 26,841 | 3,068 | 75 |
| Single-file | 1 | 26,051 | 0 | 0 | 26,051 | 2,766 | 75 |

“Project names” counts distinct names after removing repeat occurrences and names owned by dependencies. The two rightmost columns are included in that count. The inventory requires coincident theorems to have the same type and proof expression. It verifies that no safe project declaration refers to a compiler-only implementation. The counts differ between packages because Lean generates and shares auxiliary declarations differently in a single file.

* **Axioms.** The audit traversed every project declaration, including private ones. It found only `propext`, `Classical.choice` and `Quot.sound`. It found no new axiom declarations. The explicit reports matched by name across the two editions.
* **Proof dependencies.** We checked all 45 alignments and all four challenge solutions as theorems. Their dependency closures exclude the unproved questions and conjectures and the old conditional §21.5 route. The checks also require the proof paths for the new covers.
* **Kernel checks.** The modular replay verified that its base contained no project modules, then replayed 26,834 declaration entries in dependency order. The standalone project passed `leanchecker -v Katznelson`. We also ran the bundled checker with `--fresh` on `Palomar.Solution` and `Katznelson`, respectively.
* **Agreement.** Starting with the 510 indexed names we compared 2,392 signatures and 1,455 definition bodies; the broader comparison covered 20,912 signatures and 7,027 definition bodies. Both reported zero unresolved differences.
* **Countercheck.** In a separate local test we kept all the old nonreturn conditions but dropped the four-covers from B and C and relaxed D from eleven to twelve. These weaker formulations have Lean proofs from the current results. Nonetheless the expanded index examples for B, C and D failed as intended. The indexed comparator identified exactly three differing bodies: `Submission.ExactObstruction`, `Submission.CoveredObstruction` and `Submission.ArticleD`. A harmless beta expansion of the type of `articleA` was accepted. The test variants are not part of the published projects.

## What was compared

[Compare.lean](LeanPool-Palomar/Compare.lean) imports the two compiled projects into **separate** environments. It starts with all 510 names in [Index.lean](LeanPool-Palomar/Index.lean). Its default run also begins from every safe project declaration with a nonprivate, noninternal name outside the four generated families below. For each, it follows the project constants in types, definition bodies and the constructors of inductive types. It checks the actual elaborated expressions with `Kernel.check` and compares them using `Kernel.isDefEq` in **both** environments. Universe parameter names are normalized in declaration order. Implicit arguments and typeclass arguments are present in the expressions.

The single-file elaborator may share an auxiliary proof or match function that was separate in the modular build. The comparison expands project-generated `_proof_*`, `_simp_*`, `_abel_*` and `match_*` constants at use sites and checks conversion of each expanded expression against the original in its source environment. There are five explicitly paired anonymous local instances: three for the measure on the circle (`NilBohr/AlweissSeparation.lean`) and two for the measurable structure on an option type (`Revision/EHFiniteObservableEntropy.lean`). Lean uses the module root as part of each generated name. The comparator verifies their pairing is one-to-one, checks both their types and bodies (including the proof-valued instances), and unfolds references to these instances at use sites. No arbitrary renaming of mathematical declarations is allowed. The two kernel replays check proofs independently. The comparison is not a proof that the informal manuscript and its formal interpretation are equivalent.

## How to use this index

Each heading refers to the printed PDF, with page numbers for the numbered results. All names in the first column are relative to `Katznelson`. A result may have several entries because the paper groups several assertions in one statement or because an intermediate and a literal interface are both useful. The modules contain additional lemmas. Use the modular links if the GitHub single-file view is too large to render.

[Theorem A](#result-a) · [Theorem B](#result-b) · [Theorem C](#result-c) · [Theorem D](#result-d) · [Other statements and examples](#other-results) · [Numbered displays](#numbered-displays)

### Proposition 1.1 (p. 5)

One character and a strict 1/3 test. The cover consequences for at most three sets include the translates of a single set. The proof is included even though the paper cites it.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `three_colors` | theorem | [`Katznelson.Character:56`](LeanPool-Palomar/Katznelson/Character.lean#L56) | [L528](Standalone/Katznelson.lean#L528) |
| `Bohr.no_three` | theorem | [`Katznelson.Dynamics:103`](LeanPool-Palomar/Katznelson/Dynamics.lean#L103) | [L667](Standalone/Katznelson.lean#L667) |
| `System.cover_return` | theorem | [`Katznelson.Dynamics:64`](LeanPool-Palomar/Katznelson/Dynamics.lean#L64) | [L628](Standalone/Katznelson.lean#L628) |
| `System.cover_translate_return` | theorem | [`Katznelson.Dynamics:75`](LeanPool-Palomar/Katznelson/Dynamics.lean#L75) | [L639](Standalone/Katznelson.lean#L639) |
| `Paper.three_cover` | theorem | [`Katznelson.CoverTest:33`](LeanPool-Palomar/Katznelson/CoverTest.lean#L33) | [L44889](Standalone/Katznelson.lean#L44889) |

<a id="result-a"></a>

### Theorem A (p. 5)

One set of positive multiples of four, the distal and binary obstructions together, and polynomial point tests. Includes chromatic number four, common word frequencies and the two corollaries of §13.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Submission.articleA` | theorem | [`Palomar.Solution:30`](LeanPool-Palomar/Palomar/Solution.lean#L30) | [L174698](Standalone/Katznelson.lean#L174698) |
| `Revised.fullA` | theorem | [`Revision.XNSynthesis:16`](LeanPool-Palomar/Revision/XNSynthesis.lean#L16) | [L158109](Standalone/Katznelson.lean#L158109) |
| `Revised.theoremA` | theorem | [`Revision.TheoremA:66`](LeanPool-Palomar/Revision/TheoremA.lean#L66) | [L70468](Standalone/Katznelson.lean#L70468) |
| `Revised.RankTwoWitness` | def | [`Revision.TheoremA:25`](LeanPool-Palomar/Revision/TheoremA.lean#L25) | [L70427](Standalone/Katznelson.lean#L70427) |
| `Revised.FourOpen` | def | [`Revision.TheoremA:21`](LeanPool-Palomar/Revision/TheoremA.lean#L21) | [L70423](Standalone/Katznelson.lean#L70423) |
| `Revised.PolynomialReturns.FullNil` | def | [`Revision.XNAll:14`](LeanPool-Palomar/Revision/XNAll.lean#L14) | [L158003](Standalone/Katznelson.lean#L158003) |
| `Revised.PolynomialReturns.full` | theorem | [`Revision.XNAll:21`](LeanPool-Palomar/Revision/XNAll.lean#L21) | [L158010](Standalone/Katznelson.lean#L158010) |
| `theoremA` | theorem | [`Katznelson.TheoremA:12`](LeanPool-Palomar/Katznelson/TheoremA.lean#L12) | [L27499](Standalone/Katznelson.lean#L27499) |
| `Submission.sharp` | theorem | [`Palomar.Solution:17`](LeanPool-Palomar/Palomar/Solution.lean#L17) | [L174685](Standalone/Katznelson.lean#L174685) |
| `Paper.nil_four_translates` | theorem | [`Katznelson.NilLiteral:13`](LeanPool-Palomar/Katznelson/NilLiteral.lean#L13) | [L49735](Standalone/Katznelson.lean#L49735) |
| `Paper.nil_every_sequence` | theorem | [`Katznelson.NilFrequencies:12`](LeanPool-Palomar/Katznelson/NilFrequencies.lean#L12) | [L49761](Standalone/Katznelson.lean#L49761) |
| `nil_finite_list` | theorem | [`Katznelson.NilGeometry:50`](LeanPool-Palomar/Katznelson/NilGeometry.lean#L50) | [L27482](Standalone/Katznelson.lean#L27482) |
| `nil_infinite` | theorem | [`Katznelson.NilGeometry:38`](LeanPool-Palomar/Katznelson/NilGeometry.lean#L38) | [L27470](Standalone/Katznelson.lean#L27470) |
| `nil_progressions` | theorem | [`Katznelson.NilProgressions:19`](LeanPool-Palomar/Katznelson/NilProgressions.lean#L19) | [L65116](Standalone/Katznelson.lean#L65116) |
| `bohr_corollary` | theorem | [`Katznelson.TheoremA:17`](LeanPool-Palomar/Katznelson/TheoremA.lean#L17) | [L27504](Standalone/Katznelson.lean#L27504) |
| `Paper.four_translates` | theorem | [`Katznelson.Literal:58`](LeanPool-Palomar/Katznelson/Literal.lean#L58) | [L43691](Standalone/Katznelson.lean#L43691) |
| `Paper.every_sequence` | theorem | [`Katznelson.SharedFrequencies:29`](LeanPool-Palomar/Katznelson/SharedFrequencies.lean#L29) | [L43754](Standalone/Katznelson.lean#L43754) |

<a id="result-b"></a>

### Theorem B (p. 7)

At every positive n, the same distances pass the lower-rank measurable and open tests. The strictly ergodic obstruction has topological and measurable rank exactly n + 1. Four consecutive translates of its missed open set cover; three arbitrary translates cannot.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Submission.articleB` | theorem | [`Palomar.Solution:33`](LeanPool-Palomar/Palomar/Solution.lean#L33) | [L174701](Standalone/Katznelson.lean#L174701) |
| `Stack.Clock.paperB` | theorem | [`Covers.Rank:42`](LeanPool-Palomar/Covers/Rank.lean#L42) | [L174230](Standalone/Katznelson.lean#L174230) |
| `Stack.Clock.CoveredRank` | def | [`Covers.Rank:33`](LeanPool-Palomar/Covers/Rank.lean#L33) | [L174221](Standalone/Katznelson.lean#L174221) |
| `Stack.Clock.construction` | theorem | [`Covers.Rank:21`](LeanPool-Palomar/Covers/Rank.lean#L21) | [L174209](Standalone/Katznelson.lean#L174209) |
| `Stack.Clock.times` | def | [`Covers.Rank:18`](LeanPool-Palomar/Covers/Rank.lean#L18) | [L174206](Standalone/Katznelson.lean#L174206) |
| `Stack.Clock.trial_point` | theorem | [`Covers.Trial:35`](LeanPool-Palomar/Covers/Trial.lean#L35) | [L174140](Standalone/Katznelson.lean#L174140) |
| `Stack.Clock.select` | theorem | [`Covers.Select:14`](LeanPool-Palomar/Covers/Select.lean#L14) | [L174169](Standalone/Katznelson.lean#L174169) |
| `ShortCover.torus_rank` | theorem | [`Covers.Sharp:22`](LeanPool-Palomar/Covers/Sharp.lean#L22) | [L174434](Standalone/Katznelson.lean#L174434) |
| `ShortCover.bohr_of_rank` | theorem | [`Covers.Sharp:39`](LeanPool-Palomar/Covers/Sharp.lean#L39) | [L174451](Standalone/Katznelson.lean#L174451) |
| `ShortCover.optimalB` | theorem | [`Covers.Sharp:51`](LeanPool-Palomar/Covers/Sharp.lean#L51) | [L174463](Standalone/Katznelson.lean#L174463) |

<a id="result-c"></a>

### Theorem C (p. 8)

One set for the distal measurable, open, linear pointwise and joint-root tests. One strictly ergodic, uniformly rigid, zero-entropy witness with weakly mixing law and a missed open set whose first four inverse translates cover. Four is optimal.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Submission.articleC` | theorem | [`Palomar.Solution:36`](LeanPool-Palomar/Palomar/Solution.lean#L36) | [L174704](Standalone/Katznelson.lean#L174704) |
| `Revised.paperC_four` | theorem | [`Covers.Distal:20`](LeanPool-Palomar/Covers/Distal.lean#L20) | [L173850](Standalone/Katznelson.lean#L173850) |
| `ZeroCase.Clock.CoveredObstruction` | def | [`Covers.Obstruct:25`](LeanPool-Palomar/Covers/Obstruct.lean#L25) | [L173576](Standalone/Katznelson.lean#L173576) |
| `ZeroCase.Clock.obstruction` | theorem | [`Covers.Obstruct:31`](LeanPool-Palomar/Covers/Obstruct.lean#L31) | [L173582](Standalone/Katznelson.lean#L173582) |
| `ZeroCase.Clock.admissible` | theorem | [`Covers.Tracks:18`](LeanPool-Palomar/Covers/Tracks.lean#L18) | [L173719](Standalone/Katznelson.lean#L173719) |
| `ZeroCase.Clock.pointwise` | theorem | [`Covers.Tracks:23`](LeanPool-Palomar/Covers/Tracks.lean#L23) | [L173724](Standalone/Katznelson.lean#L173724) |
| `ZeroCase.Clock.joint` | theorem | [`Covers.Tracks:33`](LeanPool-Palomar/Covers/Tracks.lean#L33) | [L173734](Standalone/Katznelson.lean#L173734) |
| `ShortCover.optimalC` | theorem | [`Covers.Sharp:58`](LeanPool-Palomar/Covers/Sharp.lean#L58) | [L174470](Standalone/Katznelson.lean#L174470) |

<a id="result-d"></a>

### Theorem D (p. 9)

Every minimal witness forces a cardinal lower bound. One binary witness realizes the prescribed space of ergodic probabilities up to homeomorphism. The one-cylinder has no forbidden return and covers in eleven consecutive inverse translates.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Submission.articleD` | theorem | [`Palomar.Solution:39`](LeanPool-Palomar/Palomar/Solution.lean#L39) | [L174707](Standalone/Katznelson.lean#L174707) |
| `Revised.paperD_eleven` | theorem | [`Covers.Boundary:11`](LeanPool-Palomar/Covers/Boundary.lean#L11) | [L172788](Standalone/Katznelson.lean#L172788) |
| `Eleven.Tempo.complete` | theorem | [`Covers.ElevenCover:31`](LeanPool-Palomar/Covers/ElevenCover.lean#L31) | [L172772](Standalone/Katznelson.lean#L172772) |
| `Eleven.Tempo.antichain_result` | theorem | [`Covers.ElevenCover:21`](LeanPool-Palomar/Covers/ElevenCover.lean#L21) | [L172762](Standalone/Katznelson.lean#L172762) |
| `Eleven.Tempo.Result` | def | [`Covers.Classified:18`](LeanPool-Palomar/Covers/Classified.lean#L18) | [L171803](Standalone/Katznelson.lean#L171803) |
| `Eleven.Tempo.ElevenHits` | abbrev | [`Covers.Film:22`](LeanPool-Palomar/Covers/Film.lean#L22) | [L170019](Standalone/Katznelson.lean#L170019) |
| `Eleven.Tempo.words` | theorem | [`Covers.Words:10`](LeanPool-Palomar/Covers/Words.lean#L10) | [L174643](Standalone/Katznelson.lean#L174643) |

### Proposition 2.1 (p. 10)

Equivalence of topological, syndetic-difference and chromatic recurrence; also fixed-colour and complement formulations.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `dictionary` | theorem | [`Katznelson.Dictionary:91`](LeanPool-Palomar/Katznelson/Dictionary.lean#L91) | [L1578](Standalone/Katznelson.lean#L1578) |
| `Paper.fixed_colors` | theorem | [`Katznelson.CoverTest:20`](LeanPool-Palomar/Katznelson/CoverTest.lean#L20) | [L44876](Standalone/Katznelson.lean#L44876) |
| `Paper.difference_question` | theorem | [`Katznelson.Complements:49`](LeanPool-Palomar/Katznelson/Complements.lean#L49) | [L44949](Standalone/Katznelson.lean#L44949) |
| `Paper.coloring_question` | theorem | [`Katznelson.Complements:72`](LeanPool-Palomar/Katznelson/Complements.lean#L72) | [L44972](Standalone/Katznelson.lean#L44972) |

### Lemma 2.2 (p. 11)

Binary coding of a nonreturn, including the finite translate cover with the null-boundary hypothesis for the measure-preserving coding.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `coding` | theorem | [`Katznelson.Coding:92`](LeanPool-Palomar/Katznelson/Coding.lean#L92) | [L1932](Standalone/Katznelson.lean#L1932) |
| `coding_preserving` | theorem | [`Katznelson.Coding:102`](LeanPool-Palomar/Katznelson/Coding.lean#L102) | [L1942](Standalone/Katznelson.lean#L1942) |

### Proposition 3.1 (p. 13)

A basic Bohr neighbourhood minus the difference set has upper Banach density zero. The interval supremum precedes the limsup.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `folner` | theorem | [`Katznelson.Folner:13`](LeanPool-Palomar/Katznelson/Folner.lean#L13) | [L3829](Standalone/Katznelson.lean#L3829) |
| `Paper.folner_density` | theorem | [`Katznelson.Banach:76`](LeanPool-Palomar/Katznelson/Banach.lean#L76) | [L43488](Standalone/Katznelson.lean#L43488) |
| `Paper.positive_iff` | theorem | [`Katznelson.Banach:52`](LeanPool-Palomar/Katznelson/Banach.lean#L52) | [L43464](Standalone/Katznelson.lean#L43464) |
| `Paper.zero_iff` | theorem | [`Katznelson.Banach:71`](LeanPool-Palomar/Katznelson/Banach.lean#L71) | [L43483](Standalone/Katznelson.lean#L43483) |

### Corollary 4.1 (p. 17)

Sharp minima for the two finite-dimensional tests, including the boundary cases in the dimension.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `exact_minima` | theorem | [`Katznelson.TheoremA:22`](LeanPool-Palomar/Katznelson/TheoremA.lean#L22) | [L27509](Standalone/Katznelson.lean#L27509) |

### Lemma 5.1 (p. 18)

At the prescribed point, the same real plane of codimension at most the Lie dimension works in every positive tail.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Flag.free_directions` | theorem | [`Katznelson.Vertical:44`](LeanPool-Palomar/Katznelson/Vertical.lean#L44) | [L47536](Standalone/Katznelson.lean#L47536) |

### Lemma 5.2 (p. 18)

A countable catalogue of compact families with arbitrary repetitions. The dilated test is contained in the prescribed neighbourhood (5.1).

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Flag.catalogue` | theorem | [`Katznelson.Catalogue:41`](LeanPool-Palomar/Katznelson/Catalogue.lean#L41) | [L48008](Standalone/Katznelson.lean#L48008) |

### Lemma 6.1 (p. 20)

The Euclidean supremum in (6.1) and the real subspace condition (6.2) hold on a common open set. The underlying construction gives the uniform margin δ/2.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `CentralShift.printed6_1` | theorem | [`Revision.XPGRotations:19`](LeanPool-Palomar/Revision/XPGRotations.lean#L19) | [L159288](Standalone/Katznelson.lean#L159288) |
| `FiniteRotation.torus_rotations` | theorem | [`Katznelson.TorusRotation:24`](LeanPool-Palomar/Katznelson/TorusRotation.lean#L24) | [L9654](Standalone/Katznelson.lean#L9654) |

### Proposition 6.2 (p. 20)

One periodic sphere-valued word for the whole compact parameter family. Equations (6.3)–(6.6) include both divisibilities, the bounds on the finite set, slow motion and rotation.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `CentralShift.printed6_2` | theorem | [`Revision.XPGPeriodic:16`](LeanPool-Palomar/Revision/XPGPeriodic.lean#L16) | [L159249](Standalone/Katznelson.lean#L159249) |
| `Flag.periodic_word` | theorem | [`Katznelson.FamilyWord:28`](LeanPool-Palomar/Katznelson/FamilyWord.lean#L28) | [L48155](Standalone/Katznelson.lean#L48155) |
| `Tower.real_word` | theorem | [`Katznelson.RealWord:26`](LeanPool-Palomar/Katznelson/RealWord.lean#L26) | [L20939](Standalone/Katznelson.lean#L20939) |
| `Tower.hit_simple` | theorem | [`Katznelson.SimpleTests:11`](LeanPool-Palomar/Katznelson/SimpleTests.lean#L11) | [L21771](Standalone/Katznelson.lean#L21771) |

### Lemma 7.1 (p. 21)

Interpolation on the circle, both divisibilities and the prescribed finite window, with integer exponents.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `FiniteRotation.interpolation_circle` | theorem | [`Katznelson.CircleInterpolation:11`](LeanPool-Palomar/Katznelson/CircleInterpolation.lean#L11) | [L48279](Standalone/Katznelson.lean#L48279) |

### Lemma 8.1 (p. 23)

Correction in the real covering space before reduction modulo periods. At most d scalar coordinates are reset.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `FiniteRotation.prescribed_repair` | theorem | [`Katznelson.Displacement:11`](LeanPool-Palomar/Katznelson/Displacement.lean#L11) | [L48320](Standalone/Katznelson.lean#L48320) |

### Lemma 9.1 (p. 24)

All sufficiently large table sizes, the lower bound on P, logarithmic norm bound, fourth-root threshold and consistent heights on equivalent lifts.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `FiniteRotation.Table.heights_near` | theorem | [`Katznelson.HeightsNear:14`](LeanPool-Palomar/Katznelson/HeightsNear.lean#L14) | [L49692](Standalone/Katznelson.lean#L49692) |

### Lemma 11.1 (p. 27)

A central element of order p(p+1) on a product of two special unitary groups. The continuous two-sphere map has the stated strict Euclidean supremum bound.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `CentralShift.printed11_1` | theorem | [`Revision.XPGSphere:24`](LeanPool-Palomar/Revision/XPGSphere.lean#L24) | [L159353](Standalone/Katznelson.lean#L159353) |
| `CentralShift.lemma11_1` | theorem | [`Revision.Reversal:40`](LeanPool-Palomar/Revision/Reversal.lean#L40) | [L66790](Standalone/Katznelson.lean#L66790) |

### Lemma 11.3 (p. 28)

An equivariant map into a product of special unitary groups. Entries outside the central support are identically the identity.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `CentralShift.printed11_3` | theorem | [`Revision.XPGIsometry:41`](LeanPool-Palomar/Revision/XPGIsometry.lean#L41) | [L159106](Standalone/Katznelson.lean#L159106) |
| `CentralShift.lemma11_3` | theorem | [`Revision.Lift:13`](LeanPool-Palomar/Revision/Lift.lean#L13) | [L70203](Standalone/Katznelson.lean#L70203) |

### Lemma 12.1 (p. 29)

A continuous slow path on the circle and a coupling for every translate of the grid. The joint law uses the uniform index and Haar marginals.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `CompactGrid.printed12_1` | theorem | [`Revision.XPGSpacer:15`](LeanPool-Palomar/Revision/XPGSpacer.lean#L15) | [L159318](Standalone/Katznelson.lean#L159318) |
| `CompactGrid.spacer` | theorem | [`Revision.Loop:84`](LeanPool-Palomar/Revision/Loop.lean#L84) | [L65746](Standalone/Katznelson.lean#L65746) |

### Corollary 13.1 (p. 31)

Uniform recurrence, uniform word frequencies and gaps at most four, together with nil-Bohr exceptions and a Bohr neighbourhood with null exceptional part.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Revised.cor13_1` | theorem | [`Revision.XNSame:24`](LeanPool-Palomar/Revision/XNSame.lean#L24) | [L158044](Standalone/Katznelson.lean#L158044) |
| `Revised.Exceptional` | def | [`Revision.XNSame:16`](LeanPool-Palomar/Revision/XNSame.lean#L16) | [L158036](Standalone/Katznelson.lean#L158036) |
| `Paper.nil_with_frequencies` | theorem | [`Katznelson.NilWordConclusion:14`](LeanPool-Palomar/Katznelson/NilWordConclusion.lean#L14) | [L49786](Standalone/Katznelson.lean#L49786) |
| `exceptional` | theorem | [`Katznelson.TheoremA:27`](LeanPool-Palomar/Katznelson/TheoremA.lean#L27) | [L27514](Standalone/Katznelson.lean#L27514) |
| `Paper.every_pattern` | theorem | [`Katznelson.WordConclusion:15`](LeanPool-Palomar/Katznelson/WordConclusion.lean#L15) | [L43508](Standalone/Katznelson.lean#L43508) |
| `Paper.with_frequencies` | theorem | [`Katznelson.WordConclusion:26`](LeanPool-Palomar/Katznelson/WordConclusion.lean#L26) | [L43519](Standalone/Katznelson.lean#L43519) |

### Corollary 13.2 (p. 32)

A syndetic 2-large set of chromatic number eight and a strictly ergodic obstruction with a clopen eight-translate cover.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Revised.cor13_2` | theorem | [`Revision.XNSame:52`](LeanPool-Palomar/Revision/XNSame.lean#L52) | [L158072](Standalone/Katznelson.lean#L158072) |
| `Revised.Eight` | def | [`Revision.XNSame:42`](LeanPool-Palomar/Revision/XNSame.lean#L42) | [L158062](Standalone/Katznelson.lean#L158062) |
| `Paper.eight_translates` | theorem | [`Katznelson.EightTranslates:14`](LeanPool-Palomar/Katznelson/EightTranslates.lean#L14) | [L63039](Standalone/Katznelson.lean#L63039) |
| `Double.large` | theorem | [`Katznelson.DoubleLarge:18`](LeanPool-Palomar/Katznelson/DoubleLarge.lean#L18) | [L62812](Standalone/Katznelson.lean#L62812) |

### Lemma 14.1 (p. 33)

From the short orbit estimates and the fifth-power separation to one missed nonempty open set covered in four. Compactness gives a uniform positive margin.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `ShortCover.lemma14_1` | theorem | [`Covers.Four:33`](LeanPool-Palomar/Covers/Four.lean#L33) | [L173403](Standalone/Katznelson.lean#L173403) |
| `ShortCover.Margin` | structure | [`Covers.Four:19`](LeanPool-Palomar/Covers/Four.lean#L19) | [L173389](Standalone/Katznelson.lean#L173389) |
| `ShortCover.margin` | theorem | [`Covers.Four:27`](LeanPool-Palomar/Covers/Four.lean#L27) | [L173397](Standalone/Katznelson.lean#L173397) |
| `ShortCover.f` | def | [`Covers.Signal:14`](LeanPool-Palomar/Covers/Signal.lean#L14) | [L173245](Standalone/Katznelson.lean#L173245) |
| `ShortCover.f_cont` | theorem | [`Covers.Signal:16`](LeanPool-Palomar/Covers/Signal.lean#L16) | [L173247](Standalone/Katznelson.lean#L173247) |
| `ShortCover.relation` | theorem | [`Covers.Positive:11`](LeanPool-Palomar/Covers/Positive.lean#L11) | [L173313](Standalone/Katznelson.lean#L173313) |
| `ShortCover.not_all_zero` | theorem | [`Covers.Positive:19`](LeanPool-Palomar/Covers/Positive.lean#L19) | [L173321](Standalone/Katznelson.lean#L173321) |
| `ShortCover.visit` | theorem | [`Covers.Positive:35`](LeanPool-Palomar/Covers/Positive.lean#L35) | [L173337](Standalone/Katznelson.lean#L173337) |
| `ShortCover.uniform_visit` | theorem | [`Covers.Positive:50`](LeanPool-Palomar/Covers/Positive.lean#L50) | [L173352](Standalone/Katznelson.lean#L173352) |
| `Stack.Clock.equation14_1` | theorem | [`Covers.RankFormula:16`](LeanPool-Palomar/Covers/RankFormula.lean#L16) | [L174285](Standalone/Katznelson.lean#L174285) |

### Lemma 14.2 (p. 34)

Two directed graphs of the required chromatic size and a continuous sphere map, including the ordered actions in (14.2) and the central neighbourhood form (14.3).

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `CentralShift.printed14_1` | theorem | [`Revision.XPGGraph:17`](LeanPool-Palomar/Revision/XPGGraph.lean#L17) | [L159133](Standalone/Katznelson.lean#L159133) |
| `DualGraph.lemma14_1` | theorem | [`Revision.DGPair:59`](LeanPool-Palomar/Revision/DGPair.lean#L59) | [L74002](Standalone/Katznelson.lean#L74002) |
| `CentralShift.equation14_3` | theorem | [`Revision.XPGGraph:46`](LeanPool-Palomar/Revision/XPGGraph.lean#L46) | [L159162](Standalone/Katznelson.lean#L159162) |

### Lemma 16.2 (p. 38)

Both lifting statements, for sequences of labelled graphs and for powers. The cyclic proof uses only the simultaneous divergent subsequence hypothesis.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.printed16_2_graph` | theorem | [`Revision.XLGraph:15`](LeanPool-Palomar/Revision/XLGraph.lean#L15) | [L157823](Standalone/Katznelson.lean#L157823) |
| `Lifting.printed16_2_cyclic` | theorem | [`Revision.XLCyclic:26`](LeanPool-Palomar/Revision/XLCyclic.lean#L26) | [L157758](Standalone/Katznelson.lean#L157758) |
| `Lifting.lemma16_2_graph` | theorem | [`Revision.ULemma:32`](LeanPool-Palomar/Revision/ULemma.lean#L32) | [L84430](Standalone/Katznelson.lean#L84430) |
| `Lifting.lemma16_2_cyclic` | theorem | [`Revision.ULemma:41`](LeanPool-Palomar/Revision/ULemma.lean#L41) | [L84439](Standalone/Katznelson.lean#L84439) |

### Lemma 17.1 (p. 47)

Every angle in turns, finite central order explicit, and the Euclidean norm in two complex coordinates.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `CentralShift.printed17_1` | theorem | [`Revision.XPGIsometry:31`](LeanPool-Palomar/Revision/XPGIsometry.lean#L31) | [L159096](Standalone/Katznelson.lean#L159096) |
| `CentralShift.lemma17_1` | theorem | [`Revision.Reversal:29`](LeanPool-Palomar/Revision/Reversal.lean#L29) | [L66779](Standalone/Katznelson.lean#L66779) |

### Lemma 19.1 (p. 53)

A continuous sphere map with the required uniform Haar integral approximation on the prescribed finite family.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Sampler.lemma19_1` | theorem | [`Revision.HaarPhase:12`](LeanPool-Palomar/Revision/HaarPhase.lean#L12) | [L74758](Standalone/Katznelson.lean#L74758) |

### Lemma 19.2 (p. 54)

One map, one denominator and one finite set for all the geometric tests and rotations, with the two additional uniform estimates (19.6)–(19.8).

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Sampler.printed19_2` | theorem | [`Revision.XGExact:14`](LeanPool-Palomar/Revision/XGExact.lean#L14) | [L155744](Standalone/Katznelson.lean#L155744) |
| `Sampler.lemma19_2` | theorem | [`Revision.Upgrade:31`](LeanPool-Palomar/Revision/Upgrade.lean#L31) | [L75153](Standalone/Katznelson.lean#L75153) |

### Proposition 20.1 (p. 57)

Every motion in the closure of powers is good for each ergodic distal tower. Definition 16.1 is also checked using the printed rounding convention.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.skew_proposition20_1` | theorem | [`Revision.RTheoremC:43`](LeanPool-Palomar/Revision/RTheoremC.lean#L43) | [L89803](Standalone/Katznelson.lean#L89803) |
| `Lifting.proposition20_1` | theorem | [`Revision.UProposition:17`](LeanPool-Palomar/Revision/UProposition.lean#L17) | [L85389](Standalone/Katznelson.lean#L85389) |

### Proposition 20.2 (p. 58)

Approximate an arbitrary prescribed motion while returning the chosen point of an unrelated distal system. The sequence is strictly increasing.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `ZeroCase.Record.proposition20_2` | theorem | [`Revision.Prescribe:19`](LeanPool-Palomar/Revision/Prescribe.lean#L19) | [L85038](Standalone/Katznelson.lean#L85038) |

### Proposition 21.1 (p. 59)

A single finitely supported probability on a translated window for any finite list of tests, with arbitrary integer polynomial constants and complex L∞ inputs. The ordinary limits are in L².

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.Averaging.finite_weight_21_1` | theorem | [`Revision.XSFinite:17`](LeanPool-Palomar/Revision/XSFinite.lean#L17) | [L159597](Standalone/Katznelson.lean#L159597) |
| `Lifting.Averaging.printed21_1` | theorem | [`Revision.XSPlacement:17`](LeanPool-Palomar/Revision/XSPlacement.lean#L17) | [L155185](Standalone/Katznelson.lean#L155185) |
| `Lifting.Averaging.Positive.proposition21_1` | theorem | [`Revision.YPlacement:16`](LeanPool-Palomar/Revision/YPlacement.lean#L16) | [L110095](Standalone/Katznelson.lean#L110095) |

### Lemma 21.2 (p. 60)

One finitely supported probability on the original window, real and complex forms, with the projection onto the second generator’s fixed vectors.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.Averaging.finite_weight_21_2` | theorem | [`Revision.XSCommon:16`](LeanPool-Palomar/Revision/XSCommon.lean#L16) | [L159531](Standalone/Katznelson.lean#L159531) |
| `Lifting.Averaging.lemma21_2_complex` | theorem | [`Revision.AComplexLemma:13`](LeanPool-Palomar/Revision/AComplexLemma.lean#L13) | [L97098](Standalone/Katznelson.lean#L97098) |
| `Lifting.Averaging.lemma21_2` | theorem | [`Revision.ALemma:15`](LeanPool-Palomar/Revision/ALemma.lean#L15) | [L92672](Standalone/Katznelson.lean#L92672) |

### Proposition 21.3 (p. 64)

The strictly ergodic distal two-torus example with second coordinate exactly 1/2 at every positive square and a neighbourhood missed at all those times.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Square.proposition21_3` | theorem | [`Revision.Square:23`](LeanPool-Palomar/Revision/Square.lean#L23) | [L123046](Standalone/Katznelson.lean#L123046) |

### Lemma 22.1 (p. 66)

Crossing for directed records: no probability can pass two different profiles in a minimal witness of nonrecurrence. The dilation can be any positive integer.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Eleven.lemma22_1` | theorem | [`Covers.Dilation:35`](LeanPool-Palomar/Covers/Dilation.lean#L35) | [L172955](Standalone/Katznelson.lean#L172955) |
| `Eleven.Tempo.recode` | theorem | [`Covers.Anti:36`](LeanPool-Palomar/Covers/Anti.lean#L36) | [L170449](Standalone/Katznelson.lean#L170449) |
| `Eleven.Directed` | structure | [`Covers.Directed:15`](LeanPool-Palomar/Covers/Directed.lean#L15) | [L163896](Standalone/Katznelson.lean#L163896) |
| `Eleven.Good` | def | [`Covers.Directed:48`](LeanPool-Palomar/Covers/Directed.lean#L48) | [L163929](Standalone/Katznelson.lean#L163929) |
| `Eleven.Directed.cross` | theorem | [`Covers.Directed:23`](LeanPool-Palomar/Covers/Directed.lean#L23) | [L163904](Standalone/Katznelson.lean#L163904) |
| `Eleven.Directed.unique` | theorem | [`Covers.Identify:28`](LeanPool-Palomar/Covers/Identify.lean#L28) | [L163972](Standalone/Katznelson.lean#L163972) |
| `Eleven.Directed.cardinal` | theorem | [`Covers.Identify:38`](LeanPool-Palomar/Covers/Identify.lean#L38) | [L163982](Standalone/Katznelson.lean#L163982) |
| `Eleven.spread` | def | [`Covers.Dilation:15`](LeanPool-Palomar/Covers/Dilation.lean#L15) | [L172935](Standalone/Katznelson.lean#L172935) |
| `Eleven.gaps` | def | [`Covers.Dilation:18`](LeanPool-Palomar/Covers/Dilation.lean#L18) | [L172938](Standalone/Katznelson.lean#L172938) |

### Proposition 22.2 (p. 67)

A diagram with summable bounds for each restriction separately forces an ergodic law for a given profile. Every qualifying subsequential graph limit is tested. The theorem with final quantifiers constructs the input diagrams.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Eleven.proposition22_2` | theorem | [`Covers.Restrict:35`](LeanPool-Palomar/Covers/Restrict.lean#L35) | [L174341](Standalone/Katznelson.lean#L174341) |
| `Eleven.Diagram` | structure | [`Covers.Panels:11`](LeanPool-Palomar/Covers/Panels.lean#L11) | [L163769](Standalone/Katznelson.lean#L163769) |
| `Eleven.Diagram.common` | theorem | [`Covers.Panels:39`](LeanPool-Palomar/Covers/Panels.lean#L39) | [L163797](Standalone/Katznelson.lean#L163797) |
| `Eleven.Diagram.start_by` | theorem | [`Covers.Panels:71`](LeanPool-Palomar/Covers/Panels.lean#L71) | [L163829](Standalone/Katznelson.lean#L163829) |
| `Eleven.ChartsAt` | def | [`Covers.ChartAt:31`](LeanPool-Palomar/Covers/ChartAt.lean#L31) | [L172995](Standalone/Katznelson.lean#L172995) |
| `Eleven.separate_tests` | theorem | [`Covers.Costs:14`](LeanPool-Palomar/Covers/Costs.lean#L14) | [L173093](Standalone/Katznelson.lean#L173093) |
| `Eleven.ChartsAt.test` | theorem | [`Covers.Restrict:17`](LeanPool-Palomar/Covers/Restrict.lean#L17) | [L174323](Standalone/Katznelson.lean#L174323) |
| `Eleven.Available.force` | theorem | [`Covers.Directed:51`](LeanPool-Palomar/Covers/Directed.lean#L51) | [L163932](Standalone/Katznelson.lean#L163932) |

### Lemma 25.1 (p. 76)

At all ranks of signed words, uniformly in the integer origin: phase, slot and four parity-matched weights including wraps and borrows. The exact lower lag is proved separately. The dynamical proof of D uses an alternate implementation.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `FourCopies.Walk.all_ranks` | theorem | [`Covers.WordBound:15`](LeanPool-Palomar/Covers/WordBound.lean#L15) | [L174611](Standalone/Katznelson.lean#L174611) |
| `Eleven.Near` | structure | [`Covers.Integer:29`](LeanPool-Palomar/Covers/Integer.lean#L29) | [L164280](Standalone/Katznelson.lean#L164280) |
| `Eleven.Program.Runs.jump` | theorem | [`Covers.Program:47`](LeanPool-Palomar/Covers/Program.lean#L47) | [L164412](Standalone/Katznelson.lean#L164412) |
| `Eleven.Program.Runs.comparison` | theorem | [`Covers.Program:57`](LeanPool-Palomar/Covers/Program.lean#L57) | [L164422](Standalone/Katznelson.lean#L164422) |
| `Eleven.Device.Sound.local_step` | theorem | [`Covers.Sound:21`](LeanPool-Palomar/Covers/Sound.lean#L21) | [L169268](Standalone/Katznelson.lean#L169268) |
| `Eleven.Device.Sound.solo` | theorem | [`Covers.Sound:30`](LeanPool-Palomar/Covers/Sound.lean#L30) | [L169277](Standalone/Katznelson.lean#L169277) |
| `Eleven.Device.Sound.dual` | theorem | [`Covers.Sound:38`](LeanPool-Palomar/Covers/Sound.lean#L38) | [L169285](Standalone/Katznelson.lean#L169285) |
| `Eleven.Device.exact_lag` | theorem | [`Covers.Readout:28`](LeanPool-Palomar/Covers/Readout.lean#L28) | [L169335](Standalone/Katznelson.lean#L169335) |
| `FourCopies.update` | theorem | [`Covers.Radix:30`](LeanPool-Palomar/Covers/Radix.lean#L30) | [L168796](Standalone/Katznelson.lean#L168796) |
| `FourCopies.low_phase` | theorem | [`Covers.LowPhase:11`](LeanPool-Palomar/Covers/LowPhase.lean#L11) | [L168833](Standalone/Katznelson.lean#L168833) |
| `FourCopies.digit_step` | theorem | [`Covers.DigitStep:11`](LeanPool-Palomar/Covers/DigitStep.lean#L11) | [L168615](Standalone/Katznelson.lean#L168615) |
| `FourCopies.lemma25_1` | theorem | [`Covers.DetailedCarry:16`](LeanPool-Palomar/Covers/DetailedCarry.lean#L16) | [L168919](Standalone/Katznelson.lean#L168919) |
| `FourCopies.quiet_lag` | theorem | [`Covers.ExactLag:13`](LeanPool-Palomar/Covers/ExactLag.lean#L13) | [L168960](Standalone/Katznelson.lean#L168960) |
| `FourCopies.Radices` | structure | [`Covers.DigitWord:9`](LeanPool-Palomar/Covers/DigitWord.lean#L9) | [L169005](Standalone/Katznelson.lean#L169005) |
| `FourCopies.Walk` | structure | [`Covers.DigitWord:37`](LeanPool-Palomar/Covers/DigitWord.lean#L37) | [L169033](Standalone/Katznelson.lean#L169033) |
| `FourCopies.Walk.limited` | theorem | [`Covers.DigitWord:55`](LeanPool-Palomar/Covers/DigitWord.lean#L55) | [L169051](Standalone/Katznelson.lean#L169051) |
| `FourCopies.Walk.cut` | theorem | [`Covers.UpperWord:24`](LeanPool-Palomar/Covers/UpperWord.lean#L24) | [L174583](Standalone/Katznelson.lean#L174583) |
| `FourCopies.Radices.before_lag` | theorem | [`Covers.AllLags:21`](LeanPool-Palomar/Covers/AllLags.lean#L21) | [L169099](Standalone/Katznelson.lean#L169099) |

### Lemma 25.2 (p. 76)

One finite change handles a finite family of signed pairs, zero records, a unit shift and initial lags at every sufficiently large cutoff, with compatible terminal state. The limit tests hold at every integer translate.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Eleven.Tempo.finite_comparison` | theorem | [`Covers.CompleteTests:21`](LeanPool-Palomar/Covers/CompleteTests.lean#L21) | [L173061](Standalone/Katznelson.lean#L173061) |
| `Eleven.Tempo.comparisons` | theorem | [`Covers.CompareMoves:19`](LeanPool-Palomar/Covers/CompareMoves.lean#L19) | [L171353](Standalone/Katznelson.lean#L171353) |
| `Eleven.Tempo.two_tests` | theorem | [`Covers.TestsAt:16`](LeanPool-Palomar/Covers/TestsAt.lean#L16) | [L171399](Standalone/Katznelson.lean#L171399) |
| `Eleven.Tempo.vanishing` | theorem | [`Covers.TestsAt:40`](LeanPool-Palomar/Covers/TestsAt.lean#L40) | [L171423](Standalone/Katznelson.lean#L171423) |
| `Eleven.Tempo.first` | theorem | [`Covers.BPM:18`](LeanPool-Palomar/Covers/BPM.lean#L18) | [L169471](Standalone/Katznelson.lean#L169471) |
| `Eleven.Tempo.second` | theorem | [`Covers.BPM:29`](LeanPool-Palomar/Covers/BPM.lean#L29) | [L169482](Standalone/Katznelson.lean#L169482) |
| `Eleven.Tempo.separate` | theorem | [`Covers.BPM:41`](LeanPool-Palomar/Covers/BPM.lean#L41) | [L169494](Standalone/Katznelson.lean#L169494) |
| `Eleven.Tempo.positive` | theorem | [`Covers.BPM:52`](LeanPool-Palomar/Covers/BPM.lean#L52) | [L169505](Standalone/Katznelson.lean#L169505) |
| `FourCopies.reverse_phase` | theorem | [`Covers.Reversal:12`](LeanPool-Palomar/Covers/Reversal.lean#L12) | [L171268](Standalone/Katznelson.lean#L171268) |
| `Eleven.Tempo.lemma25_2` | theorem | [`Covers.TwoTests:24`](LeanPool-Palomar/Covers/TwoTests.lean#L24) | [L171450](Standalone/Katznelson.lean#L171450) |
| `Eleven.Tempo.pure_one` | theorem | [`Covers.TwoTests:53`](LeanPool-Palomar/Covers/TwoTests.lean#L53) | [L171479](Standalone/Katznelson.lean#L171479) |
| `Eleven.Loom.prefix_value` | theorem | [`Covers.SignedRay:25`](LeanPool-Palomar/Covers/SignedRay.lean#L25) | [L173032](Standalone/Katznelson.lean#L173032) |
| `Eleven.Tempo.Checks` | structure | [`Covers.BatchTests:18`](LeanPool-Palomar/Covers/BatchTests.lean#L18) | [L171547](Standalone/Katznelson.lean#L171547) |
| `Eleven.Tempo.tested_near` | theorem | [`Covers.BatchTests:40`](LeanPool-Palomar/Covers/BatchTests.lean#L40) | [L171569](Standalone/Katznelson.lean#L171569) |

### Lemma 27.1 (p. 80)

Eleven pairs of continuous odd sphere tests with simultaneous strict positivity. Thin levels and the area-zero consequence are both checked.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Eleven.Charts.lemma27_1` | theorem | [`Covers.Atlas:23`](LeanPool-Palomar/Covers/Atlas.lean#L23) | [L167411](Standalone/Katznelson.lean#L167411) |
| `Eleven.Charts.Atlas` | structure | [`Covers.Atlas:12`](LeanPool-Palomar/Covers/Atlas.lean#L12) | [L167400](Standalone/Katznelson.lean#L167400) |
| `Eleven.Charts.area_planes` | theorem | [`Covers.Area:30`](LeanPool-Palomar/Covers/Area.lean#L30) | [L169652](Standalone/Katznelson.lean#L169652) |
| `Eleven.Charts.chart_levels` | theorem | [`Covers.Area:66`](LeanPool-Palomar/Covers/Area.lean#L66) | [L169688](Standalone/Katznelson.lean#L169688) |
| `Eleven.Charts.overlap` | theorem | [`Covers.Scale:38`](LeanPool-Palomar/Covers/Scale.lean#L38) | [L167531](Standalone/Katznelson.lean#L167531) |
| `Eleven.Charts.exclude` | theorem | [`Covers.Scale:48`](LeanPool-Palomar/Covers/Scale.lean#L48) | [L167541](Standalone/Katznelson.lean#L167541) |

### Proposition 27.2 (p. 83)

There is a common lit bit for successive states; no bit is common to the endpoints of any forbidden displacement.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Eleven.Tempo.proposition27_2` | theorem | [`Covers.CommonBit:21`](LeanPool-Palomar/Covers/CommonBit.lean#L21) | [L171311](Standalone/Katznelson.lean#L171311) |
| `Eleven.Tempo.lit` | def | [`Covers.CommonBit:14`](LeanPool-Palomar/Covers/CommonBit.lean#L14) | [L171304](Standalone/Katznelson.lean#L171304) |
| `Eleven.Tempo.within` | theorem | [`Covers.Threshold:42`](LeanPool-Palomar/Covers/Threshold.lean#L42) | [L169735](Standalone/Katznelson.lean#L169735) |
| `Eleven.Tempo.thin` | theorem | [`Covers.Shade:55`](LeanPool-Palomar/Covers/Shade.lean#L55) | [L169840](Standalone/Katznelson.lean#L169840) |

### Lemma 28.1 (p. 83)

An ergodic law good for a profile has that eventual profile almost surely. The complementary-bit encoding imposes no condition on the prescribed closed space.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Eleven.Tempo.lemma28_1` | theorem | [`Covers.BeforeCoding:76`](LeanPool-Palomar/Covers/BeforeCoding.lean#L76) | [L171691](Standalone/Katznelson.lean#L171691) |
| `Eleven.Tempo.lag_error` | theorem | [`Covers.BeforeCoding:38`](LeanPool-Palomar/Covers/BeforeCoding.lean#L38) | [L171653](Standalone/Katznelson.lean#L171653) |
| `Eleven.Tempo.Classifies.recover` | theorem | [`Covers.Recover:34`](LeanPool-Palomar/Covers/Recover.lean#L34) | [L170390](Standalone/Katznelson.lean#L170390) |
| `Eleven.Tempo.Classifies.transfer` | theorem | [`Covers.TopologyLaw:28`](LeanPool-Palomar/Covers/TopologyLaw.lean#L28) | [L171727](Standalone/Katznelson.lean#L171727) |
| `Eleven.Tempo.eleven` | theorem | [`Covers.Film:24`](LeanPool-Palomar/Covers/Film.lean#L24) | [L170021](Standalone/Katznelson.lean#L170021) |
| `Eleven.Tempo.avoids` | theorem | [`Covers.Film:47`](LeanPool-Palomar/Covers/Film.lean#L47) | [L170044](Standalone/Katznelson.lean#L170044) |
| `Eleven.Tempo.Classifies.result` | theorem | [`Covers.Classified:24`](LeanPool-Palomar/Covers/Classified.lean#L24) | [L171809](Standalone/Katznelson.lean#L171809) |

### Corollary 29.1 (p. 85)

The finite, convergent-sequence and Cantor cases, retaining the same eleven-translate clopen cover in each case.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Examples.corollary29_1` | theorem | [`Covers.ThreeApplications:10`](LeanPool-Palomar/Covers/ThreeApplications.lean#L10) | [L174535](Standalone/Katznelson.lean#L174535) |
| `Examples.bounded_finite` | theorem | [`Covers.Cases:11`](LeanPool-Palomar/Covers/Cases.lean#L11) | [L172875](Standalone/Katznelson.lean#L172875) |
| `Examples.bounded_limit` | theorem | [`Covers.Cases:24`](LeanPool-Palomar/Covers/Cases.lean#L24) | [L172888](Standalone/Katznelson.lean#L172888) |
| `Examples.bounded_all` | theorem | [`Covers.Cases:39`](LeanPool-Palomar/Covers/Cases.lean#L39) | [L172903](Standalone/Katznelson.lean#L172903) |

### Proposition 30.2 (p. 87)

For each n, one system of zero measure-theoretic entropy and one positive-measure event work for all nonempty configurations of size at most n. Each new intersection has measure at most that of the original. Includes the binary version and the density-test equivalence.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `TailBound.Symbols.binary29_2` | theorem | [`Revision.XPEBinary:25`](LeanPool-Palomar/Revision/XPEBinary.lean#L25) | [L158934](Standalone/Katznelson.lean#L158934) |
| `TailBound.proposition29_2` | theorem | [`Revision.Proposition29:17`](LeanPool-Palomar/Revision/Proposition29.lean#L17) | [L122376](Standalone/Katznelson.lean#L122376) |
| `TailBound.zero_iff` | theorem | [`Revision.Proposition29:32`](LeanPool-Palomar/Revision/Proposition29.lean#L32) | [L122391](Standalone/Katznelson.lean#L122391) |
| `TailBound.Symbols.rate_zero_iff` | theorem | [`Revision.XPERates:22`](LeanPool-Palomar/Revision/XPERates.lean#L22) | [L158969](Standalone/Katznelson.lean#L158969) |
| `TailBound.proposition30_2` | theorem | [`Covers.EntropyNumbers:13`](LeanPool-Palomar/Covers/EntropyNumbers.lean#L13) | [L173882](Standalone/Katznelson.lean#L173882) |

### Lemma A.1 (p. 88)

A power of the prescribed order via a direct homotopy; the complex-coordinate formulation is included.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Sphere.cyclic_sphere` | theorem | [`Katznelson.Sphere:38`](LeanPool-Palomar/Katznelson/Sphere.lean#L38) | [L5514](Standalone/Katznelson.lean#L5514) |
| `Paper.cyclic_complex` | theorem | [`Katznelson.SpherePair:23`](LeanPool-Palomar/Katznelson/SpherePair.lean#L23) | [L44065](Standalone/Katznelson.lean#L44065) |

### Lemma B.1 (p. 89)

Uniform exception budget for every admissible prime, colour count and dimension, by finite cochains.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Hamming.uniform_exception` | theorem | [`Katznelson.Hamming:43`](LeanPool-Palomar/Katznelson/Hamming.lean#L43) | [L28551](Standalone/Katznelson.lean#L28551) |

### Lemma C.1 (p. 91)

The simultaneous local construction, both conditional rarity estimates, motion controls, and the common-band spectral and independence bounds.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Switches.simultaneous` | theorem | [`Katznelson.LocalLemma:17`](LeanPool-Palomar/Katznelson/LocalLemma.lean#L17) | [L36780](Standalone/Katznelson.lean#L36780) |
| `Switches.Kit.horizontal` | theorem | [`Katznelson.SwitchMotion:21`](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L21) | [L36694](Standalone/Katznelson.lean#L36694) |
| `Switches.Kit.high` | theorem | [`Katznelson.SwitchMotion:27`](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L27) | [L36700](Standalone/Katznelson.lean#L36700) |
| `Switches.Kit.high_rev` | theorem | [`Katznelson.SwitchMotion:34`](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L34) | [L36707](Standalone/Katznelson.lean#L36707) |
| `Switches.Kit.vertical` | theorem | [`Katznelson.SwitchMotion:43`](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L43) | [L36716](Standalone/Katznelson.lean#L36716) |
| `Switches.Kit.protected_step` | theorem | [`Katznelson.SwitchMotion:53`](LeanPool-Palomar/Katznelson/SwitchMotion.lean#L53) | [L36726](Standalone/Katznelson.lean#L36726) |
| `Switches.Push.lateral` | theorem | [`Katznelson.SwitchTurn:16`](LeanPool-Palomar/Katznelson/SwitchTurn.lean#L16) | [L35188](Standalone/Katznelson.lean#L35188) |
| `Switches.return_turn` | theorem | [`Katznelson.SwitchTurn:38`](LeanPool-Palomar/Katznelson/SwitchTurn.lean#L38) | [L35210](Standalone/Katznelson.lean#L35210) |
| `Channels.product_result` | theorem | [`Katznelson.LocalSpectrum:14`](LeanPool-Palomar/Katznelson/LocalSpectrum.lean#L14) | [L36820](Standalone/Katznelson.lean#L36820) |
| `Paper.local_rank` | theorem | [`Katznelson.RankResult:43`](LeanPool-Palomar/Katznelson/RankResult.lean#L43) | [L44321](Standalone/Katznelson.lean#L44321) |
| `Paper.phase_step` | theorem | [`Katznelson.ComplexPhase:19`](LeanPool-Palomar/Katznelson/ComplexPhase.lean#L19) | [L44118](Standalone/Katznelson.lean#L44118) |
| `Paper.inverse_step` | theorem | [`Katznelson.ComplexPhase:25`](LeanPool-Palomar/Katznelson/ComplexPhase.lean#L25) | [L44124](Standalone/Katznelson.lean#L44124) |
| `Paper.later` | theorem | [`Katznelson.ComplexPhase:37`](LeanPool-Palomar/Katznelson/ComplexPhase.lean#L37) | [L44136](Standalone/Katznelson.lean#L44136) |
| `Paper.vertical_guard` | theorem | [`Katznelson.StatusChecks:14`](LeanPool-Palomar/Katznelson/StatusChecks.lean#L14) | [L44189](Standalone/Katznelson.lean#L44189) |
| `Paper.vertical_values` | theorem | [`Katznelson.StatusChecks:30`](LeanPool-Palomar/Katznelson/StatusChecks.lean#L30) | [L44205](Standalone/Katznelson.lean#L44205) |
| `Paper.horizontal_values` | theorem | [`Katznelson.HorizontalValues:16`](LeanPool-Palomar/Katznelson/HorizontalValues.lean#L16) | [L44245](Standalone/Katznelson.lean#L44245) |
| `Paper.antipode` | theorem | [`Katznelson.HorizontalValues:40`](LeanPool-Palomar/Katznelson/HorizontalValues.lean#L40) | [L44269](Standalone/Katznelson.lean#L44269) |
| `Channels.common_max` | theorem | [`Katznelson.CommonMaximum:13`](LeanPool-Palomar/Katznelson/CommonMaximum.lean#L13) | [L44349](Standalone/Katznelson.lean#L44349) |
| `Paper.local_data` | theorem | [`Katznelson.ActualBand:49`](LeanPool-Palomar/Katznelson/ActualBand.lean#L49) | [L45040](Standalone/Katznelson.lean#L45040) |
| `Paper.no_weight` | theorem | [`Katznelson.ActualBand:63`](LeanPool-Palomar/Katznelson/ActualBand.lean#L63) | [L45054](Standalone/Katznelson.lean#L45054) |
| `Paper.common_band` | theorem | [`Katznelson.ActualBand:32`](LeanPool-Palomar/Katznelson/ActualBand.lean#L32) | [L45023](Standalone/Katznelson.lean#L45023) |

<a id="other-results"></a>

## Other statements and examples

### Section 19: (19.1) to (19.5) on the observed words

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `ZeroCase.Clock.times` | def | [`Covers.Fifth:15`](LeanPool-Palomar/Covers/Fifth.lean#L15) | [L173521](Standalone/Katznelson.lean#L173521) |
| `ZeroCase.Clock.model` | theorem | [`Covers.Start:37`](LeanPool-Palomar/Covers/Start.lean#L37) | [L173462](Standalone/Katznelson.lean#L173462) |
| `ZeroCase.Clock.build` | theorem | [`Covers.Build:17`](LeanPool-Palomar/Covers/Build.lean#L17) | [L172833](Standalone/Katznelson.lean#L172833) |
| `ZeroCase.Clock.delta` | def | [`Covers.ObservedDelta:15`](LeanPool-Palomar/Covers/ObservedDelta.lean#L15) | [L173610](Standalone/Katznelson.lean#L173610) |
| `ZeroCase.Clock.observable_max` | theorem | [`Covers.ObservedDelta:18`](LeanPool-Palomar/Covers/ObservedDelta.lean#L18) | [L173613](Standalone/Katznelson.lean#L173613) |
| `ZeroCase.Clock.window_limit` | theorem | [`Covers.ObservedDelta:52`](LeanPool-Palomar/Covers/ObservedDelta.lean#L52) | [L173647](Standalone/Katznelson.lean#L173647) |
| `ZeroCase.Clock.revised_set` | theorem | [`Covers.ObservedDelta:36`](LeanPool-Palomar/Covers/ObservedDelta.lean#L36) | [L173631](Standalone/Katznelson.lean#L173631) |
| `ZeroCase.Clock.Estimates` | def | [`Covers.SameWindow:18`](LeanPool-Palomar/Covers/SameWindow.lean#L18) | [L174369](Standalone/Katznelson.lean#L174369) |
| `ZeroCase.Clock.equations` | theorem | [`Covers.SameWindow:27`](LeanPool-Palomar/Covers/SameWindow.lean#L27) | [L174378](Standalone/Katznelson.lean#L174378) |
| `ZeroCase.Clock.same_window` | theorem | [`Covers.SameWindow:31`](LeanPool-Palomar/Covers/SameWindow.lean#L31) | [L174382](Standalone/Katznelson.lean#L174382) |

### Section 21: the observed windows, phase at one and placement at five

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `ZeroCase.Clock.V` | def | [`Covers.DeltaWindow:24`](LeanPool-Palomar/Covers/DeltaWindow.lean#L24) | [L173693](Standalone/Katznelson.lean#L173693) |
| `ZeroCase.Clock.subadd` | theorem | [`Covers.DeltaWindow:16`](LeanPool-Palomar/Covers/DeltaWindow.lean#L16) | [L173685](Standalone/Katznelson.lean#L173685) |
| `ZeroCase.Clock.fifth_window` | theorem | [`Covers.DeltaWindow:26`](LeanPool-Palomar/Covers/DeltaWindow.lean#L26) | [L173695](Standalone/Katznelson.lean#L173695) |
| `ZeroCase.Clock.subwindow` | theorem | [`Covers.ExactWindows:17`](LeanPool-Palomar/Covers/ExactWindows.lean#L17) | [L173912](Standalone/Katznelson.lean#L173912) |
| `ZeroCase.Clock.exact_windows` | theorem | [`Covers.ExactWindows:30`](LeanPool-Palomar/Covers/ExactWindows.lean#L30) | [L173925](Standalone/Katznelson.lean#L173925) |
| `ZeroCase.Clock.equation21_2` | theorem | [`Covers.ExactWindows:47`](LeanPool-Palomar/Covers/ExactWindows.lean#L47) | [L173942](Standalone/Katznelson.lean#L173942) |
| `ZeroCase.Clock.late` | theorem | [`Covers.Inside:15`](LeanPool-Palomar/Covers/Inside.lean#L15) | [L173761](Standalone/Katznelson.lean#L173761) |
| `Lifting.Averaging.Positive.send_five` | theorem | [`Covers.Poly:17`](LeanPool-Palomar/Covers/Poly.lean#L17) | [L173790](Standalone/Katznelson.lean#L173790) |
| `Lifting.Averaging.Positive.near_five` | theorem | [`Covers.Poly:43`](LeanPool-Palomar/Covers/Poly.lean#L43) | [L173816](Standalone/Katznelson.lean#L173816) |

### Sections 23 and 24: simultaneous comparison devices

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Gears.Labels.directed` | theorem | [`Covers.Labels:31`](LeanPool-Palomar/Covers/Labels.lean#L31) | [L164182](Standalone/Katznelson.lean#L164182) |
| `Gears.Labels.all_tests` | theorem | [`Covers.AllTests:32`](LeanPool-Palomar/Covers/AllTests.lean#L32) | [L164231](Standalone/Katznelson.lean#L164231) |
| `Gears.chooseWheel` | theorem | [`Covers.Combined:32`](LeanPool-Palomar/Covers/Combined.lean#L32) | [L162075](Standalone/Katznelson.lean#L162075) |
| `Stages.Interval.separate` | theorem | [`Covers.Separation:17`](LeanPool-Palomar/Covers/Separation.lean#L17) | [L167630](Standalone/Katznelson.lean#L167630) |
| `Stages.Interval.lagRead` | theorem | [`Covers.Separation:48`](LeanPool-Palomar/Covers/Separation.lean#L48) | [L167661](Standalone/Katznelson.lean#L167661) |
| `Stages.schedule` | theorem | [`Covers.Rate:26`](LeanPool-Palomar/Covers/Rate.lean#L26) | [L168128](Standalone/Katznelson.lean#L168128) |
| `Watch.Flow.single` | theorem | [`Covers.Full:27`](LeanPool-Palomar/Covers/Full.lean#L27) | [L165966](Standalone/Katznelson.lean#L165966) |
| `Watch.Flow.paired` | theorem | [`Covers.Full:15`](LeanPool-Palomar/Covers/Full.lean#L15) | [L165954](Standalone/Katznelson.lean#L165954) |

### Section 26: profile assignment and uniqueness

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Eleven.Loom.engine` | theorem | [`Covers.Engine:29`](LeanPool-Palomar/Covers/Engine.lean#L29) | [L163545](Standalone/Katznelson.lean#L163545) |
| `Eleven.Refreshing.install` | theorem | [`Covers.VisitTests:36`](LeanPool-Palomar/Covers/VisitTests.lean#L36) | [L172572](Standalone/Katznelson.lean#L172572) |
| `Eleven.Tempo.settled_ae` | theorem | [`Covers.PureTail:44`](LeanPool-Palomar/Covers/PureTail.lean#L44) | [L171009](Standalone/Katznelson.lean#L171009) |
| `Eleven.Tempo.stable_assignment` | theorem | [`Covers.Assign:33`](LeanPool-Palomar/Covers/Assign.lean#L33) | [L171139](Standalone/Katznelson.lean#L171139) |
| `Eleven.Tempo.unique_profile` | theorem | [`Covers.UniqueProfile:32`](LeanPool-Palomar/Covers/UniqueProfile.lean#L32) | [L172709](Standalone/Katznelson.lean#L172709) |
| `Eleven.Tempo.classify` | theorem | [`Covers.UniqueProfile:60`](LeanPool-Palomar/Covers/UniqueProfile.lean#L60) | [L172737](Standalone/Katznelson.lean#L172737) |

### Section 30: open statement and proved measurable result

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Paper.Configurations.conjecture30_1` | def | [`Covers.EntropyNumbers:23`](LeanPool-Palomar/Covers/EntropyNumbers.lean#L23) | [L173892](Standalone/Katznelson.lean#L173892) |

### Question 29.2: proved bounds and open uniform statements

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Eleven.Permit` | def | [`Covers.Window:11`](LeanPool-Palomar/Covers/Window.lean#L11) | [L173995](Standalone/Katznelson.lean#L173995) |
| `Eleven.loose` | def | [`Covers.Window:15`](LeanPool-Palomar/Covers/Window.lean#L15) | [L173999](Standalone/Katznelson.lean#L173999) |
| `Eleven.consecutive` | def | [`Covers.Window:17`](LeanPool-Palomar/Covers/Window.lean#L17) | [L174001](Standalone/Katznelson.lean#L174001) |
| `Eleven.cons11` | theorem | [`Covers.Window:26`](LeanPool-Palomar/Covers/Window.lean#L26) | [L174010](Standalone/Katznelson.lean#L174010) |
| `Eleven.needed_bohr` | theorem | [`Covers.Window:30`](LeanPool-Palomar/Covers/Window.lean#L30) | [L174014](Standalone/Katznelson.lean#L174014) |
| `Eleven.at_least_four` | theorem | [`Covers.Window:39`](LeanPool-Palomar/Covers/Window.lean#L39) | [L174023](Standalone/Katznelson.lean#L174023) |
| `Eleven.coverNumber` | def | [`Covers.MinCover:10`](LeanPool-Palomar/Covers/MinCover.lean#L10) | [L174040](Standalone/Katznelson.lean#L174040) |
| `Eleven.consecutiveNumber` | def | [`Covers.MinCover:11`](LeanPool-Palomar/Covers/MinCover.lean#L11) | [L174041](Standalone/Katznelson.lean#L174041) |
| `Eleven.range_cover` | theorem | [`Covers.MinCover:13`](LeanPool-Palomar/Covers/MinCover.lean#L13) | [L174043](Standalone/Katznelson.lean#L174043) |
| `Reading.odd_two` | theorem | [`Covers.Singleton:11`](LeanPool-Palomar/Covers/Singleton.lean#L11) | [L174488](Standalone/Katznelson.lean#L174488) |
| `Eleven.UniformFour` | def | [`Covers.MinCover:24`](LeanPool-Palomar/Covers/MinCover.lean#L24) | [L174054](Standalone/Katznelson.lean#L174054) |
| `Eleven.UniformFourConsecutive` | def | [`Covers.MinCover:28`](LeanPool-Palomar/Covers/MinCover.lean#L28) | [L174058](Standalone/Katznelson.lean#L174058) |

### The four updated challenge statements

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Submission.ArticleA` | def | [`Palomar.Challenge:42`](LeanPool-Palomar/Palomar/Challenge.lean#L42) | [L161613](Standalone/Katznelson.lean#L161613) |
| `Submission.ArticleB` | def | [`Palomar.Challenge:61`](LeanPool-Palomar/Palomar/Challenge.lean#L61) | [L161632](Standalone/Katznelson.lean#L161632) |
| `Submission.ArticleC` | def | [`Palomar.Challenge:75`](LeanPool-Palomar/Palomar/Challenge.lean#L75) | [L161646](Standalone/Katznelson.lean#L161646) |
| `Submission.ArticleD` | def | [`Palomar.Challenge:83`](LeanPool-Palomar/Palomar/Challenge.lean#L83) | [L161654](Standalone/Katznelson.lean#L161654) |

### Earlier public targets retained for compatibility

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Submission.sharp` | theorem | [`Palomar.Solution:17`](LeanPool-Palomar/Palomar/Solution.lean#L17) | [L174685](Standalone/Katznelson.lean#L174685) |
| `Submission.minima` | theorem | [`Palomar.Solution:23`](LeanPool-Palomar/Palomar/Solution.lean#L23) | [L174691](Standalone/Katznelson.lean#L174691) |
| `Submission.budget` | theorem | [`Palomar.Solution:25`](LeanPool-Palomar/Palomar/Solution.lean#L25) | [L174693](Standalone/Katznelson.lean#L174693) |
| `Submission.exceptional_word` | theorem | [`Palomar.Solution:24`](LeanPool-Palomar/Palomar/Solution.lean#L24) | [L174692](Standalone/Katznelson.lean#L174692) |
| `Submission.boundaries` | theorem | [`Palomar.Solution:21`](LeanPool-Palomar/Palomar/Solution.lean#L21) | [L174689](Standalone/Katznelson.lean#L174689) |

### Sections 1.1 and 3.2: the near-half independent set

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Correspondence.Kriz.section1_1` | theorem | [`Revision.XKZExample:15`](LeanPool-Palomar/Revision/XKZExample.lean#L15) | [L157705](Standalone/Katznelson.lean#L157705) |
| `Correspondence.Kriz.near_half` | theorem | [`Revision.XKZHalf:29`](LeanPool-Palomar/Revision/XKZHalf.lean#L29) | [L157671](Standalone/Katznelson.lean#L157671) |
| `Correspondence.Kriz.recurrent` | theorem | [`Revision.XKZChain:37`](LeanPool-Palomar/Revision/XKZChain.lean#L37) | [L157270](Standalone/Katznelson.lean#L157270) |
| `Correspondence.Kriz.windows` | theorem | [`Revision.XKZWindows:16`](LeanPool-Palomar/Revision/XKZWindows.lean#L16) | [L157403](Standalone/Katznelson.lean#L157403) |
| `Correspondence.Kriz.large_law` | theorem | [`Revision.XKZLaw:16`](LeanPool-Palomar/Revision/XKZLaw.lean#L16) | [L157494](Standalone/Katznelson.lean#L157494) |
| `Correspondence.Kriz.from_law` | theorem | [`Revision.XKZHalf:17`](LeanPool-Palomar/Revision/XKZHalf.lean#L17) | [L157659](Standalone/Katznelson.lean#L157659) |

### Section 1.2: counting invariant laws

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Paper.Mixtures.continuum` | theorem | [`Revision.XRSegment:41`](LeanPool-Palomar/Revision/XRSegment.lean#L41) | [L159439](Standalone/Katznelson.lean#L159439) |

### Section 1.5: compact steps from the generator and homogeneous fibres

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.One.GeneratorStep` | def | [`Revision.XOGenerator:18`](LeanPool-Palomar/Revision/XOGenerator.lean#L18) | [L158465](Standalone/Katznelson.lean#L158465) |
| `Lifting.One.generator_iff` | theorem | [`Revision.XOGenerator:26`](LeanPool-Palomar/Revision/XOGenerator.lean#L26) | [L158473](Standalone/Katznelson.lean#L158473) |
| `Lifting.One.haar_orbit` | theorem | [`Revision.XOOrbit:17`](LeanPool-Palomar/Revision/XOOrbit.lean#L17) | [L158510](Standalone/Katznelson.lean#L158510) |
| `Lifting.One.homogeneous` | theorem | [`Revision.XOHomogeneous:18`](LeanPool-Palomar/Revision/XOHomogeneous.lean#L18) | [L158549](Standalone/Katznelson.lean#L158549) |
| `Lifting.One.all_times` | theorem | [`Revision.XOAction:28`](LeanPool-Palomar/Revision/XOAction.lean#L28) | [L158162](Standalone/Katznelson.lean#L158162) |
| `Lifting.One.iter_add` | theorem | [`Revision.XORaw:15`](LeanPool-Palomar/Revision/XORaw.lean#L15) | [L158422](Standalone/Katznelson.lean#L158422) |

### Remark 6.3: the order of approximation

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Flag.remark6_3` | theorem | [`Revision.XRRound:15`](LeanPool-Palomar/Revision/XRRound.lean#L15) | [L159387](Standalone/Katznelson.lean#L159387) |

### Sections 1 and 3: recurrence and density

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Correspondence.MR` | def | [`Revision.XCPDictionary:19`](LeanPool-Palomar/Revision/XCPDictionary.lean#L19) | [L123539](Standalone/Katznelson.lean#L123539) |
| `Correspondence.Density` | def | [`Revision.XCPDictionary:23`](LeanPool-Palomar/Revision/XCPDictionary.lean#L23) | [L123543](Standalone/Katznelson.lean#L123543) |
| `Correspondence.correspondence` | theorem | [`Revision.XCPDictionary:70`](LeanPool-Palomar/Revision/XCPDictionary.lean#L70) | [L123590](Standalone/Katznelson.lean#L123590) |
| `Correspondence.law` | theorem | [`Revision.XCPLaw:16`](LeanPool-Palomar/Revision/XCPLaw.lean#L16) | [L123486](Standalone/Katznelson.lean#L123486) |
| `Correspondence.from_symmetric` | theorem | [`Revision.XCPSharp:18`](LeanPool-Palomar/Revision/XCPSharp.lean#L18) | [L123715](Standalone/Katznelson.lean#L123715) |
| `Correspondence.survives` | theorem | [`Revision.XCPSharp:38`](LeanPool-Palomar/Revision/XCPSharp.lean#L38) | [L123735](Standalone/Katznelson.lean#L123735) |
| `Correspondence.half` | theorem | [`Revision.XCPSharp:29`](LeanPool-Palomar/Revision/XCPSharp.lean#L29) | [L123726](Standalone/Katznelson.lean#L123726) |
| `Correspondence.density_syndetic` | theorem | [`Revision.XCPKriz:18`](LeanPool-Palomar/Revision/XCPKriz.lean#L18) | [L123762](Standalone/Katznelson.lean#L123762) |
| `Correspondence.consequences` | theorem | [`Revision.XCPKriz:21`](LeanPool-Palomar/Revision/XCPKriz.lean#L21) | [L123765](Standalone/Katznelson.lean#L123765) |

### Section 30: full correspondence for configurations

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Correspondence.Patterns` | def | [`Revision.XCPPatterns:19`](LeanPool-Palomar/Revision/XCPPatterns.lean#L19) | [L123612](Standalone/Katznelson.lean#L123612) |
| `Correspondence.patterns_iff` | theorem | [`Revision.XCPFamily:47`](LeanPool-Palomar/Revision/XCPFamily.lean#L47) | [L123689](Standalone/Katznelson.lean#L123689) |
| `Correspondence.bounded_patterns` | theorem | [`Revision.XCPFamily:51`](LeanPool-Palomar/Revision/XCPFamily.lean#L51) | [L123693](Standalone/Katznelson.lean#L123693) |

### Section 1.6: statement of Conjecture 1.2 and its elementary consequences (not a proof of the general conjecture)

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Paper.Threshold.Multiple` | def | [`Revision.XTThreshold:15`](LeanPool-Palomar/Revision/XTThreshold.lean#L15) | [L160078](Standalone/Katznelson.lean#L160078) |
| `Paper.Threshold.Realization` | def | [`Revision.XTThreshold:20`](LeanPool-Palomar/Revision/XTThreshold.lean#L20) | [L160083](Standalone/Katznelson.lean#L160083) |
| `Paper.Threshold.conjecture1_2` | def | [`Revision.XTThreshold:24`](LeanPool-Palomar/Revision/XTThreshold.lean#L24) | [L160087](Standalone/Katznelson.lean#L160087) |
| `Paper.Threshold.necessary` | theorem | [`Revision.XTThreshold:28`](LeanPool-Palomar/Revision/XTThreshold.lean#L28) | [L160091](Standalone/Katznelson.lean#L160091) |
| `Paper.Threshold.lower_bound` | theorem | [`Revision.XTFinite:15`](LeanPool-Palomar/Revision/XTFinite.lean#L15) | [L160120](Standalone/Katznelson.lean#L160120) |
| `Paper.Threshold.finite_consequence` | theorem | [`Revision.XTFinite:25`](LeanPool-Palomar/Revision/XTFinite.lean#L25) | [L160130](Standalone/Katznelson.lean#L160130) |
| `Paper.Threshold.vacuous` | theorem | [`Revision.XTThreshold:36`](LeanPool-Palomar/Revision/XTThreshold.lean#L36) | [L160099](Standalone/Katznelson.lean#L160099) |
| `Paper.Threshold.singleton` | theorem | [`Revision.XTFinite:20`](LeanPool-Palomar/Revision/XTFinite.lean#L20) | [L160125](Standalone/Katznelson.lean#L160125) |

### Section 30: statement of Conjecture 30.1 and the ordinary specialization (not a proof of the conjecture)

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Paper.Configurations.invariant` | def | [`Revision.XTPatterns:18`](LeanPool-Palomar/Revision/XTPatterns.lean#L18) | [L160166](Standalone/Katznelson.lean#L160166) |
| `Paper.Configurations.Good` | def | [`Revision.XTPatterns:21`](LeanPool-Palomar/Revision/XTPatterns.lean#L21) | [L160169](Standalone/Katznelson.lean#L160169) |
| `Paper.Configurations.Test` | def | [`Revision.XTTest:15`](LeanPool-Palomar/Revision/XTTest.lean#L15) | [L160334](Standalone/Katznelson.lean#L160334) |
| `Paper.Configurations.conjecture29_1` | def | [`Revision.XTTest:21`](LeanPool-Palomar/Revision/XTTest.lean#L21) | [L160340](Standalone/Katznelson.lean#L160340) |
| `Paper.Configurations.Single` | def | [`Revision.XTTest:25`](LeanPool-Palomar/Revision/XTTest.lean#L25) | [L160344](Standalone/Katznelson.lean#L160344) |
| `Paper.Configurations.block_translate` | theorem | [`Revision.XTPatterns:27`](LeanPool-Palomar/Revision/XTPatterns.lean#L27) | [L160175](Standalone/Katznelson.lean#L160175) |
| `Paper.Configurations.good_shifts` | theorem | [`Revision.XTPatterns:43`](LeanPool-Palomar/Revision/XTPatterns.lean#L43) | [L160191](Standalone/Katznelson.lean#L160191) |
| `Paper.Configurations.pairs` | def | [`Revision.XTPairs:13`](LeanPool-Palomar/Revision/XTPairs.lean#L13) | [L160215](Standalone/Katznelson.lean#L160215) |
| `Paper.Configurations.pairs_invariant` | theorem | [`Revision.XTPairs:16`](LeanPool-Palomar/Revision/XTPairs.lean#L16) | [L160218](Standalone/Katznelson.lean#L160218) |
| `Paper.Configurations.pairs_card` | theorem | [`Revision.XTPairs:21`](LeanPool-Palomar/Revision/XTPairs.lean#L21) | [L160223](Standalone/Katznelson.lean#L160223) |
| `Paper.Configurations.pairs_iff` | theorem | [`Revision.XTPairs:25`](LeanPool-Palomar/Revision/XTPairs.lean#L25) | [L160227](Standalone/Katznelson.lean#L160227) |
| `Paper.Configurations.pair_test` | theorem | [`Revision.XTTest:30`](LeanPool-Palomar/Revision/XTTest.lean#L30) | [L160349](Standalone/Katznelson.lean#L160349) |
| `Paper.Configurations.single_specialization` | theorem | [`Revision.XTTest:39`](LeanPool-Palomar/Revision/XTTest.lean#L39) | [L160358](Standalone/Katznelson.lean#L160358) |

### Nilpotency steps and incomparable tests

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Steps.nil_chain` | theorem | [`Katznelson.OneStep:47`](LeanPool-Palomar/Katznelson/OneStep.lean#L47) | [L64774](Standalone/Katznelson.lean#L64774) |
| `Steps.nil_point` | theorem | [`Katznelson.PointBridge:13`](LeanPool-Palomar/Katznelson/PointBridge.lean#L13) | [L64792](Standalone/Katznelson.lean#L64792) |
| `Steps.nil_iff_each` | theorem | [`Katznelson.PointEquality:26`](LeanPool-Palomar/Katznelson/PointEquality.lean#L26) | [L65158](Standalone/Katznelson.lean#L65158) |
| `Steps.nil_iff_arithmetic` | theorem | [`Katznelson.PointEquality:29`](LeanPool-Palomar/Katznelson/PointEquality.lean#L29) | [L65161](Standalone/Katznelson.lean#L65161) |
| `Steps.band_eq` | theorem | [`Katznelson.StepsStrict:15`](LeanPool-Palomar/Katznelson/StepsStrict.lean#L15) | [L64704](Standalone/Katznelson.lean#L64704) |
| `Steps.band_passes` | theorem | [`Katznelson.PowerTest:31`](LeanPool-Palomar/Katznelson/PowerTest.lean#L31) | [L63809](Standalone/Katznelson.lean#L63809) |
| `Steps.Skew.impossible` | theorem | [`Katznelson.ShearMiss:15`](LeanPool-Palomar/Katznelson/ShearMiss.lean#L15) | [L64668](Standalone/Katznelson.lean#L64668) |
| `Steps.Skew.exact_class` | theorem | [`Katznelson.ShearClass:27`](LeanPool-Palomar/Katznelson/ShearClass.lean#L27) | [L64853](Standalone/Katznelson.lean#L64853) |
| `Steps.Skew.every_orbit` | theorem | [`Katznelson.ShearMinimal:37`](LeanPool-Palomar/Katznelson/ShearMinimal.lean#L37) | [L65051](Standalone/Katznelson.lean#L65051) |
| `Steps.Skew.binomial_torus` | theorem | [`Katznelson.ShearCalculations:24`](LeanPool-Palomar/Katznelson/ShearCalculations.lean#L24) | [L65091](Standalone/Katznelson.lean#L65091) |
| `Steps.Skew.jump_formula` | theorem | [`Katznelson.ShearDiff:37`](LeanPool-Palomar/Katznelson/ShearDiff.lean#L37) | [L64900](Standalone/Katznelson.lean#L64900) |
| `Steps.Skew.no_multiple` | theorem | [`Katznelson.ShearBox:12`](LeanPool-Palomar/Katznelson/ShearBox.lean#L12) | [L64993](Standalone/Katznelson.lean#L64993) |
| `Steps.square_top` | theorem | [`Katznelson.SquareTop:44`](LeanPool-Palomar/Katznelson/SquareTop.lean#L44) | [L63958](Standalone/Katznelson.lean#L63958) |
| `Steps.incomparable` | theorem | [`Katznelson.Incomparable:12`](LeanPool-Palomar/Katznelson/Incomparable.lean#L12) | [L64816](Standalone/Katznelson.lean#L64816) |

### Section 1.4: exact polynomial band and skew shift

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Steps.Bands.mem_iff` | theorem | [`Revision.XDKFraction:40`](LeanPool-Palomar/Revision/XDKFraction.lean#L40) | [L124385](Standalone/Katznelson.lean#L124385) |
| `Steps.Bands.measurable` | theorem | [`Revision.XDKMeasurable:19`](LeanPool-Palomar/Revision/XDKMeasurable.lean#L19) | [L154979](Standalone/Katznelson.lean#L154979) |
| `Steps.Bands.topological` | theorem | [`Revision.XDKTop:17`](LeanPool-Palomar/Revision/XDKTop.lean#L17) | [L155071](Standalone/Katznelson.lean#L155071) |
| `Steps.Skew.choose_step` | theorem | [`Revision.XDKExpand:12`](LeanPool-Palomar/Revision/XDKExpand.lean#L12) | [L123984](Standalone/Katznelson.lean#L123984) |
| `Steps.Skew.expand_power` | theorem | [`Revision.XDKExpand:20`](LeanPool-Palomar/Revision/XDKExpand.lean#L20) | [L123992](Standalone/Katznelson.lean#L123992) |
| `Steps.Skew.character` | theorem | [`Revision.XDKCharacter:12`](LeanPool-Palomar/Revision/XDKCharacter.lean#L12) | [L124029](Standalone/Katznelson.lean#L124029) |
| `Steps.Skew.misses_origin` | theorem | [`Revision.XDKCharacter:23`](LeanPool-Palomar/Revision/XDKCharacter.lean#L23) | [L124040](Standalone/Katznelson.lean#L124040) |
| `Steps.Skew.ergodic_failure` | theorem | [`Revision.XDKMeasure:31`](LeanPool-Palomar/Revision/XDKMeasure.lean#L31) | [L155033](Standalone/Katznelson.lean#L155033) |

### Admissible times and the floor example

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.Times.floor_linear` | theorem | [`Revision.XTTime:12`](LeanPool-Palomar/Revision/XTTime.lean#L12) | [L155778](Standalone/Katznelson.lean#L155778) |
| `Lifting.Times.product` | theorem | [`Revision.XTTime:16`](LeanPool-Palomar/Revision/XTTime.lean#L16) | [L155782](Standalone/Katznelson.lean#L155782) |
| `Lifting.Times.outer` | theorem | [`Revision.XTTime:19`](LeanPool-Palomar/Revision/XTTime.lean#L19) | [L155785](Standalone/Katznelson.lean#L155785) |
| `Lifting.Times.ordinary` | theorem | [`Revision.XTOrdinary:23`](LeanPool-Palomar/Revision/XTOrdinary.lean#L23) | [L112422](Standalone/Katznelson.lean#L112422) |
| `Lifting.Times.bad_gp` | theorem | [`Revision.XTBad:16`](LeanPool-Palomar/Revision/XTBad.lean#L16) | [L160009](Standalone/Katznelson.lean#L160009) |
| `Lifting.Times.bad_time` | theorem | [`Revision.XTBad:19`](LeanPool-Palomar/Revision/XTBad.lean#L19) | [L160012](Standalone/Katznelson.lean#L160012) |
| `Lifting.Times.misses` | theorem | [`Revision.XTBad:32`](LeanPool-Palomar/Revision/XTBad.lean#L32) | [L160025](Standalone/Katznelson.lean#L160025) |
| `Lifting.Times.excluded` | theorem | [`Revision.XTExcluded:15`](LeanPool-Palomar/Revision/XTExcluded.lean#L15) | [L160051](Standalone/Katznelson.lean#L160051) |

### Distal ranks and the test hierarchies

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Drive.first_class` | theorem | [`Revision.XTRank:17`](LeanPool-Palomar/Revision/XTRank.lean#L17) | [L160262](Standalone/Katznelson.lean#L160262) |
| `Drive.rank_pad` | theorem | [`Revision.XTRank:33`](LeanPool-Palomar/Revision/XTRank.lean#L33) | [L160278](Standalone/Katznelson.lean#L160278) |
| `Drive.down` | theorem | [`Revision.XTRank:41`](LeanPool-Palomar/Revision/XTRank.lean#L41) | [L160286](Standalone/Katznelson.lean#L160286) |
| `Drive.strict_D` | theorem | [`Revision.XTStrict:15`](LeanPool-Palomar/Revision/XTStrict.lean#L15) | [L160306](Standalone/Katznelson.lean#L160306) |
| `Drive.Distal` | def | [`Revision.Distal:13`](LeanPool-Palomar/Revision/Distal.lean#L13) | [L68023](Standalone/Katznelson.lean#L68023) |
| `Drive.RankLE` | def | [`Revision.Rank:29`](LeanPool-Palomar/Revision/Rank.lean#L29) | [L67381](Standalone/Katznelson.lean#L67381) |
| `Drive.ExactRank` | def | [`Revision.Rank:35`](LeanPool-Palomar/Revision/Rank.lean#L35) | [L67387](Standalone/Katznelson.lean#L67387) |
| `Paper.hierarchy` | theorem | [`Katznelson.Hierarchy:14`](LeanPool-Palomar/Katznelson/Hierarchy.lean#L14) | [L44651](Standalone/Katznelson.lean#L44651) |

### Geometric inputs and Remark 11.2

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `CentralShift.pivot_order` | theorem | [`Revision.XPGOrder:26`](LeanPool-Palomar/Revision/XPGOrder.lean#L26) | [L159014](Standalone/Katznelson.lean#L159014) |
| `Revised.Antipodes.remark11_2` | theorem | [`Revision.XOCover:15`](LeanPool-Palomar/Revision/XOCover.lean#L15) | [L158303](Standalone/Katznelson.lean#L158303) |
| `Revised.Antipodes.central` | theorem | [`Revision.XOCentral:19`](LeanPool-Palomar/Revision/XOCentral.lean#L19) | [L158344](Standalone/Katznelson.lean#L158344) |

### Earlier geometric variants still available

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Spacer.spacer` | theorem | [`Katznelson.Spacer:11`](LeanPool-Palomar/Katznelson/Spacer.lean#L11) | [L21504](Standalone/Katznelson.lean#L21504) |
| `Tower.Chain.unique` | theorem | [`Katznelson.UniqueTower:51`](LeanPool-Palomar/Katznelson/UniqueTower.lean#L51) | [L22999](Standalone/Katznelson.lean#L22999) |

### Previous Section 14: the specified open ball and the set of times

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Stack.Star.slot_flip` | theorem | [`Revision.XStarFlip:25`](LeanPool-Palomar/Revision/XStarFlip.lean#L25) | [L159816](Standalone/Katznelson.lean#L159816) |
| `Stack.Star.rest_fixed` | theorem | [`Revision.XStarFlip:37`](LeanPool-Palomar/Revision/XStarFlip.lean#L37) | [L159828](Standalone/Katznelson.lean#L159828) |
| `Stack.Star.negate` | theorem | [`Revision.XStarFlip:40`](LeanPool-Palomar/Revision/XStarFlip.lean#L40) | [L159831](Standalone/Katznelson.lean#L159831) |
| `Stack.Star.loaded_flip` | theorem | [`Revision.XStarFlip:48`](LeanPool-Palomar/Revision/XStarFlip.lean#L48) | [L159839](Standalone/Katznelson.lean#L159839) |
| `Stack.Star.sup_test` | theorem | [`Revision.XStarWindow:23`](LeanPool-Palomar/Revision/XStarWindow.lean#L23) | [L159868](Standalone/Katznelson.lean#L159868) |
| `Stack.Star.captures` | theorem | [`Revision.XStarWindow:35`](LeanPool-Palomar/Revision/XStarWindow.lean#L35) | [L159880](Standalone/Katznelson.lean#L159880) |
| `Stack.Star.ball_open` | theorem | [`Revision.XStarEquation:18`](LeanPool-Palomar/Revision/XStarEquation.lean#L18) | [L159935](Standalone/Katznelson.lean#L159935) |
| `Stack.Star.no_hit` | theorem | [`Revision.XStarEquation:24`](LeanPool-Palomar/Revision/XStarEquation.lean#L24) | [L159941](Standalone/Katznelson.lean#L159941) |

### Measurable towers, returns and exact height

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.Process` | structure | [`Revision.UProcess:16`](LeanPool-Palomar/Revision/UProcess.lean#L16) | [L76871](Standalone/Katznelson.lean#L76871) |
| `Lifting.Process.Pos` | def | [`Revision.UProcess:31`](LeanPool-Palomar/Revision/UProcess.lean#L31) | [L76886](Standalone/Katznelson.lean#L76886) |
| `Lifting.Process.Part` | def | [`Revision.UProcess:34`](LeanPool-Palomar/Revision/UProcess.lean#L34) | [L76889](Standalone/Katznelson.lean#L76889) |
| `Lifting.Process.Ergodic` | def | [`Revision.UProcess:32`](LeanPool-Palomar/Revision/UProcess.lean#L32) | [L76887](Standalone/Katznelson.lean#L76887) |
| `Lifting.Mixture` | def | [`Revision.XI2Measure:14`](LeanPool-Palomar/Revision/XI2Measure.lean#L14) | [L100466](Standalone/Katznelson.lean#L100466) |
| `Lifting.Mixture.components` | theorem | [`Revision.XI2Measure:21`](LeanPool-Palomar/Revision/XI2Measure.lean#L21) | [L100473](Standalone/Katznelson.lean#L100473) |
| `Lifting.FiniteRank` | def | [`Revision.XI2Tower:34`](LeanPool-Palomar/Revision/XI2Tower.lean#L34) | [L104373](Standalone/Katznelson.lean#L104373) |
| `Lifting.JoinedTower` | inductive | [`Revision.XI2Tower:18`](LeanPool-Palomar/Revision/XI2Tower.lean#L18) | [L104357](Standalone/Katznelson.lean#L104357) |
| `Lifting.joined_of_distal` | theorem | [`Revision.XIJTop:16`](LeanPool-Palomar/Revision/XIJTop.lean#L16) | [L156519](Standalone/Katznelson.lean#L156519) |
| `Lifting.CompactHeight` | def | [`Revision.XRHeight:14`](LeanPool-Palomar/Revision/XRHeight.lean#L14) | [L104314](Standalone/Katznelson.lean#L104314) |
| `Lifting.compact_height_iff` | theorem | [`Revision.XRHeight:19`](LeanPool-Palomar/Revision/XRHeight.lean#L19) | [L104319](Standalone/Katznelson.lean#L104319) |
| `Lifting.AdmissibleReturns` | def | [`Revision.UHeight:28`](LeanPool-Palomar/Revision/UHeight.lean#L28) | [L84521](Standalone/Katznelson.lean#L84521) |
| `Lifting.OpenReturns` | def | [`Revision.JTransfer:15`](LeanPool-Palomar/Revision/JTransfer.lean#L15) | [L90727](Standalone/Katznelson.lean#L90727) |

### Pointwise returns at every point

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `ZeroCase.LinearPointwise` | def | [`Revision.Pointwise:16`](LeanPool-Palomar/Revision/Pointwise.lean#L16) | [L85145](Standalone/Katznelson.lean#L85145) |
| `ZeroCase.JointPointwise` | def | [`Revision.XCTracks:13`](LeanPool-Palomar/Revision/XCTracks.lean#L13) | [L104435](Standalone/Katznelson.lean#L104435) |

### Generalized-polynomial tests and Definition 16.1

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Expressions.Printed.integer_iff` | theorem | [`Revision.XHEqual:36`](LeanPool-Palomar/Revision/XHEqual.lean#L36) | [L155976](Standalone/Katznelson.lean#L155976) |
| `Expressions.Printed.real_iff` | theorem | [`Revision.XHEqual:42`](LeanPool-Palomar/Revision/XHEqual.lean#L42) | [L155982](Standalone/Katznelson.lean#L155982) |
| `Expressions.Printed.phase_iff` | theorem | [`Revision.XHFilter:32`](LeanPool-Palomar/Revision/XHFilter.lean#L32) | [L156024](Standalone/Katznelson.lean#L156024) |
| `Expressions.Printed.phase_nil` | theorem | [`Revision.XHNil:17`](LeanPool-Palomar/Revision/XHNil.lean#L17) | [L156288](Standalone/Katznelson.lean#L156288) |
| `Expressions.Printed.divisible` | theorem | [`Revision.XHFilter:21`](LeanPool-Palomar/Revision/XHFilter.lean#L21) | [L156013](Standalone/Katznelson.lean#L156013) |
| `Expressions.Printed.PrintedGood` | def | [`Revision.XHGood:17`](LeanPool-Palomar/Revision/XHGood.lean#L17) | [L156050](Standalone/Katznelson.lean#L156050) |
| `Expressions.Printed.printed_iff` | theorem | [`Revision.XHGood:23`](LeanPool-Palomar/Revision/XHGood.lean#L23) | [L156056](Standalone/Katznelson.lean#L156056) |
| `Expressions.Printed.two` | theorem | [`Revision.XHMatrix:17`](LeanPool-Palomar/Revision/XHMatrix.lean#L17) | [L156229](Standalone/Katznelson.lean#L156229) |
| `Expressions.Printed.three` | theorem | [`Revision.XHMatrix:28`](LeanPool-Palomar/Revision/XHMatrix.lean#L28) | [L156240](Standalone/Katznelson.lean#L156240) |
| `Expressions.Printed.round_column` | theorem | [`Revision.XHMatrix:49`](LeanPool-Palomar/Revision/XHMatrix.lean#L49) | [L156261](Standalone/Katznelson.lean#L156261) |
| `Expressions.Printed.equation16_1` | theorem | [`Revision.XHLaw:16`](LeanPool-Palomar/Revision/XHLaw.lean#L16) | [L156137](Standalone/Katznelson.lean#L156137) |

### Section 16: the lifting argument

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Expressions.Jets.equation16_6` | theorem | [`Revision.UARing:29`](LeanPool-Palomar/Revision/UARing.lean#L29) | [L77374](Standalone/Katznelson.lean#L77374) |
| `Lifting.RegisterAction.Stability.equation16_5` | theorem | [`Revision.UNMat:67`](LeanPool-Palomar/Revision/UNMat.lean#L67) | [L81102](Standalone/Katznelson.lean#L81102) |
| `Lifting.RegisterAction.Cocycle.equation16_8` | theorem | [`Revision.UChoice:27`](LeanPool-Palomar/Revision/UChoice.lean#L27) | [L83080](Standalone/Katznelson.lean#L83080) |
| `Lifting.JointPowers.cyclic` | theorem | [`Revision.XLCyclic:20`](LeanPool-Palomar/Revision/XLCyclic.lean#L20) | [L157752](Standalone/Katznelson.lean#L157752) |

### Section 16: simultaneous phase tests and closedness

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Expressions.Printed.simultaneous_tests` | theorem | [`Revision.XHMany:17`](LeanPool-Palomar/Revision/XHMany.lean#L17) | [L156193](Standalone/Katznelson.lean#L156193) |
| `Expressions.Printed.closed_good` | theorem | [`Revision.XHMany:29`](LeanPool-Palomar/Revision/XHMany.lean#L29) | [L156205](Standalone/Katznelson.lean#L156205) |

### Previous Section 19: the uniform estimates

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `ZeroCase.Window.Estimates` | def | [`Revision.XDWStatement:19`](LeanPool-Palomar/Revision/XDWStatement.lean#L19) | [L155383](Standalone/Katznelson.lean#L155383) |
| `ZeroCase.Window.equations` | theorem | [`Revision.XDWStatement:28`](LeanPool-Palomar/Revision/XDWStatement.lean#L28) | [L155392](Standalone/Katznelson.lean#L155392) |
| `ZeroCase.Window.uniform` | theorem | [`Revision.XDWBounds:29`](LeanPool-Palomar/Revision/XDWBounds.lean#L29) | [L155334](Standalone/Katznelson.lean#L155334) |
| `ZeroCase.Window.first` | theorem | [`Revision.XDWBounds:15`](LeanPool-Palomar/Revision/XDWBounds.lean#L15) | [L155320](Standalone/Katznelson.lean#L155320) |
| `ZeroCase.Window.last` | theorem | [`Revision.XDWBounds:21`](LeanPool-Palomar/Revision/XDWBounds.lean#L21) | [L155326](Standalone/Katznelson.lean#L155326) |
| `ZeroCase.Window.exact_set` | theorem | [`Revision.XDWBounds:42`](LeanPool-Palomar/Revision/XDWBounds.lean#L42) | [L155347](Standalone/Katznelson.lean#L155347) |
| `ZeroCase.Window.rotation` | theorem | [`Revision.XDWTests:21`](LeanPool-Palomar/Revision/XDWTests.lean#L21) | [L155280](Standalone/Katznelson.lean#L155280) |
| `ZeroCase.Window.nil` | theorem | [`Revision.XDWTests:29`](LeanPool-Palomar/Revision/XDWTests.lean#L29) | [L155288](Standalone/Katznelson.lean#L155288) |

### Section 21: uniform limits, offsets and phases

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.Averaging.Walsh.uniform` | theorem | [`Revision.AWUniform:40`](LeanPool-Palomar/Revision/AWUniform.lean#L40) | [L95815](Standalone/Katznelson.lean#L95815) |
| `Lifting.Averaging.Joint.limit_of_generated` | theorem | [`Revision.XSJoin:43`](LeanPool-Palomar/Revision/XSJoin.lean#L43) | [L158665](Standalone/Katznelson.lean#L158665) |
| `Lifting.Averaging.Windows.trivial_phase` | theorem | [`Revision.XSPhase:29`](LeanPool-Palomar/Revision/XSPhase.lean#L29) | [L159697](Standalone/Katznelson.lean#L159697) |
| `Lifting.Averaging.Windows.complex_turn` | theorem | [`Revision.XSPhase:17`](LeanPool-Palomar/Revision/XSPhase.lean#L17) | [L159685](Standalone/Katznelson.lean#L159685) |
| `Lifting.Averaging.deviation_max` | theorem | [`Revision.XSDelta:22`](LeanPool-Palomar/Revision/XSDelta.lean#L22) | [L155221](Standalone/Katznelson.lean#L155221) |
| `Lifting.Averaging.deviation_add` | theorem | [`Revision.XSDelta:38`](LeanPool-Palomar/Revision/XSDelta.lean#L38) | [L155237](Standalone/Katznelson.lean#L155237) |
| `Lifting.Averaging.returns_exact` | theorem | [`Revision.XSDelta:45`](LeanPool-Palomar/Revision/XSDelta.lean#L45) | [L155244](Standalone/Katznelson.lean#L155244) |
| `Lifting.Averaging.Joining.equation21_4` | theorem | [`Revision.AJLinks:21`](LeanPool-Palomar/Revision/AJLinks.lean#L21) | [L96612](Standalone/Katznelson.lean#L96612) |
| `Lifting.Averaging.Positive.ordinary_positive` | theorem | [`Revision.XSScalar:22`](LeanPool-Palomar/Revision/XSScalar.lean#L22) | [L159735](Standalone/Katznelson.lean#L159735) |

### Section 21: the two generators and complex invariant projection

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.Averaging.Plane.of_pair` | def | [`Revision.XOPlane:29`](LeanPool-Palomar/Revision/XOPlane.lean#L29) | [L158742](Standalone/Katznelson.lean#L158742) |
| `Lifting.Averaging.Plane.of_pair_axes` | theorem | [`Revision.XOPlane:42`](LeanPool-Palomar/Revision/XOPlane.lean#L42) | [L158755](Standalone/Katznelson.lean#L158755) |
| `Lifting.Averaging.Joint.step_homogeneous` | theorem | [`Revision.XOJoint:19`](LeanPool-Palomar/Revision/XOJoint.lean#L19) | [L158691](Standalone/Katznelson.lean#L158691) |
| `Lifting.Averaging.Plane.fixed_iff` | theorem | [`Revision.XOProjection:14`](LeanPool-Palomar/Revision/XOProjection.lean#L14) | [L158776](Standalone/Katznelson.lean#L158776) |
| `Lifting.Averaging.Plane.projected` | theorem | [`Revision.XOProjection:31`](LeanPool-Palomar/Revision/XOProjection.lean#L31) | [L158793](Standalone/Katznelson.lean#L158793) |
| `Lifting.Averaging.windows` | theorem | [`Revision.ASpecific:20`](LeanPool-Palomar/Revision/ASpecific.lean#L20) | [L97725](Standalone/Katznelson.lean#L97725) |
| `Lifting.Averaging.inside` | theorem | [`Revision.ASpecific:44`](LeanPool-Palomar/Revision/ASpecific.lean#L44) | [L97749](Standalone/Katznelson.lean#L97749) |

### Section 21: simultaneous roots and translated example

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.Averaging.Positive.jointly_intersective` | theorem | [`Revision.YBJoint:17`](LeanPool-Palomar/Revision/YBJoint.lean#L17) | [L121671](Standalone/Katznelson.lean#L121671) |
| `Lifting.Averaging.Positive.joint_iff` | theorem | [`Revision.YBJoint:22`](LeanPool-Palomar/Revision/YBJoint.lean#L22) | [L121676](Standalone/Katznelson.lean#L121676) |
| `Lifting.Averaging.Positive.translatedPair_roots` | theorem | [`Revision.XSShift:20`](LeanPool-Palomar/Revision/XSShift.lean#L20) | [L159776](Standalone/Katznelson.lean#L159776) |
| `Lifting.Averaging.Positive.translatedPair_passes` | theorem | [`Revision.XSShift:24`](LeanPool-Palomar/Revision/XSShift.lean#L24) | [L159780](Standalone/Katznelson.lean#L159780) |

### Section 21: compression and normalization of the weights

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.Averaging.Weight.as_sum` | theorem | [`Revision.XSCoefficients:41`](LeanPool-Palomar/Revision/XSCoefficients.lean#L41) | [L159504](Standalone/Katznelson.lean#L159504) |
| `Lifting.Averaging.Weight.sum_coeff` | theorem | [`Revision.XSCoefficients:38`](LeanPool-Palomar/Revision/XSCoefficients.lean#L38) | [L159501](Standalone/Katznelson.lean#L159501) |
| `Lifting.Averaging.Weight.nonneg` | theorem | [`Revision.XSCoefficients:30`](LeanPool-Palomar/Revision/XSCoefficients.lean#L30) | [L159493](Standalone/Katznelson.lean#L159493) |
| `Lifting.Averaging.Weight.supported` | theorem | [`Revision.XSCoefficients:25`](LeanPool-Palomar/Revision/XSCoefficients.lean#L25) | [L159488](Standalone/Katznelson.lean#L159488) |
| `Lifting.Averaging.Weight.outside` | theorem | [`Revision.XSCoefficients:33`](LeanPool-Palomar/Revision/XSCoefficients.lean#L33) | [L159496](Standalone/Katznelson.lean#L159496) |
| `Lifting.Averaging.Weight.Ordinary.display` | theorem | [`Revision.XSNormalized:17`](LeanPool-Palomar/Revision/XSNormalized.lean#L17) | [L159561](Standalone/Katznelson.lean#L159561) |

### Polynomial tools for Section 21

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.Averaging.FinitePattern.strong` | theorem | [`Revision.YDTower:16`](LeanPool-Palomar/Revision/YDTower.lean#L16) | [L109444](Standalone/Katznelson.lean#L109444) |
| `Layers.tower_return` | theorem | [`Revision.XVTower:24`](LeanPool-Palomar/Revision/XVTower.lean#L24) | [L121629](Standalone/Katznelson.lean#L121629) |

### Additional finite rotation forms

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `FiniteRotation.finite_rotations` | theorem | [`Katznelson.FiniteInput:29`](LeanPool-Palomar/Katznelson/FiniteInput.lean#L29) | [L8238](Standalone/Katznelson.lean#L8238) |
| `Paper.rotations_complex` | theorem | [`Katznelson.SpherePair:41`](LeanPool-Palomar/Katznelson/SpherePair.lean#L41) | [L44083](Standalone/Katznelson.lean#L44083) |

### Worked examples and supporting statements

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Examples.single_distance` | theorem | [`Katznelson.ExampleFinite:10`](LeanPool-Palomar/Katznelson/ExampleFinite.lean#L10) | [L43213](Standalone/Katznelson.lean#L43213) |
| `Examples.three_distances` | theorem | [`Katznelson.ExampleFinite:23`](LeanPool-Palomar/Katznelson/ExampleFinite.lean#L23) | [L43226](Standalone/Katznelson.lean#L43226) |
| `Reading.odd_profile` | theorem | [`Katznelson.ReadOdd:53`](LeanPool-Palomar/Katznelson/ReadOdd.lean#L53) | [L30191](Standalone/Katznelson.lean#L30191) |
| `Examples.printed_eight` | theorem | [`Katznelson.ExampleIndices:21`](LeanPool-Palomar/Katznelson/ExampleIndices.lean#L21) | [L43114](Standalone/Katznelson.lean#L43114) |
| `Examples.seconds` | theorem | [`Katznelson.ExamplePairs:12`](LeanPool-Palomar/Katznelson/ExamplePairs.lean#L12) | [L43144](Standalone/Katznelson.lean#L43144) |
| `Examples.thirds` | theorem | [`Katznelson.ExamplePairs:22`](LeanPool-Palomar/Katznelson/ExamplePairs.lean#L22) | [L43154](Standalone/Katznelson.lean#L43154) |
| `Examples.finite_words` | theorem | [`Katznelson.ExampleTable:12`](LeanPool-Palomar/Katznelson/ExampleTable.lean#L12) | [L42890](Standalone/Katznelson.lean#L42890) |
| `Examples.limit_words` | theorem | [`Katznelson.ExampleTable:26`](LeanPool-Palomar/Katznelson/ExampleTable.lean#L26) | [L42904](Standalone/Katznelson.lean#L42904) |
| `Examples.all_words` | theorem | [`Katznelson.ExampleTable:38`](LeanPool-Palomar/Katznelson/ExampleTable.lean#L38) | [L42916](Standalone/Katznelson.lean#L42916) |
| `Examples.table_counts` | theorem | [`Katznelson.ExampleTable:45`](LeanPool-Palomar/Katznelson/ExampleTable.lean#L45) | [L42923](Standalone/Katznelson.lean#L42923) |
| `Examples.lexicographic` | theorem | [`Katznelson.ExampleLex:37`](LeanPool-Palomar/Katznelson/ExampleLex.lean#L37) | [L42985](Standalone/Katznelson.lean#L42985) |
| `Examples.four_batch` | theorem | [`Katznelson.ExampleFour:22`](LeanPool-Palomar/Katznelson/ExampleFour.lean#L22) | [L43185](Standalone/Katznelson.lean#L43185) |
| `Examples.fourth` | theorem | [`Katznelson.ExampleIndices:26`](LeanPool-Palomar/Katznelson/ExampleIndices.lean#L26) | [L43119](Standalone/Katznelson.lean#L43119) |
| `Examples.separating_sets` | theorem | [`Katznelson.ExampleSets:25`](LeanPool-Palomar/Katznelson/ExampleSets.lean#L25) | [L43256](Standalone/Katznelson.lean#L43256) |
| `Examples.actual_four` | theorem | [`Katznelson.PrintedFour:15`](LeanPool-Palomar/Katznelson/PrintedFour.lean#L15) | [L44014](Standalone/Katznelson.lean#L44014) |
| `Examples.proper_size` | theorem | [`Katznelson.PrintedSets:34`](LeanPool-Palomar/Katznelson/PrintedSets.lean#L34) | [L43931](Standalone/Katznelson.lean#L43931) |
| `Examples.exact_prescription` | theorem | [`Katznelson.PrintedSets:22`](LeanPool-Palomar/Katznelson/PrintedSets.lean#L22) | [L43919](Standalone/Katznelson.lean#L43919) |
| `Paper.hierarchy` | theorem | [`Katznelson.Hierarchy:14`](LeanPool-Palomar/Katznelson/Hierarchy.lean#L14) | [L44651](Standalone/Katznelson.lean#L44651) |
| `Rotations.bohr_iff` | theorem | [`Katznelson.RotationTest:51`](LeanPool-Palomar/Katznelson/RotationTest.lean#L51) | [L44634](Standalone/Katznelson.lean#L44634) |
| `Paper.equicontinuous_iff` | theorem | [`Katznelson.Equicontinuity:45`](LeanPool-Palomar/Katznelson/Equicontinuity.lean#L45) | [L44835](Standalone/Katznelson.lean#L44835) |
| `Paper.second_difference` | theorem | [`Katznelson.SecondDifference:36`](LeanPool-Palomar/Katznelson/SecondDifference.lean#L36) | [L44773](Standalone/Katznelson.lean#L44773) |
| `Paper.top_bohr` | theorem | [`Katznelson.CoverTest:40`](LeanPool-Palomar/Katznelson/CoverTest.lean#L40) | [L44896](Standalone/Katznelson.lean#L44896) |
| `Paper.complement_test` | theorem | [`Katznelson.Complements:15`](LeanPool-Palomar/Katznelson/Complements.lean#L15) | [L44915](Standalone/Katznelson.lean#L44915) |
| `Paper.minimal_iff` | theorem | [`Katznelson.Generator:43`](LeanPool-Palomar/Katznelson/Generator.lean#L43) | [L43582](Standalone/Katznelson.lean#L43582) |
| `Paper.returns_iff` | theorem | [`Katznelson.Generator:54`](LeanPool-Palomar/Katznelson/Generator.lean#L54) | [L43593](Standalone/Katznelson.lean#L43593) |
| `Paper.invariant_iff` | theorem | [`Katznelson.Generator:66`](LeanPool-Palomar/Katznelson/Generator.lean#L66) | [L43605](Standalone/Katznelson.lean#L43605) |
| `Paper.ergodic_iff` | theorem | [`Katznelson.Generator:72`](LeanPool-Palomar/Katznelson/Generator.lean#L72) | [L43611](Standalone/Katznelson.lean#L43611) |
| `Paper.identifies` | theorem | [`Katznelson.Generator:91`](LeanPool-Palomar/Katznelson/Generator.lean#L91) | [L43630](Standalone/Katznelson.lean#L43630) |
| `Paper.interpolation_example` | theorem | [`Katznelson.Interpolate:52`](LeanPool-Palomar/Katznelson/Interpolate.lean#L52) | [L45116](Standalone/Katznelson.lean#L45116) |
| `Paper.frontier_index` | theorem | [`Katznelson.Illustrations:13`](LeanPool-Palomar/Katznelson/Illustrations.lean#L13) | [L45158](Standalone/Katznelson.lean#L45158) |
| `Paper.probe_number` | theorem | [`Katznelson.Illustrations:22`](LeanPool-Palomar/Katznelson/Illustrations.lean#L22) | [L45167](Standalone/Katznelson.lean#L45167) |
| `Paper.symmetric_bound` | theorem | [`Katznelson.Illustrations:34`](LeanPool-Palomar/Katznelson/Illustrations.lean#L34) | [L45179](Standalone/Katznelson.lean#L45179) |

## Earlier formulations

These declarations are retained for comparison and downstream use. The headings in this subsection use the **95-page** paper. In particular, the previous Theorems B–D do not include the cover bounds. For those use the current interfaces above.

### Theorem B (23 December numbering)

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Revised.paperB` | theorem | [`Revision.PaperRank:25`](LeanPool-Palomar/Revision/PaperRank.lean#L25) | [L122337](Standalone/Katznelson.lean#L122337) |
| `Revised.RankObstruction` | def | [`Revision.PaperRank:16`](LeanPool-Palomar/Revision/PaperRank.lean#L16) | [L122328](Standalone/Katznelson.lean#L122328) |
| `Lifting.fullB` | theorem | [`Revision.XRTheoremB:18`](LeanPool-Palomar/Revision/XRTheoremB.lean#L18) | [L122299](Standalone/Katznelson.lean#L122299) |
| `Stack.Star.equation14_1` | theorem | [`Revision.XStarEquation:36`](LeanPool-Palomar/Revision/XStarEquation.lean#L36) | [L159953](Standalone/Katznelson.lean#L159953) |

### Theorem C (23 December numbering)

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Revised.paperC` | theorem | [`Revision.PaperDistal:18`](LeanPool-Palomar/Revision/PaperDistal.lean#L18) | [L122268](Standalone/Katznelson.lean#L122268) |
| `Lifting.fullC` | theorem | [`Revision.XCTheoremC:29`](LeanPool-Palomar/Revision/XCTheoremC.lean#L29) | [L121709](Standalone/Katznelson.lean#L121709) |
| `ZeroCase.Sections.StrictObstruction` | def | [`Revision.XUWitness:19`](LeanPool-Palomar/Revision/XUWitness.lean#L19) | [L122235](Standalone/Katznelson.lean#L122235) |
| `ZeroCase.Sections.product` | theorem | [`Revision.XUMix:20`](LeanPool-Palomar/Revision/XUMix.lean#L20) | [L122199](Standalone/Katznelson.lean#L122199) |
| `ZeroCase.Sections.square` | theorem | [`Revision.XUMix:32`](LeanPool-Palomar/Revision/XUMix.lean#L32) | [L122211](Standalone/Katznelson.lean#L122211) |
| `ZeroCase.Window.same_witness` | theorem | [`Revision.XDWStatement:33`](LeanPool-Palomar/Revision/XDWStatement.lean#L33) | [L155397](Standalone/Katznelson.lean#L155397) |
| `Lifting.Averaging.Positive.joint_iff` | theorem | [`Revision.YBJoint:22`](LeanPool-Palomar/Revision/YBJoint.lean#L22) | [L121676](Standalone/Katznelson.lean#L121676) |

### Theorem D (23 December numbering)

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Revised.theoremD` | theorem | [`Revision.Boundaries:13`](LeanPool-Palomar/Revision/Boundaries.lean#L13) | [L90805](Standalone/Katznelson.lean#L90805) |
| `theoremB` | theorem | [`Katznelson.TheoremB:12`](LeanPool-Palomar/Katznelson/TheoremB.lean#L12) | [L42806](Standalone/Katznelson.lean#L42806) |
| `Submission.boundaries` | theorem | [`Palomar.Solution:21`](LeanPool-Palomar/Palomar/Solution.lean#L21) | [L174689](Standalone/Katznelson.lean#L174689) |
| `Routing.Layout.necessary` | theorem | [`Katznelson.RouteRead:29`](LeanPool-Palomar/Katznelson/RouteRead.lean#L29) | [L39881](Standalone/Katznelson.lean#L39881) |
| `Refresh.moments` | theorem | [`Katznelson.ListMoment:31`](LeanPool-Palomar/Katznelson/ListMoment.lean#L31) | [L42784](Standalone/Katznelson.lean#L42784) |
| `Paper.prescription` | theorem | [`Katznelson.Literal:72`](LeanPool-Palomar/Katznelson/Literal.lean#L72) | [L43705](Standalone/Katznelson.lean#L43705) |

### Lemma 22.1 (23 December numbering)

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Archive.cross` | theorem | [`Katznelson.Cross:73`](LeanPool-Palomar/Katznelson/Cross.lean#L73) | [L2504](Standalone/Katznelson.lean#L2504) |

### Proposition 22.2 (23 December numbering)

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `force` | theorem | [`Katznelson.Rectangles:116`](LeanPool-Palomar/Katznelson/Rectangles.lean#L116) | [L2422](Standalone/Katznelson.lean#L2422) |
| `force_cardinal` | theorem | [`Katznelson.Force:40`](LeanPool-Palomar/Katznelson/Force.lean#L40) | [L2565](Standalone/Katznelson.lean#L2565) |
| `Paper.forced_support` | theorem | [`Katznelson.Support:17`](LeanPool-Palomar/Katznelson/Support.lean#L17) | [L43781](Standalone/Katznelson.lean#L43781) |

### Lemma 24.1 (23 December numbering)

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Carry.carry_test` | theorem | [`Katznelson.CarryRoute:106`](LeanPool-Palomar/Katznelson/CarryRoute.lean#L106) | [L29288](Standalone/Katznelson.lean#L29288) |
| `Carry.low` | def | [`Katznelson.CarryPlaces:39`](LeanPool-Palomar/Katznelson/CarryPlaces.lean#L39) | [L29343](Standalone/Katznelson.lean#L29343) |
| `Carry.high` | def | [`Katznelson.CarryPlaces:26`](LeanPool-Palomar/Katznelson/CarryPlaces.lean#L26) | [L29330](Standalone/Katznelson.lean#L29330) |
| `Carry.quiet_extra` | theorem | [`Katznelson.CarryDials:54`](LeanPool-Palomar/Katznelson/CarryDials.lean#L54) | [L28946](Standalone/Katznelson.lean#L28946) |
| `Routing.signed_record` | theorem | [`Katznelson.SignedTags:27`](LeanPool-Palomar/Katznelson/SignedTags.lean#L27) | [L44392](Standalone/Katznelson.lean#L44392) |
| `Routing.separated_records` | theorem | [`Katznelson.SignedTags:34`](LeanPool-Palomar/Katznelson/SignedTags.lean#L34) | [L44399](Standalone/Katznelson.lean#L44399) |
| `Routing.absolute_records` | theorem | [`Katznelson.SignedTags:46`](LeanPool-Palomar/Katznelson/SignedTags.lean#L46) | [L44411](Standalone/Katznelson.lean#L44411) |

### Lemma 25.1 (23 December numbering)

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Routing.color_lemma` | theorem | [`Katznelson.RouteColor:19`](LeanPool-Palomar/Katznelson/RouteColor.lean#L19) | [L39195](Standalone/Katznelson.lean#L39195) |
| `Routing.encodes` | theorem | [`Katznelson.RouteColor:32`](LeanPool-Palomar/Katznelson/RouteColor.lean#L32) | [L39208](Standalone/Katznelson.lean#L39208) |
| `Palette.Canvas.single` | theorem | [`Katznelson.GateRule:15`](LeanPool-Palomar/Katznelson/GateRule.lean#L15) | [L31094](Standalone/Katznelson.lean#L31094) |
| `Palette.Canvas.proper` | theorem | [`Katznelson.GateRule:35`](LeanPool-Palomar/Katznelson/GateRule.lean#L35) | [L31114](Standalone/Katznelson.lean#L31114) |

### Lemma 27.1 (23 December numbering)

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Routing.Layout.read_limit` | theorem | [`Katznelson.RouteRead:21`](LeanPool-Palomar/Katznelson/RouteRead.lean#L21) | [L39873](Standalone/Katznelson.lean#L39873) |
| `Reading.Reader.read_limit` | theorem | [`Katznelson.ReadEstimate:71`](LeanPool-Palomar/Katznelson/ReadEstimate.lean#L71) | [L29548](Standalone/Katznelson.lean#L29548) |
| `Routing.Layout.scan` | def | [`Katznelson.RouteWash:47`](LeanPool-Palomar/Katznelson/RouteWash.lean#L47) | [L39495](Standalone/Katznelson.lean#L39495) |
| `Routing.Layout.counts` | def | [`Katznelson.RouteCounts:19`](LeanPool-Palomar/Katznelson/RouteCounts.lean#L19) | [L39771](Standalone/Katznelson.lean#L39771) |

### Corollary 28.1 (23 December numbering)

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Revised.corollary28` | theorem | [`Revision.Boundaries:26`](LeanPool-Palomar/Revision/Boundaries.lean#L26) | [L90818](Standalone/Katznelson.lean#L90818) |
| `finite_step` | theorem | [`Katznelson.TheoremB:21`](LeanPool-Palomar/Katznelson/TheoremB.lean#L21) | [L42815](Standalone/Katznelson.lean#L42815) |
| `countable_step` | theorem | [`Katznelson.TheoremB:27`](LeanPool-Palomar/Katznelson/TheoremB.lean#L27) | [L42821](Standalone/Katznelson.lean#L42821) |
| `cantor_step` | theorem | [`Katznelson.TheoremB:34`](LeanPool-Palomar/Katznelson/TheoremB.lean#L34) | [L42828](Standalone/Katznelson.lean#L42828) |
| `Examples.printed_finite` | theorem | [`Katznelson.PrintedSteps:10`](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L10) | [L43951](Standalone/Katznelson.lean#L43951) |
| `Examples.printed_limit` | theorem | [`Katznelson.PrintedSteps:24`](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L24) | [L43965](Standalone/Katznelson.lean#L43965) |
| `Examples.printed_all` | theorem | [`Katznelson.PrintedSteps:40`](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L40) | [L43981](Standalone/Katznelson.lean#L43981) |

<a id="numbered-displays"></a>

## Guide to the numbered displays

Use these links to follow a formula through the proof. A **statement** gives the indicated result, possibly bundled with other conclusions. A **definition** specifies notation or the object being constructed. A **proof step** locates the argument. A **different route** indicates a change of construction, estimate, or normalization: the target is proved but the displayed intermediate formula is not being claimed as a separate Lean theorem. The labels refer to the paper, not the numbering in earlier versions of the source.

| Display | Role | Where to look | What to check |
|---|---|---|---|
| (1.1) | Definition | [`NilReturns`](LeanPool-Palomar/Katznelson/NilGeometry.lean#L16) | The return time is tested at the specified point, not just somewhere in the open set. |
| (1.2) | Statement | [`Steps.nil_chain`](LeanPool-Palomar/Katznelson/OneStep.lean#L47) | The class for one step is Bohr recurrence. Every next inclusion is strict. |
| (1.3) | Statement | [`Paper.hierarchy`](LeanPool-Palomar/Katznelson/Hierarchy.lean#L14) | The intersection over all finite bounds equals the class for finitely many ergodic measures. The countable bound and the unrestricted test give two further strict inclusions. |
| (5.1) | Statement | [`Flag.catalogue`](LeanPool-Palomar/Katznelson/Catalogue.lean#L41) | The inclusion goes from the new test to the original one. Each item occurs arbitrarily late. |
| (5.2) | Proof step | [`affine_model`](LeanPool-Palomar/Katznelson/Model.lean#L12)<br>[`refinement`](LeanPool-Palomar/Katznelson/Refinement.lean#L19) | After passing to a power, retain the automorphism of the covering group in the formula for the lifted map. |
| (6.1)–(6.2) | Statement | [`CentralShift.printed6_1`](LeanPool-Palomar/Revision/XPGRotations.lean#L19) | There is one open set of shifts, with a bound on the supremum, meeting all the real subspaces of the specified codimension. |
| (6.3)–(6.6) | Statement | [`CentralShift.printed6_2`](LeanPool-Palomar/Revision/XPGPeriodic.lean#L16) | A common period, finite set and periodic word serve the entire parameter space. |
| (8.1) | Proof step | [`Stage`](LeanPool-Palomar/Katznelson/Stage.lean#L53)<br>[`stage_exists`](LeanPool-Palomar/Katznelson/Stage.lean#L63)<br>[`smooth_shift`](LeanPool-Palomar/Katznelson/SmoothShift.lean#L13) | The bound in Stage holds for every legal move. The tolerance is chosen with slack before smoothing. |
| (9.1)–(9.2) | Different route | [`F`](LeanPool-Palomar/Katznelson/TableCells.lean#L21)<br>[`close_sum`](LeanPool-Palomar/Katznelson/TableCells.lean#L34) | The finite table uses bounded entries. Summing the row estimate gives a bound linear in the number of rows, without the logarithmic loss. |
| (9.3) | Statement | [`FiniteRotation.Table.heights_near`](LeanPool-Palomar/Katznelson/HeightsNear.lean#L14) | Both endpoints must lie in the indicated region. |
| (10.1)–(10.2) | Different route | [`film_raw_ok`](LeanPool-Palomar/Katznelson/FilmRead.lean#L19)<br>[`play_layers`](LeanPool-Palomar/Katznelson/Stage.lean#L21) | The construction controls the raw vector at an active level and assembles the simultaneous bounds in a family of layers. |
| (11.1) | Different route | [`CentralShift.lemma17_1`](LeanPool-Palomar/Revision/Reversal.lean#L29)<br>[`CentralShift.lemma11_1`](LeanPool-Palomar/Revision/Reversal.lean#L40) | Apply the approximate rotation at the quarter turn, followed by the map to the two-sphere. The formal argument does not need the displayed numerical error formula. |
| (12.1)–(12.2) | Different route | [`increment`](LeanPool-Palomar/Revision/Tail.lean#L18)<br>[`tail`](LeanPool-Palomar/Revision/Tail.lean#L29)<br>[`near`](LeanPool-Palomar/Revision/Limit.lean#L29) | The error between stages is budgeted as a difference of successive tolerances, so the finite sum telescopes before taking the limit. |
| (12.3) | Different route | [`observation`](LeanPool-Palomar/Revision/Observation.lean#L19)<br>[`open_reversal`](LeanPool-Palomar/Revision/TheoremA.lean#L39) | Use coordinate bounds on the same observable at short powers and at the selected powers. These bounds suffice for the cover and nonreturn. |
| (14.1) | Statement | [`Stack.Clock.times`](LeanPool-Palomar/Covers/Rank.lean#L18)<br>[`Stack.Clock.equation14_1`](LeanPool-Palomar/Covers/RankFormula.lean#L16)<br>[`Stack.Clock.construction`](LeanPool-Palomar/Covers/Rank.lean#L21) | Use the observed coordinate and the fifth power. The supremum is a maximum, so the strict threshold is preserved. |
| (14.2)–(14.3) | Statement | [`CentralShift.printed14_1`](LeanPool-Palomar/Revision/XPGGraph.lean#L17)<br>[`CentralShift.equation14_3`](LeanPool-Palomar/Revision/XPGGraph.lean#L46) | The two graph moves are combined before passing from rotations to group translations. |
| (15.1)–(15.2) | Proof step | [`Tri`](LeanPool-Palomar/Revision/TTri.lean#L20)<br>[`tilt`](LeanPool-Palomar/Revision/TState.lean#L19)<br>[`chart`](LeanPool-Palomar/Revision/TState.lean#L20) | The successive coordinates are triangular. The chart conjugates the action and the specified central moves together. |
| (15.3)–(15.4) | Different route | [`hit_generic`](LeanPool-Palomar/Revision/THits.lean#L32)<br>[`graph_stage`](LeanPool-Palomar/Revision/TGraphs.lean#L17)<br>[`edge_generic`](LeanPool-Palomar/Revision/TGraphHit.lean#L34) | Open approximation conditions are imposed on the space of charts. The tests require one approximation for every selected time or pair of edges, not separate approximations chosen after the point. |
| (16.1) | Statement | [`Expressions.Printed.equation16_1`](LeanPool-Palomar/Revision/XHLaw.lean#L16) | Simultaneous affine and multiplicative identities with nested eventual quantifiers. |
| (16.2) | Definition | [`normalize`](LeanPool-Palomar/Revision/UCocycle.lean#L37)<br>[`Result`](LeanPool-Palomar/Revision/UCocycle.lean#L39)<br>[`Attain`](LeanPool-Palomar/Revision/UCocycle.lean#L42) | The normalization multiplies on the right by the inverse of the zero coordinate. One positive event works for the whole finite collection of rows. |
| (16.3) | Proof step | [`fundamental`](LeanPool-Palomar/Revision/UFund.lean#L23) | Take the product of the first attainable set with the reindexed second set, in that order. |
| (16.4) | Proof step | [`coset`](LeanPool-Palomar/Revision/UConj.lean#L49)<br>[`conjugate`](LeanPool-Palomar/Revision/UConj.lean#L70) | The left and right cosets need not have the same subgroup at this stage. |
| (16.5)–(16.6) | Proof step | [`Lifting.RegisterAction.Stability.equation16_5`](LeanPool-Palomar/Revision/UNMat.lean#L67)<br>[`Expressions.Jets.equation16_6`](LeanPool-Palomar/Revision/UARing.lean#L29) | Stability of the configuration group and the augmentation-ideal estimate are separate assertions. |
| (16.7) | Proof step | [`matrix_fixed`](LeanPool-Palomar/Revision/UMFixed.lean#L23) | Convergence in the quotient is expressed by representatives in every neighbourhood, eventually along the ultrafilter. |
| (16.8) | Proof step | [`Lifting.RegisterAction.Cocycle.equation16_8`](LeanPool-Palomar/Revision/UChoice.lean#L27) | The same choice must hit the target neighbourhood and realize an attainable configuration near the identity. |
| (17.1) | Different route | [`Run.height`](LeanPool-Palomar/Revision/DGEval.lean#L65)<br>[`Step64`](LeanPool-Palomar/Revision/DGPanel.lean#L36) | The two-axis construction controls height increments in the active region and accumulates the error along a finite walk. |
| (18.1) | Different route | [`quota`](LeanPool-Palomar/Revision/DGQuota.lean#L12)<br>[`axes`](LeanPool-Palomar/Revision/DGAxes.lean#L28) | Reverse recursion provides the capacities for both lists of colours. The theorem uses upper bounds for the list counts rather than the strict numerical convention in the paper. |
| (19.1)–(19.5) | Statement | [`ZeroCase.Clock.Estimates`](LeanPool-Palomar/Covers/SameWindow.lean#L18)<br>[`ZeroCase.Clock.equations`](LeanPool-Palomar/Covers/SameWindow.lean#L27)<br>[`ZeroCase.Clock.same_window`](LeanPool-Palomar/Covers/SameWindow.lean#L31) | The estimates, the open and measurable returns, and the four-cover can be read on a single record. Distinguish one-step approximation from the shift by five. |
| (19.6)–(19.8) | Statement | [`Sampler.printed19_2`](LeanPool-Palomar/Revision/XGExact.lean#L14) | Joint hits and the approximation and averaging estimates use the same finite set. |
| (19.9)–(19.10) | Different route | [`Model.next_bound`](LeanPool-Palomar/Revision/Zone.lean#L26)<br>[`zone_ok`](LeanPool-Palomar/Revision/Within.lean#L34)<br>[`improve`](LeanPool-Palomar/Revision/Sequence.lean#L19) | The proof works with neighbourhoods of finite tests. At selected times it compares directly to coordinate one, rather than iterating an error over the large time. |
| (21.1)–(21.2) | Statement | [`ZeroCase.Clock.exact_windows`](LeanPool-Palomar/Covers/ExactWindows.lean#L30)<br>[`ZeroCase.Clock.equation21_2`](LeanPool-Palomar/Covers/ExactWindows.lean#L47)<br>[`ZeroCase.Clock.fifth_window`](LeanPool-Palomar/Covers/DeltaWindow.lean#L26) | The observed windows shrink, have the sum inclusion and approximate each unit complex phase at 1 + v. The inclusion into S uses 5 + v. |
| (21.3)–(21.4) | Proof step | [`Lifting.Averaging.Walsh.uniform`](LeanPool-Palomar/Revision/AWUniform.lean#L40)<br>[`Lifting.Averaging.Joining.equation21_4`](LeanPool-Palomar/Revision/AJLinks.lean#L21) | Uniformity in the start of the interval is separate from the identity for two shifted cylinder vectors. |
| (21.5) | Different route | [`controlled`](LeanPool-Palomar/Revision/ZMJRResolve.lean#L33)<br>[`approximate`](LeanPool-Palomar/Revision/ASelect.lean#L33)<br>[`proposition21_1`](LeanPool-Palomar/Revision/YPlacement.lean#L16) | The compact tower gives projection control for the path law. The finite-probability argument yields approximation without invoking a structure theorem as an axiom. |
| (22.1) | Definition | [`Eleven.Tempo.recode`](LeanPool-Palomar/Covers/Anti.lean#L36)<br>[`Eleven.Tempo.complete`](LeanPool-Palomar/Covers/ElevenCover.lean#L31) | Pass to a homeomorphic family of incomparable profiles. The output concerns the original P. |
| (22.2)–(22.3) | Definition | [`Eleven.Directed`](LeanPool-Palomar/Covers/Directed.lean#L15)<br>[`Eleven.Good`](LeanPool-Palomar/Covers/Directed.lean#L48)<br>[`Gears.Labels.directed`](LeanPool-Palomar/Covers/Labels.lean#L31) | Use the order of the records before taking absolute values. The good-law test quantifies over every relevant weak limit. |
| (22.4)–(22.5) | Proof step | [`Eleven.Diagram`](LeanPool-Palomar/Covers/Panels.lean#L11)<br>[`Eleven.ChartsAt`](LeanPool-Palomar/Covers/ChartAt.lean#L31)<br>[`Eleven.proposition22_2`](LeanPool-Palomar/Covers/Restrict.lean#L35) | One diagram controls high colours and low avoidance across the relevant restrictions. |
| (23.1) | Different route | [`Gears.chooseWheel`](LeanPool-Palomar/Covers/Combined.lean#L32)<br>[`Gears.Labels.all_tests`](LeanPool-Palomar/Covers/AllTests.lean#L32) | Low labels are scheduled before applying the test. The implementation uses its own sizes. |
| (24.1)–(24.4) | Different route | [`Stages.Interval.separate`](LeanPool-Palomar/Covers/Separation.lean#L17)<br>[`Stages.Interval.lagRead`](LeanPool-Palomar/Covers/Separation.lean#L48)<br>[`Watch.Flow.single`](LeanPool-Palomar/Covers/Full.lean#L27)<br>[`Watch.Flow.paired`](LeanPool-Palomar/Covers/Full.lean#L15) | A recursive state stores probabilistic answers and guard coordinates. The single-record and signed-pair estimates are proved separately. |
| (25.1)–(25.3) | Different route | [`FourCopies.Walk.all_ranks`](LeanPool-Palomar/Covers/WordBound.lean#L15)<br>[`FourCopies.Radices.before_lag`](LeanPool-Palomar/Covers/AllLags.lean#L21)<br>[`Eleven.Program.Runs.comparison`](LeanPool-Palomar/Covers/Program.lean#L57)<br>[`Eleven.Tempo.finite_comparison`](LeanPool-Palomar/Covers/CompleteTests.lean#L21) | Direct signed digit estimates under the local budgets; the uniform finite-translation construction replaces the CRT labelling of the entire tower. |
| (26.1)–(26.3) | Different route | [`Eleven.Refreshing.install`](LeanPool-Palomar/Covers/VisitTests.lean#L36)<br>[`Eleven.Tempo.stable_assignment`](LeanPool-Palomar/Covers/Assign.lean#L33)<br>[`Eleven.Tempo.unique_profile`](LeanPool-Palomar/Covers/UniqueProfile.lean#L32) | Sampling controls continuous tests at finite prefixes. Tail stabilization identifies the eventual profile and yields uniqueness for that profile. |
| (27.1)–(27.2) | Statement and proof step | [`Eleven.Tempo.lit`](LeanPool-Palomar/Covers/CommonBit.lean#L14)<br>[`Eleven.Tempo.proposition27_2`](LeanPool-Palomar/Covers/CommonBit.lean#L21)<br>[`Eleven.Tempo.thin`](LeanPool-Palomar/Covers/Shade.lean#L55)<br>[`Eleven.Tempo.unique_profile`](LeanPool-Palomar/Covers/UniqueProfile.lean#L32)<br>[`Eleven.Tempo.Classifies.transfer`](LeanPool-Palomar/Covers/TopologyLaw.lean#L28) | A threshold gives eleven Boolean tests. Along adjacent states a common bit is on; forbidden pairs never share an on bit. The implementation treats boundary nullity by a spare phase and proves uniqueness at a fixed profile. |
| (28.1) | Different route | [`Eleven.Tempo.lag_error`](LeanPool-Palomar/Covers/BeforeCoding.lean#L38)<br>[`Eleven.Tempo.lemma28_1`](LeanPool-Palomar/Covers/BeforeCoding.lean#L76)<br>[`Eleven.Tempo.Classifies.recover`](LeanPool-Palomar/Covers/Recover.lean#L34) | One-sided distinguishing tests suffice after the complementary-bit encoding. They recover the same profile before and after coding; a literal equality of all limit coordinates is not needed. |
| (C.1) | Different route | [`pick`](LeanPool-Palomar/Katznelson/ProbeChoice.lean#L21)<br>[`sparse`](LeanPool-Palomar/Katznelson/ProbeSparse.lean#L23) | Instead of a raw small-ball estimate followed by a local lemma, finite counting controls each of the two conditional exceptional sets. |
| (C.2) | Different route | [`potentials`](LeanPool-Palomar/Katznelson/ProbeHeights.lean#L24)<br>[`Switches.simultaneous`](LeanPool-Palomar/Katznelson/LocalLemma.lean#L17) | The height estimate is obtained from bounded walks, then used to produce the simultaneous phase controls. The intermediate active-region conventions differ. |
