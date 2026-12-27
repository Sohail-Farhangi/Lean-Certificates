# Verification and paper-to-Lean index

[Extensions of Katznelson's Question and a hierarchy of recurrence properties, 23 December 2026](https://github.com/Sohail-Farhangi/Math/blob/eb6307166b838676fe4e5a24a4180fb3a79bb332/Separating%20Recurrence%20Properties/Extensions_of_Katznelsons_Question_and_a_hierarchy_of_recurrence_properties.pdf) · [Guide and commands](README.md) · [Challenge](LeanPool-Palomar/Palomar/Challenge.lean) · [Solution](LeanPool-Palomar/Palomar/Solution.lean)

| Input | Pinned value |
|---|---|
| Paper | 95 pages, `Extensions_of_Katznelsons_Question_and_a_hierarchy_of_recurrence_properties.pdf` |
| Paper SHA-256 | `041ab7c0ec932e76f0429f5c41cb0692f2ffe933592e60e4f804285a64fea99f` |
| Math repository | [`eb6307166b838676fe4e5a24a4180fb3a79bb332`](https://github.com/Sohail-Farhangi/Math/commit/eb6307166b838676fe4e5a24a4180fb3a79bb332) |
| Lean | `leanprover/lean4:v4.36.0-rc1` |
| Mathlib | [`3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`](https://github.com/leanprover-community/mathlib4/tree/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6) |
| Lake dependency manifest | [Modular](LeanPool-Palomar/lake-manifest.json) and [standalone](Standalone/lake-manifest.json), identical |
| Proof sources | 2,448 modular files (160,482 lines), or one file (161,690 lines) |
| Single-file SHA-256 | `d88833d245e34152ab5142b0e1102a47f626e8a80ab540a53bc51027d71d183c` |
| Package checksums | [SHA256SUMS](SHA256SUMS), paths relative to this directory |

From this directory, `sha256sum -c SHA256SUMS` checks the files of both editions against the manifest. It does not run Lean. For the build, axiom checks and kernel replay, follow the [reproduction commands](README.md).

## Local verification record

Both source editions built locally. All 41 numbered results were checked, including the two clauses of Lemma 16.2 separately. [Index.lean](LeanPool-Palomar/Index.lean) checks 361 public names and prints 87 explicit axiom reports. Both indexes also derive the return conditions in Theorems A–D in expanded notation, and check the reverse phase and threshold cases in Appendix C. The previous index’s 145 names and 35 axiom reports remain present. The two conjectures are not proved.

The builds used Lean 4.36.0-rc1 on x86-64 Windows. Lake used isolated local copies of the 9 locked dependencies. Their 9,982 Lean sources and the configuration files matched the pinned Git content after line-ending normalization. No project objects were supplied to the clean Lake builds. The Lean commands are in the [reproduction guide](README.md). These are checks made for this release, not an external review, registry certificate or submission.

| Edition | Modules | Declaration entries | Repeat entries | Also external | Project names | Private | Compiler-only |
|---|---:|---:|---:|---:|---:|---:|---:|
| Modular | 2,448 | 24,229 | 64 | 1 | 24,164 | 2,776 | 68 |
| Single-file | 1 | 23,433 | 0 | 0 | 23,433 | 2,487 | 68 |

“Project names” counts distinct names after removing repeat occurrences and names owned by dependencies. The two rightmost columns are included in that count. The inventory requires coincident theorems to have the same type and proof expression. It verifies that no safe project declaration refers to a compiler-only implementation. The counts differ between packages because Lean generates and shares auxiliary declarations differently in a single file.

* **Axioms.** The audit traversed every project declaration, including private ones. It found only `propext`, `Classical.choice` and `Quot.sound`. It found no new axiom declarations. The explicit reports matched by name across the two editions.
* **Proof dependencies.** All 42 alignments and the four challenge solutions were theorem declarations. Their proofs use neither the conjectures nor the old conditional §21.5 route.
* **Kernel checks.** The modular replay started from external imports, verified that no project module was in that base, and replayed 24,161 safe declaration entries in dependency order. The standalone replay ran with `leanchecker -v Katznelson`. The additional `--fresh` checks ran on `Palomar.Solution` and `Katznelson` respectively. A separate modular build with direct Lean invocations and warnings as errors was also tested under Lake.
* **Agreement.** The broad comparison checked 18,708 signatures and 6,149 definition bodies, with zero unresolved differences. The index-only comparison checked 1,680 signatures and 999 definition bodies, also with zero unresolved differences. As a negative control, comparing a superseded build to an expanded one failed at the missing Kříž statement as expected.
* **Independent modular builds.** In a separate local check we loaded both sets of compiled modules and compared all 24,229 entries by module and name. This included 16,261 theorem proof entries and 2,776 private entries. We found no differences in the declarations or the annotations of their types and values. This checks the two builds of the modular source, not equality of proof terms between the modular and single-file editions.
* **Statement controls.** Local test copies retained all 361 indexed names. The comparator accepted a definitionally equal reformulation of A, but rejected both an added conjunction in the type of B and a restriction of D to finite parameter spaces inside its definition. The expanded examples in the index also caught both changes. The altered statements are not part of the release.
* **Proof controls.** Two further local tests kept the type of A fixed. Both the axiom audit and the project replay rejected a proof replaced by a private axiom. In a different copy, adding a redundant reference to the statement of Conjecture 1.2 did not introduce an axiom, but the dependency check caught it. Neither change is in these sources.

## What was compared

[Compare.lean](LeanPool-Palomar/Compare.lean) imports the two compiled projects into **separate** environments. It starts with all 361 names in [Index.lean](LeanPool-Palomar/Index.lean). Its default run also begins from every safe project declaration with a nonprivate, noninternal name outside the four generated families below. For each, it follows the project constants in types, definition bodies and the constructors of inductive types. It checks the actual elaborated expressions with `Kernel.check` and compares them using `Kernel.isDefEq` in **both** environments. Universe parameter names are normalized in declaration order. Implicit arguments and typeclass arguments are present in the expressions.

The single-file elaborator may share an auxiliary proof or match function that was separate in the modular build. The comparison expands project-generated `_proof_*`, `_simp_*`, `_abel_*` and `match_*` constants at use sites and checks conversion of each expanded expression against the original in its source environment. There are five explicitly paired anonymous local instances: three for the measure on the circle (`NilBohr/AlweissSeparation.lean`) and two for the measurable structure on an option type (`Revision/EHFiniteObservableEntropy.lean`). Lean uses the module root as part of each generated name. The comparator verifies their pairing is one-to-one, checks both their types and bodies (including the proof-valued instances), and unfolds references to these instances at use sites. No arbitrary renaming of mathematical declarations is allowed. The two kernel replays check proofs independently. The comparison is not a proof that the informal manuscript and its formal interpretation are equivalent.

## How to use this index

Each heading refers to the printed PDF, with page numbers for the numbered results. All names in the first column are relative to `Katznelson`. A result may have several entries because the paper groups several assertions in one statement or because an intermediate and a literal interface are both useful. The modules contain additional lemmas. Use the modular links if the GitHub single-file view is too large to render.

[Theorem A](#result-a) · [Theorem B](#result-b) · [Theorem C](#result-c) · [Theorem D](#result-d) · [Other statements and examples](#other-results) · [Numbered displays](#numbered-displays)

### Proposition 1.1 (p. 4)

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
| `Revised.fullA` | theorem | [`Revision.XNSynthesis:16`](LeanPool-Palomar/Revision/XNSynthesis.lean#L16) | [L158109](Standalone/Katznelson.lean#L158109) |
| `Submission.articleA` | theorem | [`Palomar.Solution:25`](LeanPool-Palomar/Palomar/Solution.lean#L25) | [L161678](Standalone/Katznelson.lean#L161678) |
| `Revised.theoremA` | theorem | [`Revision.TheoremA:66`](LeanPool-Palomar/Revision/TheoremA.lean#L66) | [L70468](Standalone/Katznelson.lean#L70468) |
| `Revised.RankTwoWitness` | def | [`Revision.TheoremA:25`](LeanPool-Palomar/Revision/TheoremA.lean#L25) | [L70427](Standalone/Katznelson.lean#L70427) |
| `Revised.FourOpen` | def | [`Revision.TheoremA:21`](LeanPool-Palomar/Revision/TheoremA.lean#L21) | [L70423](Standalone/Katznelson.lean#L70423) |
| `Revised.PolynomialReturns.FullNil` | def | [`Revision.XNAll:14`](LeanPool-Palomar/Revision/XNAll.lean#L14) | [L158003](Standalone/Katznelson.lean#L158003) |
| `Revised.PolynomialReturns.full` | theorem | [`Revision.XNAll:21`](LeanPool-Palomar/Revision/XNAll.lean#L21) | [L158010](Standalone/Katznelson.lean#L158010) |
| `theoremA` | theorem | [`Katznelson.TheoremA:12`](LeanPool-Palomar/Katznelson/TheoremA.lean#L12) | [L27499](Standalone/Katznelson.lean#L27499) |
| `Submission.sharp` | theorem | [`Palomar.Solution:12`](LeanPool-Palomar/Palomar/Solution.lean#L12) | [L161665](Standalone/Katznelson.lean#L161665) |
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

For each positive n, one set for all lower-rank measurable and open tests. Both the topological and measurable ranks of the strictly ergodic obstruction are exactly n + 1. See also (14.1).

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Revised.paperB` | theorem | [`Revision.PaperRank:25`](LeanPool-Palomar/Revision/PaperRank.lean#L25) | [L122337](Standalone/Katznelson.lean#L122337) |
| `Submission.articleB` | theorem | [`Palomar.Solution:28`](LeanPool-Palomar/Palomar/Solution.lean#L28) | [L161681](Standalone/Katznelson.lean#L161681) |
| `Revised.RankObstruction` | def | [`Revision.PaperRank:16`](LeanPool-Palomar/Revision/PaperRank.lean#L16) | [L122328](Standalone/Katznelson.lean#L122328) |
| `Lifting.fullB` | theorem | [`Revision.XRTheoremB:18`](LeanPool-Palomar/Revision/XRTheoremB.lean#L18) | [L122299](Standalone/Katznelson.lean#L122299) |
| `Stack.Star.equation14_1` | theorem | [`Revision.XStarEquation:36`](LeanPool-Palomar/Revision/XStarEquation.lean#L36) | [L159953](Standalone/Katznelson.lean#L159953) |

<a id="result-c"></a>

### Theorem C (p. 8)

One set for all distal measurable and open tests, prescribed points at linear multiples and the jointly intersective criterion. A single strictly ergodic, uniformly rigid, weakly mixing witness of zero topological entropy.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Revised.paperC` | theorem | [`Revision.PaperDistal:18`](LeanPool-Palomar/Revision/PaperDistal.lean#L18) | [L122268](Standalone/Katznelson.lean#L122268) |
| `Submission.articleC` | theorem | [`Palomar.Solution:31`](LeanPool-Palomar/Palomar/Solution.lean#L31) | [L161684](Standalone/Katznelson.lean#L161684) |
| `Lifting.fullC` | theorem | [`Revision.XCTheoremC:29`](LeanPool-Palomar/Revision/XCTheoremC.lean#L29) | [L121709](Standalone/Katznelson.lean#L121709) |
| `ZeroCase.Sections.StrictObstruction` | def | [`Revision.XUWitness:19`](LeanPool-Palomar/Revision/XUWitness.lean#L19) | [L122235](Standalone/Katznelson.lean#L122235) |
| `ZeroCase.Sections.product` | theorem | [`Revision.XUMix:20`](LeanPool-Palomar/Revision/XUMix.lean#L20) | [L122199](Standalone/Katznelson.lean#L122199) |
| `ZeroCase.Sections.square` | theorem | [`Revision.XUMix:32`](LeanPool-Palomar/Revision/XUMix.lean#L32) | [L122211](Standalone/Katznelson.lean#L122211) |
| `ZeroCase.Window.same_witness` | theorem | [`Revision.XDWStatement:33`](LeanPool-Palomar/Revision/XDWStatement.lean#L33) | [L155397](Standalone/Katznelson.lean#L155397) |
| `Lifting.Averaging.Positive.joint_iff` | theorem | [`Revision.YBJoint:22`](LeanPool-Palomar/Revision/YBJoint.lean#L22) | [L121676](Standalone/Katznelson.lean#L121676) |

<a id="result-d"></a>

### Theorem D (p. 9)

Every nonempty closed parameter set. An injection into the ergodic probabilities of any minimal obstruction and a homeomorphism for the particular binary witness.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Revised.theoremD` | theorem | [`Revision.Boundaries:13`](LeanPool-Palomar/Revision/Boundaries.lean#L13) | [L90805](Standalone/Katznelson.lean#L90805) |
| `Submission.articleD` | theorem | [`Palomar.Solution:34`](LeanPool-Palomar/Palomar/Solution.lean#L34) | [L161687](Standalone/Katznelson.lean#L161687) |
| `theoremB` | theorem | [`Katznelson.TheoremB:12`](LeanPool-Palomar/Katznelson/TheoremB.lean#L12) | [L42806](Standalone/Katznelson.lean#L42806) |
| `Submission.boundaries` | theorem | [`Palomar.Solution:16`](LeanPool-Palomar/Palomar/Solution.lean#L16) | [L161669](Standalone/Katznelson.lean#L161669) |
| `Routing.Layout.necessary` | theorem | [`Katznelson.RouteRead:29`](LeanPool-Palomar/Katznelson/RouteRead.lean#L29) | [L39881](Standalone/Katznelson.lean#L39881) |
| `Refresh.moments` | theorem | [`Katznelson.ListMoment:31`](LeanPool-Palomar/Katznelson/ListMoment.lean#L31) | [L42784](Standalone/Katznelson.lean#L42784) |
| `Paper.prescription` | theorem | [`Katznelson.Literal:72`](LeanPool-Palomar/Katznelson/Literal.lean#L72) | [L43705](Standalone/Katznelson.lean#L43705) |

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

### Lemma 5.1 (p. 17)

At the prescribed point, the same real plane of codimension at most the Lie dimension works in every positive tail.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Flag.free_directions` | theorem | [`Katznelson.Vertical:44`](LeanPool-Palomar/Katznelson/Vertical.lean#L44) | [L47536](Standalone/Katznelson.lean#L47536) |

### Lemma 5.2 (p. 18)

A countable catalogue of compact families with arbitrary repetitions. The dilated test is contained in the prescribed neighbourhood (5.1).

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Flag.catalogue` | theorem | [`Katznelson.Catalogue:41`](LeanPool-Palomar/Katznelson/Catalogue.lean#L41) | [L48008](Standalone/Katznelson.lean#L48008) |

### Lemma 6.1 (p. 19)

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

Two directed graphs of the required chromatic size and a continuous sphere map, including the ordered actions in (14.2) and the central neighbourhood form (14.3).

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `CentralShift.printed14_1` | theorem | [`Revision.XPGGraph:17`](LeanPool-Palomar/Revision/XPGGraph.lean#L17) | [L159133](Standalone/Katznelson.lean#L159133) |
| `DualGraph.lemma14_1` | theorem | [`Revision.DGPair:59`](LeanPool-Palomar/Revision/DGPair.lean#L59) | [L74002](Standalone/Katznelson.lean#L74002) |
| `CentralShift.equation14_3` | theorem | [`Revision.XPGGraph:46`](LeanPool-Palomar/Revision/XPGGraph.lean#L46) | [L159162](Standalone/Katznelson.lean#L159162) |

### Lemma 16.2 (p. 37)

Both lifting statements, for sequences of labelled graphs and for powers. The cyclic proof uses only the simultaneous divergent subsequence hypothesis.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.printed16_2_graph` | theorem | [`Revision.XLGraph:15`](LeanPool-Palomar/Revision/XLGraph.lean#L15) | [L157823](Standalone/Katznelson.lean#L157823) |
| `Lifting.printed16_2_cyclic` | theorem | [`Revision.XLCyclic:26`](LeanPool-Palomar/Revision/XLCyclic.lean#L26) | [L157758](Standalone/Katznelson.lean#L157758) |
| `Lifting.lemma16_2_graph` | theorem | [`Revision.ULemma:32`](LeanPool-Palomar/Revision/ULemma.lean#L32) | [L84430](Standalone/Katznelson.lean#L84430) |
| `Lifting.lemma16_2_cyclic` | theorem | [`Revision.ULemma:41`](LeanPool-Palomar/Revision/ULemma.lean#L41) | [L84439](Standalone/Katznelson.lean#L84439) |

### Lemma 17.1 (p. 46)

Every angle in turns, finite central order explicit, and the Euclidean norm in two complex coordinates.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `CentralShift.printed17_1` | theorem | [`Revision.XPGIsometry:31`](LeanPool-Palomar/Revision/XPGIsometry.lean#L31) | [L159096](Standalone/Katznelson.lean#L159096) |
| `CentralShift.lemma17_1` | theorem | [`Revision.Reversal:29`](LeanPool-Palomar/Revision/Reversal.lean#L29) | [L66779](Standalone/Katznelson.lean#L66779) |

### Lemma 19.1 (p. 52)

A continuous sphere map with the required uniform Haar integral approximation on the prescribed finite family.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Sampler.lemma19_1` | theorem | [`Revision.HaarPhase:12`](LeanPool-Palomar/Revision/HaarPhase.lean#L12) | [L74758](Standalone/Katznelson.lean#L74758) |

### Lemma 19.2 (p. 53)

One map, one denominator and one finite set for all the geometric tests and rotations, with the two additional uniform estimates (19.6)–(19.8).

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Sampler.printed19_2` | theorem | [`Revision.XGExact:14`](LeanPool-Palomar/Revision/XGExact.lean#L14) | [L155744](Standalone/Katznelson.lean#L155744) |
| `Sampler.lemma19_2` | theorem | [`Revision.Upgrade:31`](LeanPool-Palomar/Revision/Upgrade.lean#L31) | [L75153](Standalone/Katznelson.lean#L75153) |

### Proposition 20.1 (p. 56)

Every motion in the closure of powers is good for each ergodic distal tower. Definition 16.1 is also checked using the printed rounding convention.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.skew_proposition20_1` | theorem | [`Revision.RTheoremC:43`](LeanPool-Palomar/Revision/RTheoremC.lean#L43) | [L89803](Standalone/Katznelson.lean#L89803) |
| `Lifting.proposition20_1` | theorem | [`Revision.UProposition:17`](LeanPool-Palomar/Revision/UProposition.lean#L17) | [L85389](Standalone/Katznelson.lean#L85389) |

### Proposition 20.2 (p. 57)

Approximate an arbitrary prescribed motion while returning the chosen point of an unrelated distal system. The sequence is strictly increasing.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `ZeroCase.Record.proposition20_2` | theorem | [`Revision.Prescribe:19`](LeanPool-Palomar/Revision/Prescribe.lean#L19) | [L85038](Standalone/Katznelson.lean#L85038) |

### Proposition 21.1 (p. 58)

A single finitely supported probability on a translated window for any finite list of tests, with arbitrary integer polynomial constants and complex L∞ inputs. The ordinary limits are in L².

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.Averaging.finite_weight_21_1` | theorem | [`Revision.XSFinite:17`](LeanPool-Palomar/Revision/XSFinite.lean#L17) | [L159597](Standalone/Katznelson.lean#L159597) |
| `Lifting.Averaging.printed21_1` | theorem | [`Revision.XSPlacement:17`](LeanPool-Palomar/Revision/XSPlacement.lean#L17) | [L155185](Standalone/Katznelson.lean#L155185) |
| `Lifting.Averaging.Positive.proposition21_1` | theorem | [`Revision.YPlacement:16`](LeanPool-Palomar/Revision/YPlacement.lean#L16) | [L110095](Standalone/Katznelson.lean#L110095) |

### Lemma 21.2 (p. 59)

One finitely supported probability on the original window, real and complex forms, with the projection onto the second generator’s fixed vectors.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Lifting.Averaging.finite_weight_21_2` | theorem | [`Revision.XSCommon:16`](LeanPool-Palomar/Revision/XSCommon.lean#L16) | [L159531](Standalone/Katznelson.lean#L159531) |
| `Lifting.Averaging.lemma21_2_complex` | theorem | [`Revision.AComplexLemma:13`](LeanPool-Palomar/Revision/AComplexLemma.lean#L13) | [L97098](Standalone/Katznelson.lean#L97098) |
| `Lifting.Averaging.lemma21_2` | theorem | [`Revision.ALemma:15`](LeanPool-Palomar/Revision/ALemma.lean#L15) | [L92672](Standalone/Katznelson.lean#L92672) |

### Proposition 21.3 (p. 63)

The strictly ergodic distal two-torus example with second coordinate exactly 1/2 at every positive square and a neighbourhood missed at all those times.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Square.proposition21_3` | theorem | [`Revision.Square:23`](LeanPool-Palomar/Revision/Square.lean#L23) | [L123046](Standalone/Katznelson.lean#L123046) |

### Lemma 22.1 (p. 65)

Separation of the two limiting graph relations under nonrecurrence.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Archive.cross` | theorem | [`Katznelson.Cross:73`](LeanPool-Palomar/Katznelson/Cross.lean#L73) | [L2504](Standalone/Katznelson.lean#L2504) |

### Proposition 22.2 (p. 66)

Under the stated diagram hypothesis, every specified weak limit has the required support. This yields the cardinal bound. Theorem D supplies its own diagrams.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `force` | theorem | [`Katznelson.Rectangles:116`](LeanPool-Palomar/Katznelson/Rectangles.lean#L116) | [L2422](Standalone/Katznelson.lean#L2422) |
| `force_cardinal` | theorem | [`Katznelson.Force:40`](LeanPool-Palomar/Katznelson/Force.lean#L40) | [L2565](Standalone/Katznelson.lean#L2565) |
| `Paper.forced_support` | theorem | [`Katznelson.Support:17`](LeanPool-Palomar/Katznelson/Support.lean#L17) | [L43781](Standalone/Katznelson.lean#L43781) |

### Lemma 24.1 (p. 70)

The carry test, low and high digits, quiet extra positions, and the signed and absolute separation of records.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Carry.carry_test` | theorem | [`Katznelson.CarryRoute:106`](LeanPool-Palomar/Katznelson/CarryRoute.lean#L106) | [L29288](Standalone/Katznelson.lean#L29288) |
| `Carry.low` | def | [`Katznelson.CarryPlaces:39`](LeanPool-Palomar/Katznelson/CarryPlaces.lean#L39) | [L29343](Standalone/Katznelson.lean#L29343) |
| `Carry.high` | def | [`Katznelson.CarryPlaces:26`](LeanPool-Palomar/Katznelson/CarryPlaces.lean#L26) | [L29330](Standalone/Katznelson.lean#L29330) |
| `Carry.quiet_extra` | theorem | [`Katznelson.CarryDials:54`](LeanPool-Palomar/Katznelson/CarryDials.lean#L54) | [L28946](Standalone/Katznelson.lean#L28946) |
| `Routing.signed_record` | theorem | [`Katznelson.SignedTags:27`](LeanPool-Palomar/Katznelson/SignedTags.lean#L27) | [L44392](Standalone/Katznelson.lean#L44392) |
| `Routing.separated_records` | theorem | [`Katznelson.SignedTags:34`](LeanPool-Palomar/Katznelson/SignedTags.lean#L34) | [L44399](Standalone/Katznelson.lean#L44399) |
| `Routing.absolute_records` | theorem | [`Katznelson.SignedTags:46`](LeanPool-Palomar/Katznelson/SignedTags.lean#L46) | [L44411](Standalone/Katznelson.lean#L44411) |

### Lemma 25.1 (p. 74)

The finite-cutoff colour and decoding conclusions, uniform in the integer being coloured.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Routing.color_lemma` | theorem | [`Katznelson.RouteColor:19`](LeanPool-Palomar/Katznelson/RouteColor.lean#L19) | [L39195](Standalone/Katznelson.lean#L39195) |
| `Routing.encodes` | theorem | [`Katznelson.RouteColor:32`](LeanPool-Palomar/Katznelson/RouteColor.lean#L32) | [L39208](Standalone/Katznelson.lean#L39208) |
| `Palette.Canvas.single` | theorem | [`Katznelson.GateRule:15`](LeanPool-Palomar/Katznelson/GateRule.lean#L15) | [L31094](Standalone/Katznelson.lean#L31094) |
| `Palette.Canvas.proper` | theorem | [`Katznelson.GateRule:35`](LeanPool-Palomar/Katznelson/GateRule.lean#L35) | [L31114](Standalone/Katznelson.lean#L31114) |

### Lemma 27.1 (p. 78)

Reading the profile for an invariant law having the stated almost-sure eventual profile. The hypothesis is not an assumption of the final prescription theorem.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Routing.Layout.read_limit` | theorem | [`Katznelson.RouteRead:21`](LeanPool-Palomar/Katznelson/RouteRead.lean#L21) | [L39873](Standalone/Katznelson.lean#L39873) |
| `Reading.Reader.read_limit` | theorem | [`Katznelson.ReadEstimate:71`](LeanPool-Palomar/Katznelson/ReadEstimate.lean#L71) | [L29548](Standalone/Katznelson.lean#L29548) |
| `Routing.Layout.scan` | def | [`Katznelson.RouteWash:47`](LeanPool-Palomar/Katznelson/RouteWash.lean#L47) | [L39495](Standalone/Katznelson.lean#L39495) |
| `Routing.Layout.counts` | def | [`Katznelson.RouteCounts:19`](LeanPool-Palomar/Katznelson/RouteCounts.lean#L19) | [L39771](Standalone/Katznelson.lean#L39771) |

### Corollary 28.1 (p. 80)

All three separations for the displayed profiles and schedules. The countable boundary includes the limit point and the last obstruction forces continuum cardinality.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Revised.corollary28` | theorem | [`Revision.Boundaries:26`](LeanPool-Palomar/Revision/Boundaries.lean#L26) | [L90818](Standalone/Katznelson.lean#L90818) |
| `finite_step` | theorem | [`Katznelson.TheoremB:21`](LeanPool-Palomar/Katznelson/TheoremB.lean#L21) | [L42815](Standalone/Katznelson.lean#L42815) |
| `countable_step` | theorem | [`Katznelson.TheoremB:27`](LeanPool-Palomar/Katznelson/TheoremB.lean#L27) | [L42821](Standalone/Katznelson.lean#L42821) |
| `cantor_step` | theorem | [`Katznelson.TheoremB:34`](LeanPool-Palomar/Katznelson/TheoremB.lean#L34) | [L42828](Standalone/Katznelson.lean#L42828) |
| `Examples.printed_finite` | theorem | [`Katznelson.PrintedSteps:10`](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L10) | [L43951](Standalone/Katznelson.lean#L43951) |
| `Examples.printed_limit` | theorem | [`Katznelson.PrintedSteps:24`](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L24) | [L43965](Standalone/Katznelson.lean#L43965) |
| `Examples.printed_all` | theorem | [`Katznelson.PrintedSteps:40`](LeanPool-Palomar/Katznelson/PrintedSteps.lean#L40) | [L43981](Standalone/Katznelson.lean#L43981) |

### Proposition 29.2 (p. 81)

For each n, one system of zero measure-theoretic entropy and one positive-measure event work for all nonempty configurations of size at most n. Each new intersection has measure at most that of the original. Includes the binary version and the density-test equivalence.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `TailBound.Symbols.binary29_2` | theorem | [`Revision.XPEBinary:25`](LeanPool-Palomar/Revision/XPEBinary.lean#L25) | [L158934](Standalone/Katznelson.lean#L158934) |
| `TailBound.proposition29_2` | theorem | [`Revision.Proposition29:17`](LeanPool-Palomar/Revision/Proposition29.lean#L17) | [L122376](Standalone/Katznelson.lean#L122376) |
| `TailBound.zero_iff` | theorem | [`Revision.Proposition29:32`](LeanPool-Palomar/Revision/Proposition29.lean#L32) | [L122391](Standalone/Katznelson.lean#L122391) |
| `TailBound.Symbols.rate_zero_iff` | theorem | [`Revision.XPERates:22`](LeanPool-Palomar/Revision/XPERates.lean#L22) | [L158969](Standalone/Katznelson.lean#L158969) |

### Lemma A.1 (p. 82)

A power of the prescribed order via a direct homotopy; the complex-coordinate formulation is included.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Sphere.cyclic_sphere` | theorem | [`Katznelson.Sphere:38`](LeanPool-Palomar/Katznelson/Sphere.lean#L38) | [L5514](Standalone/Katznelson.lean#L5514) |
| `Paper.cyclic_complex` | theorem | [`Katznelson.SpherePair:23`](LeanPool-Palomar/Katznelson/SpherePair.lean#L23) | [L44065](Standalone/Katznelson.lean#L44065) |

### Lemma B.1 (p. 83)

Uniform exception budget for every admissible prime, colour count and dimension, by finite cochains.

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Hamming.uniform_exception` | theorem | [`Katznelson.Hamming:43`](LeanPool-Palomar/Katznelson/Hamming.lean#L43) | [L28551](Standalone/Katznelson.lean#L28551) |

### Lemma C.1 (p. 85)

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

### The four updated challenge statements

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Submission.ArticleA` | def | [`Palomar.Challenge:42`](LeanPool-Palomar/Palomar/Challenge.lean#L42) | [L161613](Standalone/Katznelson.lean#L161613) |
| `Submission.ArticleB` | def | [`Palomar.Challenge:61`](LeanPool-Palomar/Palomar/Challenge.lean#L61) | [L161632](Standalone/Katznelson.lean#L161632) |
| `Submission.ArticleC` | def | [`Palomar.Challenge:68`](LeanPool-Palomar/Palomar/Challenge.lean#L68) | [L161639](Standalone/Katznelson.lean#L161639) |
| `Submission.ArticleD` | def | [`Palomar.Challenge:76`](LeanPool-Palomar/Palomar/Challenge.lean#L76) | [L161647](Standalone/Katznelson.lean#L161647) |

### Earlier public targets retained for compatibility

| Lean declaration | Kind | Modular source | Single file |
|---|---|---|---|
| `Submission.sharp` | theorem | [`Palomar.Solution:12`](LeanPool-Palomar/Palomar/Solution.lean#L12) | [L161665](Standalone/Katznelson.lean#L161665) |
| `Submission.minima` | theorem | [`Palomar.Solution:18`](LeanPool-Palomar/Palomar/Solution.lean#L18) | [L161671](Standalone/Katznelson.lean#L161671) |
| `Submission.budget` | theorem | [`Palomar.Solution:20`](LeanPool-Palomar/Palomar/Solution.lean#L20) | [L161673](Standalone/Katznelson.lean#L161673) |
| `Submission.exceptional_word` | theorem | [`Palomar.Solution:19`](LeanPool-Palomar/Palomar/Solution.lean#L19) | [L161672](Standalone/Katznelson.lean#L161672) |
| `Submission.boundaries` | theorem | [`Palomar.Solution:16`](LeanPool-Palomar/Palomar/Solution.lean#L16) | [L161669](Standalone/Katznelson.lean#L161669) |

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

### Section 29: full correspondence for configurations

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

### Section 29: statement of Conjecture 29.1 and the ordinary specialization (not a proof of the conjecture)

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

### Section 14: the specified open ball and the set of times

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

### Section 19: the uniform estimates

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
| (14.1) | Statement | [`Stack.Star.equation14_1`](LeanPool-Palomar/Revision/XStarEquation.lean#L36) | The supremum and the open ball belong to the same construction. |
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
| (19.1)–(19.5) | Statement | [`ZeroCase.Window.Estimates`](LeanPool-Palomar/Revision/XDWStatement.lean#L19)<br>[`ZeroCase.Window.equations`](LeanPool-Palomar/Revision/XDWStatement.lean#L28) | The same sequence of finite sets gives the lower and upper limits, the torus hits and the nilsystem hits. The last clause specifies S using the strict threshold 1/4. |
| (19.6)–(19.8) | Statement | [`Sampler.printed19_2`](LeanPool-Palomar/Revision/XGExact.lean#L14) | Joint hits and the approximation and averaging estimates use the same finite set. |
| (19.9)–(19.10) | Different route | [`Model.next_bound`](LeanPool-Palomar/Revision/Zone.lean#L26)<br>[`zone_ok`](LeanPool-Palomar/Revision/Within.lean#L34)<br>[`improve`](LeanPool-Palomar/Revision/Sequence.lean#L19) | The proof works with neighbourhoods of finite tests. At selected times it compares directly to coordinate one, rather than iterating an error over the large time. |
| (21.1)–(21.2) | Proof step | [`Lifting.Averaging.windows`](LeanPool-Palomar/Revision/ASpecific.lean#L20)<br>[`Lifting.Averaging.Windows.complex_turn`](LeanPool-Palomar/Revision/XSPhase.lean#L17) | The windows are nested, have the required sum inclusion, and hit each complex phase after translating by one. |
| (21.3)–(21.4) | Proof step | [`Lifting.Averaging.Walsh.uniform`](LeanPool-Palomar/Revision/AWUniform.lean#L40)<br>[`Lifting.Averaging.Joining.equation21_4`](LeanPool-Palomar/Revision/AJLinks.lean#L21) | Uniformity in the start of the interval is separate from the identity for two shifted cylinder vectors. |
| (21.5) | Different route | [`controlled`](LeanPool-Palomar/Revision/ZMJRResolve.lean#L33)<br>[`approximate`](LeanPool-Palomar/Revision/ASelect.lean#L33)<br>[`proposition21_1`](LeanPool-Palomar/Revision/YPlacement.lean#L16) | The compact tower gives projection control for the path law. The finite-probability argument yields approximation without invoking a structure theorem as an axiom. |
| (22.1) | Definition | [`Compatible`](LeanPool-Palomar/Katznelson/Relations.lean#L26)<br>[`forbidden`](LeanPool-Palomar/Katznelson/Relations.lean#L30) | Take absolute differences, in the specified order of the two rank intervals, only for opposite answers to the same question. |
| (22.2) | Definition | [`Diagram`](LeanPool-Palomar/Katznelson/Diagram.lean#L20)<br>[`available`](LeanPool-Palomar/Katznelson/RouteDiagram.lean#L39) | The size and thinness fields concern different graphs. The schedule supplies the diagrams. |
| (22.3) | Statement | [`Paper.forced_support`](LeanPool-Palomar/Katznelson/Support.lean#L17) | The same ergodic measure works for all questions and every qualifying weak limit of the graph laws. |
| (23.1) | Different route | [`rev`](LeanPool-Palomar/Katznelson/RouteBlock.lean#L34)<br>[`Ready`](LeanPool-Palomar/Katznelson/RouteFleet.lean#L32)<br>[`schedule`](LeanPool-Palomar/Katznelson/RouteFleet.lean#L35) | Each finite batch is filled in reverse order. The bound uses already chosen data, avoiding circular choices of the graph sizes. |
| (25.1) | Definition | [`tag`](LeanPool-Palomar/Katznelson/GateTag.lean#L16)<br>[`Routing.color_lemma`](LeanPool-Palomar/Katznelson/RouteColor.lean#L19) | The finite sum is the last tag. The colouring lemma computes its change on a record when the other tags agree. |
| (26.1) | Different route | [`Moment`](LeanPool-Palomar/Katznelson/CutMoment.lean#L12)<br>[`moments`](LeanPool-Palomar/Katznelson/ListMoment.lean#L31) | A uniform error tending to zero controls the block averages. No choice of the hidden coordinates in an infinite extension is needed. |
| (26.2) | Proof step | [`unique`](LeanPool-Palomar/Katznelson/CutMoment.lean#L72) | Two invariant laws assigned the same profile agree on all continuous tests. They need not be assumed ergodic. |
| (C.1) | Different route | [`pick`](LeanPool-Palomar/Katznelson/ProbeChoice.lean#L21)<br>[`sparse`](LeanPool-Palomar/Katznelson/ProbeSparse.lean#L23) | Instead of a raw small-ball estimate followed by a local lemma, finite counting controls each of the two conditional exceptional sets. |
| (C.2) | Different route | [`potentials`](LeanPool-Palomar/Katznelson/ProbeHeights.lean#L24)<br>[`Switches.simultaneous`](LeanPool-Palomar/Katznelson/LocalLemma.lean#L17) | The height estimate is obtained from bounded walks, then used to produce the simultaneous phase controls. The intermediate active-region conventions differ. |
