# Extensions of Katznelson's Question and a hierarchy of recurrence properties

Lean formalization of the [95-page paper, 23 December 2026](https://github.com/Sohail-Farhangi/Math/blob/eb6307166b838676fe4e5a24a4180fb3a79bb332/Separating%20Recurrence%20Properties/Extensions_of_Katznelsons_Question_and_a_hierarchy_of_recurrence_properties.pdf). Submitting contributor: Sohail Farhangi. Formal proofs produced by OpenAI Codex. The certificate is for review; it does not claim independent review, third-party certification or acceptance by a registry.

Open the [modular project](LeanPool-Palomar/) for navigation or [Standalone](Standalone/) for a single proof file. These are independent Lake projects. Do not import the two versions together.

## Main results

Read the [four statements](LeanPool-Palomar/Palomar/Challenge.lean) first, followed by their [proofs](LeanPool-Palomar/Palomar/Solution.lean). The statement file gives propositions rather than declarations with missing proofs. It uses the mathematical definitions and supporting results in this project.

| PDF | Lean proof | Expanded test | What the same set of times does |
|---|---|---|---|
| Theorem A (p. 5) | [`Submission.articleA`](LeanPool-Palomar/Palomar/Solution.lean#L25) | [Read A](LeanPool-Palomar/Index.lean#L611) | Passes nilsystem point tests, even for finite lists of polynomial times. Fails the four-translate test on a strictly ergodic rank-two extension and on a strictly ergodic binary system. |
| Theorem B (p. 7) | [`Submission.articleB`](LeanPool-Palomar/Palomar/Solution.lean#L28) | [Read B](LeanPool-Palomar/Index.lean#L652) | For each n ≥ 1, passes multiple admissible generalized-polynomial tests up to distal rank n. Fails single recurrence at exactly n + 1, both topologically and measurably. |
| Theorem C (p. 8) | [`Submission.articleC`](LeanPool-Palomar/Palomar/Solution.lean#L31) | [Read C](LeanPool-Palomar/Index.lean#L681) | Passes distal multiple recurrence, including prescribed-point tests at linear multiples. Fails single recurrence on a strictly ergodic zero-topological-entropy system, with uniform rigidity and weak mixing of the invariant probability. |
| Theorem D (p. 9) | [`Submission.articleD`](LeanPool-Palomar/Palomar/Solution.lean#L34) | [Read D](LeanPool-Palomar/Index.lean#L713) | For each nonempty closed set P of binary profiles, forces at least as many ergodic measures as points of P in any minimal witness. One binary witness realizes the topology of P. |

The expanded tests are Lean examples derived from the full theorems. They spell out the return conditions, rather than adding hypotheses. Start there to compare the quantifiers with the paper.

The updated names are **`Submission.articleA` through `Submission.articleD`**, in the namespace `Katznelson`. The 145 previous indexed names are retained. In particular, the old `Katznelson.theoremB` concerns the parameter space (now D), not the new rank theorem. The challenge file does not import any of the four final answer modules.

After building both targets of the modular project as shown below, use this in a Lean file:

```lean
import Palomar.Solution

#check Katznelson.Submission.articleA
#check Katznelson.Submission.articleB
#check Katznelson.Submission.articleC
#check Katznelson.Submission.articleD
```

The single-file project uses `import Katznelson` instead. In the modular project, `Palomar.Solution` is the entry point for all four results together.

[Full verification index](VERIFICATION.md) · [Signature checks](LeanPool-Palomar/Index.lean) · [Axiom audit](LeanPool-Palomar/Audit.lean) · [Proof dependencies](LeanPool-Palomar/Reach.lean) · [Statement metadata](LeanPool-Palomar/formalization.yaml)

The index maps 361 distinct public declarations to the paper, including definitions, examples and alternative forms of results. This is **not** a claim that the paper contains 361 theorems. The PDF has 41 numbered proved results, including Theorems A–D and the appendix lemmas. Conjectures 1.2 and 29.1 are recorded as proposition definitions, not asserted; historical reports and the bibliography are not independent theorem targets.

## Running the checks

For the modular proof, start in [LeanPool-Palomar](LeanPool-Palomar/). Use elan, Lean 4.36.0-rc1 and the supplied lockfile. The first command may download a large Mathlib cache. A short checkout path is helpful on Windows. Do not use `lake update` to change the locked revisions.

```sh
lake exe cache get
lake build Katznelson Palomar.Solution
lake env lean -DwarningAsError=true Index.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Reach.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

* `Index.lean` checks 361 names using ordinary imports, prints 87 axiom reports, then derives the four headline statements in expanded notation. See the final examples in that file to read the quantifiers, simultaneous intersections, exact covers and failed returns directly.
* `Audit.lean` checks transitive axiom dependencies for **every** project declaration, including private declarations. It allows only `propext`, `Classical.choice` and `Quot.sound`.
* `Reach.lean` checks that all 42 alignments for the 41 numbered results (two for Lemma 16.2) and the four headline interfaces are theorems. It traverses their project dependencies, including private proofs, and rules out dependence on the conjecture statements and the earlier conditional route to §21.5.
* `Replay.lean` starts with external imports only and replays the project kernel declarations in dependency order. It checks that all 2,448 modules are accounted for and all indexed targets are present. It rejects new axioms and unexpected unsafe or partial declarations. As with Lean’s own replay, compiler-only implementations are not proof constants.

From that same modular project, `lake env leanchecker --fresh -v Palomar.Solution` also replays the dependencies. This slower check uses Lean’s bundled checker. Keep the audit above: kernel replay alone does not restrict which axioms a proof may use.

For the single-file version, start in [Standalone](Standalone/) and run:

```sh
lake exe cache get
lake build Katznelson
lake env lean -DwarningAsError=true Index.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Reach.lean
lake env leanchecker -v Katznelson
```

An additional check, `lake env leanchecker --fresh -v Katznelson`, also replays dependencies. It takes substantially longer. The single-file source is large; the GitHub text viewer may require a local download. For line-by-line inspection prefer the modular links.

After both builds, run the following from `LeanPool-Palomar/` to compare the two compiled interfaces. The explicit paths keep the environments separate.

```sh
lake env lean -DwarningAsError=true --run Compare.lean .lake/build/lib/lean ../Standalone/.lake/build/lib/lean
```

The comparison checks kernel conversion of the indexed statements and the wider public interface, including the bodies of the definitions involved. To check only the index and its dependency closure, insert `--indexed-only` immediately after `Compare.lean`. It does not require the same proof term in both builds. See [VERIFICATION.md](VERIFICATION.md) for the details.

## Page concordance

Entries use the namespace `Katznelson`. A link selects a theorem or one of several component statements. See the full index for the remaining components. For the additional near-half example see [`Correspondence.Kriz.section1_1`](LeanPool-Palomar/Revision/XKZExample.lean#L15).

| PDF | Direct Lean entry point | Scope |
|---|---|---|
| Proposition 1.1 (p. 4) | [`three_colors`](LeanPool-Palomar/Katznelson/Character.lean#L56) | One character and a strict 1/3 test. The cover consequences for at most three sets include the translates of a single set. The proof is included even though the paper cites it. |
| Theorem A (p. 5) | [`Revised.fullA`](LeanPool-Palomar/Revision/XNSynthesis.lean#L16) | One set of positive multiples of four, the distal and binary obstructions together, and polynomial point tests. Includes chromatic number four, common word frequencies and the two corollaries of §13. |
| Theorem B (p. 7) | [`Revised.paperB`](LeanPool-Palomar/Revision/PaperRank.lean#L25) | For each positive n, one set for all lower-rank measurable and open tests. Both the topological and measurable ranks of the strictly ergodic obstruction are exactly n + 1. See also (14.1). |
| Theorem C (p. 8) | [`Revised.paperC`](LeanPool-Palomar/Revision/PaperDistal.lean#L18) | One set for all distal measurable and open tests, prescribed points at linear multiples and the jointly intersective criterion. A single strictly ergodic, uniformly rigid, weakly mixing witness of zero topological entropy. |
| Theorem D (p. 9) | [`Revised.theoremD`](LeanPool-Palomar/Revision/Boundaries.lean#L13) | Every nonempty closed parameter set. An injection into the ergodic probabilities of any minimal obstruction and a homeomorphism for the particular binary witness. |
| Proposition 2.1 (p. 10) | [`dictionary`](LeanPool-Palomar/Katznelson/Dictionary.lean#L91) | Equivalence of topological, syndetic-difference and chromatic recurrence; also fixed-colour and complement formulations. |
| Lemma 2.2 (p. 11) | [`coding`](LeanPool-Palomar/Katznelson/Coding.lean#L92) | Binary coding of a nonreturn, including the finite translate cover with the null-boundary hypothesis for the measure-preserving coding. |
| Proposition 3.1 (p. 13) | [`folner`](LeanPool-Palomar/Katznelson/Folner.lean#L13) | A basic Bohr neighbourhood minus the difference set has upper Banach density zero. The interval supremum precedes the limsup. |
| Corollary 4.1 (p. 17) | [`exact_minima`](LeanPool-Palomar/Katznelson/TheoremA.lean#L22) | Sharp minima for the two finite-dimensional tests, including the boundary cases in the dimension. |
| Lemma 5.1 (p. 17) | [`Flag.free_directions`](LeanPool-Palomar/Katznelson/Vertical.lean#L44) | At the prescribed point, the same real plane of codimension at most the Lie dimension works in every positive tail. |
| Lemma 5.2 (p. 18) | [`Flag.catalogue`](LeanPool-Palomar/Katznelson/Catalogue.lean#L41) | A countable catalogue of compact families with arbitrary repetitions. The dilated test is contained in the prescribed neighbourhood (5.1). |
| Lemma 6.1 (p. 19) | [`CentralShift.printed6_1`](LeanPool-Palomar/Revision/XPGRotations.lean#L19) | The Euclidean supremum in (6.1) and the real subspace condition (6.2) hold on a common open set. The underlying construction gives the uniform margin δ/2. |
| Proposition 6.2 (p. 20) | [`CentralShift.printed6_2`](LeanPool-Palomar/Revision/XPGPeriodic.lean#L16) | One periodic sphere-valued word for the whole compact parameter family. Equations (6.3)–(6.6) include both divisibilities, the bounds on the finite set, slow motion and rotation. |
| Lemma 7.1 (p. 21) | [`FiniteRotation.interpolation_circle`](LeanPool-Palomar/Katznelson/CircleInterpolation.lean#L11) | Interpolation on the circle, both divisibilities and the prescribed finite window, with integer exponents. |
| Lemma 8.1 (p. 23) | [`FiniteRotation.prescribed_repair`](LeanPool-Palomar/Katznelson/Displacement.lean#L11) | Correction in the real covering space before reduction modulo periods. At most d scalar coordinates are reset. |
| Lemma 9.1 (p. 24) | [`FiniteRotation.Table.heights_near`](LeanPool-Palomar/Katznelson/HeightsNear.lean#L14) | All sufficiently large table sizes, the lower bound on P, logarithmic norm bound, fourth-root threshold and consistent heights on equivalent lifts. |
| Lemma 11.1 (p. 27) | [`CentralShift.printed11_1`](LeanPool-Palomar/Revision/XPGSphere.lean#L24) | A central element of order p(p+1) on a product of two special unitary groups. The continuous two-sphere map has the stated strict Euclidean supremum bound. |
| Lemma 11.3 (p. 28) | [`CentralShift.printed11_3`](LeanPool-Palomar/Revision/XPGIsometry.lean#L41) | An equivariant map into a product of special unitary groups. Entries outside the central support are identically the identity. |
| Lemma 12.1 (p. 29) | [`CompactGrid.printed12_1`](LeanPool-Palomar/Revision/XPGSpacer.lean#L15) | A continuous slow path on the circle and a coupling for every translate of the grid. The joint law uses the uniform index and Haar marginals. |
| Corollary 13.1 (p. 31) | [`Revised.cor13_1`](LeanPool-Palomar/Revision/XNSame.lean#L24) | Uniform recurrence, uniform word frequencies and gaps at most four, together with nil-Bohr exceptions and a Bohr neighbourhood with null exceptional part. |
| Corollary 13.2 (p. 32) | [`Revised.cor13_2`](LeanPool-Palomar/Revision/XNSame.lean#L52) | A syndetic 2-large set of chromatic number eight and a strictly ergodic obstruction with a clopen eight-translate cover. |
| Lemma 14.1 (p. 33) | [`CentralShift.printed14_1`](LeanPool-Palomar/Revision/XPGGraph.lean#L17) | Two directed graphs of the required chromatic size and a continuous sphere map, including the ordered actions in (14.2) and the central neighbourhood form (14.3). |
| Lemma 16.2 (p. 37) | [`Lifting.printed16_2_graph`](LeanPool-Palomar/Revision/XLGraph.lean#L15)<br>[`Lifting.printed16_2_cyclic`](LeanPool-Palomar/Revision/XLCyclic.lean#L26) | Both lifting statements, for sequences of labelled graphs and for powers. The cyclic proof uses only the simultaneous divergent subsequence hypothesis. |
| Lemma 17.1 (p. 46) | [`CentralShift.printed17_1`](LeanPool-Palomar/Revision/XPGIsometry.lean#L31) | Every angle in turns, finite central order explicit, and the Euclidean norm in two complex coordinates. |
| Lemma 19.1 (p. 52) | [`Sampler.lemma19_1`](LeanPool-Palomar/Revision/HaarPhase.lean#L12) | A continuous sphere map with the required uniform Haar integral approximation on the prescribed finite family. |
| Lemma 19.2 (p. 53) | [`Sampler.printed19_2`](LeanPool-Palomar/Revision/XGExact.lean#L14) | One map, one denominator and one finite set for all the geometric tests and rotations, with the two additional uniform estimates (19.6)–(19.8). |
| Proposition 20.1 (p. 56) | [`Lifting.skew_proposition20_1`](LeanPool-Palomar/Revision/RTheoremC.lean#L43) | Every motion in the closure of powers is good for each ergodic distal tower. Definition 16.1 is also checked using the printed rounding convention. |
| Proposition 20.2 (p. 57) | [`ZeroCase.Record.proposition20_2`](LeanPool-Palomar/Revision/Prescribe.lean#L19) | Approximate an arbitrary prescribed motion while returning the chosen point of an unrelated distal system. The sequence is strictly increasing. |
| Proposition 21.1 (p. 58) | [`Lifting.Averaging.finite_weight_21_1`](LeanPool-Palomar/Revision/XSFinite.lean#L17) | A single finitely supported probability on a translated window for any finite list of tests, with arbitrary integer polynomial constants and complex L∞ inputs. The ordinary limits are in L². |
| Lemma 21.2 (p. 59) | [`Lifting.Averaging.finite_weight_21_2`](LeanPool-Palomar/Revision/XSCommon.lean#L16) | One finitely supported probability on the original window, real and complex forms, with the projection onto the second generator’s fixed vectors. |
| Proposition 21.3 (p. 63) | [`Square.proposition21_3`](LeanPool-Palomar/Revision/Square.lean#L23) | The strictly ergodic distal two-torus example with second coordinate exactly 1/2 at every positive square and a neighbourhood missed at all those times. |
| Lemma 22.1 (p. 65) | [`Archive.cross`](LeanPool-Palomar/Katznelson/Cross.lean#L73) | Separation of the two limiting graph relations under nonrecurrence. |
| Proposition 22.2 (p. 66) | [`force`](LeanPool-Palomar/Katznelson/Rectangles.lean#L116) | Under the stated diagram hypothesis, every specified weak limit has the required support. This yields the cardinal bound. Theorem D supplies its own diagrams. |
| Lemma 24.1 (p. 70) | [`Carry.carry_test`](LeanPool-Palomar/Katznelson/CarryRoute.lean#L106) | The carry test, low and high digits, quiet extra positions, and the signed and absolute separation of records. |
| Lemma 25.1 (p. 74) | [`Routing.color_lemma`](LeanPool-Palomar/Katznelson/RouteColor.lean#L19) | The finite-cutoff colour and decoding conclusions, uniform in the integer being coloured. |
| Lemma 27.1 (p. 78) | [`Routing.Layout.read_limit`](LeanPool-Palomar/Katznelson/RouteRead.lean#L21) | Reading the profile for an invariant law having the stated almost-sure eventual profile. The hypothesis is not an assumption of the final prescription theorem. |
| Corollary 28.1 (p. 80) | [`Revised.corollary28`](LeanPool-Palomar/Revision/Boundaries.lean#L26) | All three separations for the displayed profiles and schedules. The countable boundary includes the limit point and the last obstruction forces continuum cardinality. |
| Proposition 29.2 (p. 81) | [`TailBound.proposition29_2`](LeanPool-Palomar/Revision/Proposition29.lean#L17)<br>[`TailBound.zero_iff`](LeanPool-Palomar/Revision/Proposition29.lean#L32) | For each n, one system of zero measure-theoretic entropy and one positive-measure event work for all nonempty configurations of size at most n. Each new intersection has measure at most that of the original. Includes the binary version and the density-test equivalence. |
| Lemma A.1 (p. 82) | [`Sphere.cyclic_sphere`](LeanPool-Palomar/Katznelson/Sphere.lean#L38) | A power of the prescribed order via a direct homotopy; the complex-coordinate formulation is included. |
| Lemma B.1 (p. 83) | [`Hamming.uniform_exception`](LeanPool-Palomar/Katznelson/Hamming.lean#L43) | Uniform exception budget for every admissible prime, colour count and dimension, by finite cochains. |
| Lemma C.1 (p. 85) | [`Switches.simultaneous`](LeanPool-Palomar/Katznelson/LocalLemma.lean#L17) | The simultaneous local construction, both conditional rarity estimates, motion controls, and the common-band spectral and independence bounds. |

## How to read the proofs

A distance is a natural number. The recurrence predicates test positive distances, and every set constructed in A–D excludes zero. An action has integer times. `Paper.Mixtures.continuum` proves the observation in §1.2: two distinct invariant probabilities give an injection of [0,1] into the invariant probabilities. [`System`](LeanPool-Palomar/Katznelson/Dynamics.lean#L13) records the action law and continuity; [`Paper.action`](LeanPool-Palomar/Katznelson/Generator.lean#L12) and the lemmas about its generator relate this representation to the powers of a homeomorphism. In particular, [`Paper.ergodics`](LeanPool-Palomar/Katznelson/Generator.lean#L85) takes the subspace of Borel probability measures satisfying Mathlib’s `Ergodic` predicate. The topology on probabilities is weak convergence.

### A. One set, two obstructions

The most inclusive statement is `Katznelson.Revised.fullA`, in `Revision/XNSynthesis.lean`. The two existential variables preceding all its conclusions are the set of distances and the binary system. The rank-two statement is about a separate compact group extension, **not** about the binary coding. Expand [`Revised.RankTwoWitness`](LeanPool-Palomar/Revision/TheoremA.lean#L25) in `Revision/TheoremA.lean`: the transformation has the form (x,g) ↦ (x+1,A(x)g) on an inverse limit of finite cycles times SU(p) × SU(p+1). The code proves exact topological rank, not just the existence of a presentation of height two. Both covers use precisely the inverse iterates numbered 0, 1, 2, 3. In the binary case the set is the clopen one-cylinder. The lower bound for three translates follows from `three_colors` and `Paper.three_cover`.

* [`NilReturns`](LeanPool-Palomar/Katznelson/NilGeometry.lean#L16) tests a specified point in a translation on a compact quotient of a finite-dimensional nilpotent Lie group by a discrete subgroup, including disconnected groups and spaces. It does not assume that the point is transitive. `Steps.nil_iff_arithmetic` identifies this with [`NilBohr.NilBohrRecurrent`](LeanPool-Palomar/NilBohr/Definitions.lean#L81). [`Revised.PolynomialReturns.FullNil`](LeanPool-Palomar/Revision/XNAll.lean#L14) includes a finite list of possibly different systems, points, open sets and integer-valued polynomials on the integers, with zero constant term. The same infinitely many positive parameters work simultaneously.
* The geometric route through §§5–6 is verified separately. The free directions work in every positive tail at the given point. The catalogue treats compact parameter families. The torus map has a **uniform** bound on an open set meeting the projection of every required real subspace. In Proposition 6.2 the finite set and the periodic word are independent of the member of the family. For Remark 6.3 see `Flag.remark6_3`: finite order precludes a dense cyclic subgroup when the dimension is positive. The construction of A itself schedules arithmetic complexity. Consequently, not every checked lemma needs to occur in the dependencies of the headline theorem.
* In §§7–10 the finite construction uses sign tables, product interpolation weights and estimates for small balls in place of the Gaussian draw. The subspace repair is performed before passing to the quotient. The heights on real lifts agree on equivalent representatives. The unit quaternions in the construction carry the ordinary chord metric: `CentralShift.dist_rot` verifies the conversion to two complex coordinates including the scalar action.
* The central element acts by an approximate antipode on the two-sphere. In Lemma 12.1 the joint probability has both the uniform grid-index marginal and Haar marginal. Remark 11.2 is a separate obstruction for the direct antipodal action, not a second construction. Corollary 13.1 is stated for every point of the resulting subshift; it retains both the recurrent exceptions and the null upper Banach density assertion. Corollary 13.2 uses the product with a two-point space and a clopen cover by eight consecutive inverse translates.

### B. The two ranks

Start with `Revised.paperB` in `Revision/PaperRank.lean`. On the topological side, [`Drive.RankLE`](LeanPool-Palomar/Revision/Rank.lean#L29) starts at a point and uses a continuous invariant metric on each fibre of an equivariant surjection. [`Drive.ExactRank`](LeanPool-Palomar/Revision/Rank.lean#L35) also excludes the preceding rank. `Stack.Star.equation14_1` gives the actual supremum test and the avoided ball, on the same system as the rank assertions. This is stronger information than the existence of an unrelated obstruction.

On the measured side, [`Lifting.Process`](LeanPool-Palomar/Revision/UProcess.lean#L16) records a probability space and a measure-preserving integer action. [`Process.Part`](LeanPool-Palomar/Revision/UProcess.lean#L34) intersects the starting event with **all** the inverse images; [`AdmissibleReturns`](LeanPool-Palomar/Revision/UHeight.lean#L28) requires a strictly positive intersection for arbitrarily large times. [`Witness.Admissible`](LeanPool-Palomar/Witness/Times.lean#L24) in `Witness/Times.lean` is the inductively generated ideal with the interior-offset floor rule, not the class of all generalized polynomials vanishing at zero. The two-cycle test in the introduction explicitly rules out the latter replacement.

The formal definition of a compact step uses the skew-product model described in §1. A compact metrizable group with its Haar probability acts by left multiplication depending measurably on the base. [`BasedStep`](LeanPool-Palomar/Revision/YTBase.lean#L14) takes a measure-preserving equivariant image **over that base**. `Lifting.One.generator_iff` shows that this is equivalent to the corresponding condition for a single generator, even when the multiplier is specified only almost everywhere. The proof includes negative times. For a transitive compact group action with invariant fibre probability, `Lifting.One.haar_orbit` proves by two applications of Fubini that the orbit map sends Haar probability to that law. `Lifting.One.homogeneous` composes the resulting skew cover with the supplied homogeneous model. The equivariance and base identities need hold only almost everywhere; the cover itself need not be ergodic. [`CompactHeight`](LeanPool-Palomar/Revision/XRHeight.lean#L14) additionally requires the closed span of finite invariant modules over the base to be all of real L² at each step. [`compact_height_iff`](LeanPool-Palomar/Revision/XRHeight.lean#L19) proves that adding this condition to the model does not change height. The construction does not use an axiom identifying an arbitrary abstract spectral condition with a skew model.

For a nonergodic law, [`Mixture`](LeanPool-Palomar/Revision/XI2Measure.lean#L14) requires the component integral identity on every measurable event. An individual tower is included by `self_mix`. For the upper rank bound of the witness the proof supplies the tower, its actual factor maps and relatively discrete spectrum. The lower bound excludes even a mixture of the lower-rank towers. The ergodicity convention on a process is the positive-intersection test for a pair of positive events; for the witness the conclusion also uses Mathlib’s `Ergodic`.

### The common lifting argument

`Expressions.Printed.printed_iff` translates Definition 16.1 between two forms. One uses a neighbourhood filter, integer parameters and a centered-expression grammar. The other uses positive natural parameters, a finite list of explicit phases, and the paper’s choice at a rounding tie. Negating the argument and the rounded expression interchanges the tie conventions. The equivalence is for the generated classes, **not** an identity of the two rounding functions.

In (16.1) the finite index set carries a weight. Every nonzero off-diagonal matrix entry runs from a lower to a higher weight, so ordering indices by weight gives the lower unitriangular form. The identities are expressed by two nested eventual quantifiers; the test on the second variable may depend on the first. For (16.2)–(16.8) the proof passes to limiting fibre motions and handles their effect on the rows. The final two interfaces in `Revision/XLGraph.lean` and `Revision/XLCyclic.lean` apply to a skew covering of the extension. They do not assume that a small fibre displacement by itself gives a positive intersection. The graph statement uses the edges in the specified order. The cyclic statement obtains a strictly increasing subsequence from divergent positive powers.

### C. What the one set tests

Read `Revised.paperC` in `Revision/PaperDistal.lean`. At a successor stage in [`JoinedTower`](LeanPool-Palomar/Revision/XI2Tower.lean#L18) the map to the preceding factor is part of the data. At a limit the earlier factors are countable and directed, and their events **generate** the sigma algebra modulo null sets. No claim that the union of the sigma algebras is already the full sigma algebra is used. `Lifting.joined_of_distal` handles ergodic laws of minimal topologically distal systems.

The measurable and open conclusions permit the starting point to vary. The prescribed-point conclusion permits integer multiples but not a general polynomial in place of the time. In fact [`JointPointwise`](LeanPool-Palomar/Revision/XCTracks.lean#L13) allows countably many specified systems and points along a common increasing sequence. `Square.proposition21_3` gives the obstruction to replacing the time by its square even with no restriction on positive times.

The zero-entropy conclusion concerns Mathlib’s open-cover entropy on the whole compact space. The homeomorphism, its unique probability and the nonreturning open set occur in one existential statement. [`ZeroCase.Sections.StrictObstruction`](LeanPool-Palomar/Revision/XUWitness.lean#L19) includes ergodicity of the square with the product measure, not only an eigenvalue test. In `ZeroCase.Window.equations` the same record satisfies the five estimates in the opening of §19. The estimates for the compact families in (19.6)–(19.8) are separately available as `Sampler.printed19_2`.

### §21. Common weights and joint roots

The public interfaces `Lifting.Averaging.finite_weight_21_1` and `finite_weight_21_2` use one finite subset of the integers and nonnegative coefficients summing to one. No different coefficient vector is chosen for a second test. Internally a finite probability may have repeated time labels. `Weight.as_sum` collects them without changing any average, and `Weight.Ordinary.display` makes the normalization by M and the sum from 1 to M explicit. Complex inner products in Mathlib are linear in the second variable, so the indicator is written first in `Positive.ordinary_positive`.

In the notation of §21, `returns C i` is V at rank i + 1. The strict bound on the supremum is `returns_exact`, using `deviation_max`. The theorem `windows` verifies (21.1)–(21.2) for those concrete windows, together with `Windows.complex_turn`; `inside` checks the inclusion in S after translating by one.

`Plane.of_pair` forms the action of two commuting invertible probability-preserving maps. `Joint.step_homogeneous` and `Joint.limit_of_generated` are entry points for the two kinds of tower stage. Only joint ergodicity of the base is required in the successor argument. Although the Hilbert space argument uses real linear isometries, `Plane.projected` proves that the result of projection is B-invariant almost everywhere and the residual has **complex** inner product zero with every invariant vector. It tests real orthogonality against both g and ig.

There are several logically separate arguments in the source. `Walsh.uniform` treats uniformity in the starting point of the averaging interval. `Joining.equation21_4` records the relation between scalar products on the path space and the shifted polynomial words. For the placement result, `Revision/YPlacement.lean` uses the compact tower of the host and the zero-mean reduction. For the conclusion on joint roots, `Revision/YBJoint.lean` proves both implications. The earlier conditional route in `Revision/AYResult.lean` is **not** the assertion used to close the proof. The file `Reach.lean` tests this by tracing the kernel declarations.

Here `JointRoot F` quantifies over every positive modulus and asks for one residue that works for all polynomials in the list. It does not require a common integer zero. The criterion `Works S F ↔ JointRoot F` concerns open-set returns in every minimal distal system, for the **same** S as in C. It is not a pointwise assertion. The scalar positivity statement in the guide to §21 concerns indicators of nonempty open sets in minimal distal systems, not every case of the polynomial Szemerédi theorem.

### D. Prescribing the ergodic probabilities

The theorem is `Revised.theoremD` in `Revision/Boundaries.lean`. Profiles are Boolean sequences indexed from zero. `Nonempty (P ↪ ergodics T)` is a statement about cardinality. No continuity of the injection is asserted. The second part instead gives a homeomorphism between P and the ergodic probabilities of the binary system constructed in the proof. In particular, the pointwise topology of the parameter set is matched to the weak topology on the latter space.

The argument in §22 uses a compact face of invariant probabilities to obtain the ergodic law with the required weak-limit support. `Paper.forced_support` treats every qualifying subsequence. The diagram is an explicit hypothesis of this intermediate result; it is constructed before applying the final conclusion. For the printed examples, the first two batches are unused, the active roles are retained, and `Revised.corollary28` uses the actual finite, converging-sequence and Cantor parameter sets. It is not enough for this assertion to prescribe an unrelated collection of systems with those cardinalities.

For §§23–25 start with `RouteBlock`, `RouteFleet` and `RouteDiagram` in `Katznelson/`. The question at zero-based position i is v₂(i+1), with questions numbered from zero. For the general construction batch n has n+1 slots, filled in reverse order. For the printed schedule, `PrintedArchive` keeps the lower-bound diagrams and `PrintedSets` passes nonreturn to the smaller set. The numerical realization is slightly different: the structural digit at rank ℓ contributes its quotient by 128 times one generator for its high vertex and all earlier masks. Summing the contributions of higher ranks and the projections of the randomizing digits permits a low increment of one, without a condition on the prime factors of the radices. `GrayDigit` provides a reflected enumeration for the carry tags. `RouteCompare` and `RouteAddress` supply the cutoff comparisons used in `RouteColor`.

For §§26–28 the proof compares finite blocks instead of taking limits of all the hidden quaternion coordinates. The `Match` files turn couplings into permutations by Hall’s theorem, with a bound on the defect, and prove that the signed-coordinate walls are Haar null. The `List` files handle the randomizing digits, incoming rotations and rounding. One permutation works for every low position, although the exceptional set may depend on that position. `Refresh.moments` verifies the finite averaging condition. Beware the numbering: the inherited `Katznelson.theoremB` is a statement about the number of measures, **not** Theorem B of the 95-page version. Use `Katznelson.Submission.articleD` for the current theorem.

For the opposite-wrap issue in Lemma 24.1, compare `CarryInk`, `CarryRoute`, `CarryOne` and `CarryPair` (in the inherited sources the lemma number in a comment is 16.1). A tag has four vectors of ten coordinates in ℤ/11ℤ. In `Carry.account` the correction from unintended places meets at most four coordinates per vector when the initial incoming carry is zero. `Carry.two_records` treats the two structural types separately. For the low digits, `Carry.low_pair` first uses the larger scale, at which the smaller move affects at most one coordinate. The larger move is then known to be free of carries and away from the thin end strips, so it affects at most one coordinate at the smaller scale. This rules out the remaining wrap there. The final conclusion `Direct` in `Carry.carry_test` gives the individual digit and quotient equalities, not just cancellation of the total carry.

### §29. Which entropy is zero?

In `TailBound.proposition29_2` the integer n is fixed **before** the new system is chosen. Its one event D has positive measure and its intersection measure is at most the original one for every finite set of at most n times, with no bound on the diameter. The direction matters: positivity in the new system implies positivity in the original one. See also `TailBound.Symbols.binary29_2` and the normalized finite-observation entropy criterion `TailBound.Symbols.rate_zero_iff`.

`Correspondence.patterns_iff` includes the unrestricted positive-upper-Banach-density formulation and does not require bounded cardinality. `Correspondence.bounded_patterns` combines it with the measure-entropy reduction. Neither result asserts minimality or zero **topological** entropy of the new system. In particular, this is not a proof of Conjecture 29.1.

### Statements left open by the article

The definitions [`Paper.Threshold.conjecture1_2`](LeanPool-Palomar/Revision/XTThreshold.lean#L24) and [`Paper.Configurations.conjecture29_1`](LeanPool-Palomar/Revision/XTTest.lean#L21) do not provide proofs or introduce axioms. In §1.6, having fewer ergodic probabilities than profiles is expressed by the absence of an embedding from the profile set into the space of ergodic probabilities. `lower_bound` and `finite_consequence` are conditional. `singleton` is unconditional: every nonempty compact metric system has an ergodic law, so the positive requirement is vacuous there, and the binary witness comes from the prescription theorem.

In §29, the test classes on both sides consist only of minimal systems. `block_translate` identifies a translated intersection with the inverse image of the original one. `pairs_iff` and `pair_test` verify the reduction to ordinary single recurrence. The statement `single_specialization` has the general conjecture as a hypothesis. None of this deduces the topological conjecture from Proposition 29.2.

### Finite and local arguments in the appendices

For Appendix A see `Sphere.cyclic_sphere` and the complex-coordinate version `Paper.cyclic_complex`. For Appendix B follow the files `Cochain` → `Prism` → `Contracts` → `Chart` → `Descent`, then the array argument in `Wall` through `Hamming`. The discrete argument proves the lemma used here, not Dold’s theorem in general.

In Appendix C, `Switches.simultaneous` supplies one `Kit` and a `Channel` per index. Read `Slide`, `Push` and `Lift` together with `Kit.high`, `Kit.high_rev` and `Kit.protected_step` for orientations and endpoint guards. Angles use `crest`, the maximum of earlier statuses or zero. A clipped cutoff peaks at the first status at least 3/2. Unit phases are stored in the circle and act by `Spin.rot`; `spin_dist` is the chord identity. The conditional rarity estimates are finite-count inequalities over arbitrary subsets of the conditioning event. `Channels.product_result` accepts any upper bound on the participating tolerances, including their maximum. The formal proof uses translated probes and counts compressed walks instead of invoking a local lemma.

### Introductory examples and historical inputs

The checks of §§1–4 include the one- and three-distance examples, the two finite-dimensional colour bounds, the nilpotency-step distinction, and the two-cycle exclusion for a generalized polynomial. `Lifting.Times.product` proves admissibility of t⌊αt⌋; the multiplier t matters. The explicit polynomial-band argument checks the positive recurrence statements and the failure on the higher skew shift. A failed prescribed-point test and a failed multiple intersection are distinct statements here.

`Correspondence.correspondence` proves both directions of the single-distance density criterion. `Correspondence.half` bounds the density of an independent set for any positive forbidden distance by 1/2. `Correspondence.survives` starts from an independent set with the stated symmetric density, and produces an ergodic shift witness retaining the near-half inequality. The transfer also occurs inside a complete proof of the example; the independent set is **not** an input to `Correspondence.Kriz.section1_1`.

The argument in the `Revision/XKZ*` files gives a separate construction of the near-half example recalled from Kříž [50]. It uses the following steps:

1. Use the binary case of Appendix B. Almost opposite words have different majorities except close to the middle layers. A finite counting argument chooses a mask so that the near-ties are rare. Encode the words by integers with widely separated place values. A guard interval controls carries; for each position at most one of the available offsets of each digit is bad.
2. Add a new binary colouring by parity. The new distances are multiples of the old period. The new colour is unchanged under the old shifts at the retained positions. These two properties make all of the required sign changes hold at once. The colour bound increases, while the loss on any finite window stays below the same strict budget.
3. On a fixed finite window only finitely many differences matter, so one stage sees every relevant distance of the infinite union. The larger sign class is independent and covers nearly half the window. The selected class may depend on the window.
4. Take a weak limit of the resulting orbit laws on the shift of independent sets. Maximize the one-cylinder mass by an ergodic law. Use `Lifting.Generic.scalar` in both time directions to choose one point whose density on [−N,N] converges, subtracting the duplicated origin. The proof then passes to the actual orbit closure of this point. It retains the mass bound and gives empty intersections for every forbidden distance. No minimality of this nonrecurrence witness is claimed.

The conclusion concerns neighbourhoods of **zero** in the difference-set formulation. It does not purport to prove Griesmer’s exclusion of all translates of Bohr neighbourhoods.

## Dependencies, credits and scope

This project uses Lean 4.36.0-rc1, [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6) and its locked dependencies. There is no import from a separate recurrence certificate at build time. The source tree includes the following unchanged files from [Lean-Certificates at the recorded revision](https://github.com/Sohail-Farhangi/Lean-Certificates/tree/7c10689b35b373546f15478b77bc4911ca07b180/). All are rechecked in this package:

* 615 [Katznelson](https://github.com/Sohail-Farhangi/Lean-Certificates/tree/7c10689b35b373546f15478b77bc4911ca07b180/Extensions%20of%20Katznelson%27s%20Question%20and%20a%20hierarchy%20of%20recurrence%20properties/LeanPool-Palomar/Katznelson) modules from the earlier version of this certificate. The root import list is extended here.
* 208 modules from the [Alweiss–Farhangi nil-Bohr development](https://github.com/Sohail-Farhangi/Lean-Certificates/tree/7c10689b35b373546f15478b77bc4911ca07b180/2-Large%20Sets%20and%20Nil-Bohr%20Recurrence%20-%20A%20Disproof%20of%20the%202-Large%20Is%20Large%20Conjecture/LeanPool-Palomar/NilBohr).
* 300 [Szemeredi](https://github.com/Sohail-Farhangi/Lean-Certificates/tree/7c10689b35b373546f15478b77bc4911ca07b180/Furstenberg%20correspondence%20for%20countable%20monoids%20and%20IP-r-star%20Szemeredi%20for%20countably%20infinite%20groups/LeanPool-Palomar/Szemeredi) modules from the correspondence and multiple-recurrence formalization.
* 5 [Witness](https://github.com/Sohail-Farhangi/Lean-Certificates/tree/7c10689b35b373546f15478b77bc4911ca07b180/Multiple%20topological%20recurrence%20along%20generalized%20polynomials%20without%20measurable%20recurrence/LeanPool-Palomar/Witness) modules from the generalized-polynomial project: `Witness.Affine`, `Witness.Candidates`, `Witness.Core`, `Witness.Near`, `Witness.Times`.

The main new proofs are in `Revision/`. Do not load another copy of the reused modules in the same environment. The included source is distributed under [Apache 2.0](LICENSE).

The paper supplies historical attribution and references; the code need not follow its proof verbatim. For example, Proposition 1.1 is credited in the paper to the four-colour work, and is proved here. The independent-set example is due to Kříž; the proof also includes the ergodic transfer discussed by McCutcheon. For the interpolation example see [Griesmer, Proposition 2.3](https://arxiv.org/abs/2108.02190). The step example in §1.4 is related to [Frantzikinakis–Lesigne–Wierdl, Theorem 1.4](https://arxiv.org/abs/math/0503367).

For mathematical background to the polynomial arguments, compare [Bergelson–Leibman–Lesigne on intersectivity](https://arxiv.org/abs/0710.4862), Huang–Shao–Ye on [polynomial Furstenberg joinings](https://arxiv.org/abs/2301.07881) and [topological dynamical systems induced by polynomials](https://arxiv.org/abs/2301.07873). For the topology and induction methods compare [Qiu, Theorem 4.2](https://arxiv.org/abs/2202.08782) and [Qiu–Zhao, Theorem 4.6](https://arxiv.org/abs/1911.05435). See also [Austin’s coupling approach](https://arxiv.org/abs/1310.3219). These references explain context and proof ideas. The formal proofs do not import the assertions of these papers as axioms.
