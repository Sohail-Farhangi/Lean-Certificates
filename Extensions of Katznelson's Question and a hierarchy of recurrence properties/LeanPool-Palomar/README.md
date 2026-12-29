# Extensions of Katznelson's Question and a hierarchy of recurrence properties

**Lean certificate for the 100-page manuscript, 29 December 2026.** Submitting contributor: Sohail Farhangi. Formal proofs produced by OpenAI Codex. This is a local formalization for review, not a claim of third-party certification, mathematical peer review or registry acceptance.

The new point is a bound for **the same open set that fails to return**. The covers in A, B and C use inverse iterates 0 through 3; the binary witness in D uses 0 through 10. The argument also rules out three arbitrarily placed translates in B and C. For D the upper bound is not a claim of optimality.

The input PDF, `Extensions_of_Katznelsons_Question_and_a_hierarchy_of_recurrence_properties.pdf`, has SHA-256 `d7ebc3a1878a15294ef14aef5c7631daea49d6f70e3bae00f88a53e9bf9e12bb`. The [23 December PDF](https://github.com/Sohail-Farhangi/Math/blob/eb6307166b838676fe4e5a24a4180fb3a79bb332/Separating%20Recurrence%20Properties/Extensions_of_Katznelsons_Question_and_a_hierarchy_of_recurrence_properties.pdf) and [corresponding previous certificate](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties/tree/ad6fbee87f8639ff218f30ad956750fd4d2f56af) concern the **earlier 95-page version**. This commit does not distribute the new paper.

This is the modular Lake project. The [two-edition repository](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties) also contains the single-file project.

## Main results

Read the [four propositions](Palomar/Challenge.lean), followed by the [Lean proofs](Palomar/Solution.lean). The third column shows how to derive the cover, nonreturn and recurrence quantifiers from the formal statements. The time set is chosen before the universal tests.

| PDF | Lean proof | Expanded test | What the same set does |
|---|---|---|---|
| Theorem A (p. 5) | [`Submission.articleA`](Palomar/Solution.lean#L30) | [Read A](Index.lean#L912) | One set of positive multiples of four, the distal and binary obstructions together, and polynomial point tests. Includes chromatic number four, common word frequencies and the two corollaries of §13. |
| Theorem B (p. 7) | [`Submission.articleB`](Palomar/Solution.lean#L33) | [Read B](Index.lean#L953) | At every positive n, the same distances pass the lower-rank measurable and open tests. The strictly ergodic obstruction has topological and measurable rank exactly n + 1. Four consecutive translates of its missed open set cover; three arbitrary translates cannot. |
| Theorem C (p. 8) | [`Submission.articleC`](Palomar/Solution.lean#L36) | [Read C](Index.lean#L983) | One set for the distal measurable, open, linear pointwise and joint-root tests. One strictly ergodic, uniformly rigid, zero-entropy witness with weakly mixing law and a missed open set whose first four inverse translates cover. Four is optimal. |
| Theorem D (p. 9) | [`Submission.articleD`](Palomar/Solution.lean#L39) | [Read D](Index.lean#L1016) | Every minimal witness forces a cardinal lower bound. One binary witness realizes the prescribed space of ergodic probabilities up to homeomorphism. The one-cylinder has no forbidden return and covers in eleven consecutive inverse translates. |

The entry points are `Katznelson.Submission.articleA` through `articleD`. The underlying statements are [`Revised.fullA`](Revision/XNSynthesis.lean#L16), [`Stack.Clock.paperB`](Covers/Rank.lean#L42), [`Revised.paperC_four`](Covers/Distal.lean#L20) and [`Revised.paperD_eleven`](Covers/Boundary.lean#L11). The [challenge file](Palomar/Challenge.lean) does not import their solution modules. All 361 names from the preceding index remain available. In particular the older `Katznelson.theoremB` concerns the number of ergodic measures. The inherited `Revised.paperB`, `Revised.paperC` and `Revised.theoremD` do not state the new covers.

After building both targets of the modular project as shown below, use this in a Lean file:

```lean
import Palomar.Solution

#check Katznelson.Submission.articleA
#check Katznelson.Submission.articleB
#check Katznelson.Submission.articleC
#check Katznelson.Submission.articleD
```

The single-file project uses `import Katznelson` instead. In the modular project, `Palomar.Solution` is the entry point for all four results together.

[Full verification index](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties/blob/main/VERIFICATION.md) · [Signature checks](Index.lean) · [Axiom audit](Audit.lean) · [Proof dependencies](Reach.lean) · [Statement metadata](formalization.yaml)

The 510 distinct names in the index include definitions, examples and strengthened or alternate statements. The paper has 44 numbered proved results. Conjectures 1.2 and 30.1 and the uniform questions in Question 29.2 are recorded as propositions without proofs. The proved bounds and the singleton example are separate theorems.

### Comparing the two versions

The four theorem names have not changed. For the previous statements and proofs, use the [old challenge file](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties/blob/ad6fbee87f8639ff218f30ad956750fd4d2f56af/LeanPool-Palomar/Palomar/Challenge.lean#L42) and [old solutions](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties/blob/ad6fbee87f8639ff218f30ad956750fd4d2f56af/LeanPool-Palomar/Palomar/Solution.lean#L25). In this version:

* [B](Palomar/Challenge.lean#L52) and [C](Palomar/Challenge.lean#L69) both use [`Revised.FourOpen`](Revision/TheoremA.lean#L21). The union of the four preimages and all forbidden-return equations refer to a single U. The lower bounds [`ShortCover.optimalB`](Covers/Sharp.lean#L51) and [`ShortCover.optimalC`](Covers/Sharp.lean#L58) allow nonconsecutive translates.
* [D](Palomar/Challenge.lean#L83) uses `Fin 11` directly. See [`Eleven.Tempo.words`](Covers/Words.lean#L10) for the block formulation and [`Eleven.range_cover`](Covers/MinCover.lean#L13) for the two minima. The definitions [`Eleven.UniformFour`](Covers/MinCover.lean#L24) and [`Eleven.UniformFourConsecutive`](Covers/MinCover.lean#L28) state possible strengthenings, not conclusions of D.

## Running the checks

For the modular proof, start in this directory. Use elan, Lean 4.36.0-rc1 and the supplied lockfile. The first command may download a large Mathlib cache. A short checkout path is helpful on Windows. Do not use `lake update` to change the locked revisions.

```sh
lake exe cache get
lake build Katznelson Palomar.Solution
lake env lean -DwarningAsError=true Index.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Reach.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

* `Index.lean` checks 510 names using ordinary imports, prints 205 axiom reports, then derives the four headline statements in expanded notation. See the final examples in that file to read the quantifiers, simultaneous intersections, exact covers and failed returns directly.
* `Audit.lean` checks transitive axiom dependencies for **every** project declaration, including private declarations. It allows only `propext`, `Classical.choice` and `Quot.sound`.
* `Reach.lean` checks that all 45 alignments for the 44 numbered results (two for Lemma 16.2) and the four headline interfaces are theorems. It traverses their project dependencies, including private proofs, and rules out dependence on the conjecture statements, the two uniform four-cover questions and the earlier conditional route to §21.5.
* `Replay.lean` starts with external imports only and replays the project kernel declarations in dependency order. It checks that all 2,696 modules are accounted for and all indexed targets are present. It rejects new axioms and unexpected unsafe or partial declarations. As with Lean’s own replay, compiler-only implementations are not proof constants.

From that same modular project, `lake env leanchecker --fresh -v Palomar.Solution` also replays the dependencies. This slower check uses Lean’s bundled checker. Keep the audit above: kernel replay alone does not restrict which axioms a proof may use.

For the single-file version, start in [Standalone](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties/tree/main/Standalone) and run:

```sh
lake exe cache get
lake build Katznelson
lake env lean -DwarningAsError=true Index.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Reach.lean
lake env leanchecker -v Katznelson
```

An additional check, `lake env leanchecker --fresh -v Katznelson`, also replays dependencies. It takes substantially longer. The single-file source is large; the GitHub text viewer may require a local download. For line-by-line inspection prefer the modular links.

When both projects are side by side as on the main branch, run this from the modular directory after both builds to compare the two compiled interfaces. The explicit paths keep the environments separate.

```sh
lake env lean -DwarningAsError=true --run Compare.lean .lake/build/lib/lean ../Standalone/.lake/build/lib/lean
```

The comparison checks kernel conversion of the indexed statements and the wider public interface, including the bodies of the definitions involved. To check only the index and its dependency closure, insert `--indexed-only` immediately after `Compare.lean`. It does not require the same proof term in both builds. See [VERIFICATION.md](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties/blob/main/VERIFICATION.md) for the details.

## Page concordance

Entries use the namespace `Katznelson`. A link selects a theorem or one of several component statements. See the full index for the remaining components. For the additional near-half example see [`Correspondence.Kriz.section1_1`](Revision/XKZExample.lean#L15).

| PDF | Direct Lean entry point | Scope |
|---|---|---|
| Proposition 1.1 (p. 5) | [`three_colors`](Katznelson/Character.lean#L56) | One character and a strict 1/3 test. The cover consequences for at most three sets include the translates of a single set. The proof is included even though the paper cites it. |
| Theorem A (p. 5) | [`Revised.fullA`](Revision/XNSynthesis.lean#L16) | One set of positive multiples of four, the distal and binary obstructions together, and polynomial point tests. Includes chromatic number four, common word frequencies and the two corollaries of §13. |
| Theorem B (p. 7) | [`Stack.Clock.paperB`](Covers/Rank.lean#L42) | At every positive n, the same distances pass the lower-rank measurable and open tests. The strictly ergodic obstruction has topological and measurable rank exactly n + 1. Four consecutive translates of its missed open set cover; three arbitrary translates cannot. |
| Theorem C (p. 8) | [`Revised.paperC_four`](Covers/Distal.lean#L20) | One set for the distal measurable, open, linear pointwise and joint-root tests. One strictly ergodic, uniformly rigid, zero-entropy witness with weakly mixing law and a missed open set whose first four inverse translates cover. Four is optimal. |
| Theorem D (p. 9) | [`Revised.paperD_eleven`](Covers/Boundary.lean#L11) | Every minimal witness forces a cardinal lower bound. One binary witness realizes the prescribed space of ergodic probabilities up to homeomorphism. The one-cylinder has no forbidden return and covers in eleven consecutive inverse translates. |
| Proposition 2.1 (p. 10) | [`dictionary`](Katznelson/Dictionary.lean#L91) | Equivalence of topological, syndetic-difference and chromatic recurrence; also fixed-colour and complement formulations. |
| Lemma 2.2 (p. 11) | [`coding`](Katznelson/Coding.lean#L92) | Binary coding of a nonreturn, including the finite translate cover with the null-boundary hypothesis for the measure-preserving coding. |
| Proposition 3.1 (p. 13) | [`folner`](Katznelson/Folner.lean#L13) | A basic Bohr neighbourhood minus the difference set has upper Banach density zero. The interval supremum precedes the limsup. |
| Corollary 4.1 (p. 17) | [`exact_minima`](Katznelson/TheoremA.lean#L22) | Sharp minima for the two finite-dimensional tests, including the boundary cases in the dimension. |
| Lemma 5.1 (p. 18) | [`Flag.free_directions`](Katznelson/Vertical.lean#L44) | At the prescribed point, the same real plane of codimension at most the Lie dimension works in every positive tail. |
| Lemma 5.2 (p. 18) | [`Flag.catalogue`](Katznelson/Catalogue.lean#L41) | A countable catalogue of compact families with arbitrary repetitions. The dilated test is contained in the prescribed neighbourhood (5.1). |
| Lemma 6.1 (p. 20) | [`CentralShift.printed6_1`](Revision/XPGRotations.lean#L19) | The Euclidean supremum in (6.1) and the real subspace condition (6.2) hold on a common open set. The underlying construction gives the uniform margin δ/2. |
| Proposition 6.2 (p. 20) | [`CentralShift.printed6_2`](Revision/XPGPeriodic.lean#L16) | One periodic sphere-valued word for the whole compact parameter family. Equations (6.3)–(6.6) include both divisibilities, the bounds on the finite set, slow motion and rotation. |
| Lemma 7.1 (p. 21) | [`FiniteRotation.interpolation_circle`](Katznelson/CircleInterpolation.lean#L11) | Interpolation on the circle, both divisibilities and the prescribed finite window, with integer exponents. |
| Lemma 8.1 (p. 23) | [`FiniteRotation.prescribed_repair`](Katznelson/Displacement.lean#L11) | Correction in the real covering space before reduction modulo periods. At most d scalar coordinates are reset. |
| Lemma 9.1 (p. 24) | [`FiniteRotation.Table.heights_near`](Katznelson/HeightsNear.lean#L14) | All sufficiently large table sizes, the lower bound on P, logarithmic norm bound, fourth-root threshold and consistent heights on equivalent lifts. |
| Lemma 11.1 (p. 27) | [`CentralShift.printed11_1`](Revision/XPGSphere.lean#L24) | A central element of order p(p+1) on a product of two special unitary groups. The continuous two-sphere map has the stated strict Euclidean supremum bound. |
| Lemma 11.3 (p. 28) | [`CentralShift.printed11_3`](Revision/XPGIsometry.lean#L41) | An equivariant map into a product of special unitary groups. Entries outside the central support are identically the identity. |
| Lemma 12.1 (p. 29) | [`CompactGrid.printed12_1`](Revision/XPGSpacer.lean#L15) | A continuous slow path on the circle and a coupling for every translate of the grid. The joint law uses the uniform index and Haar marginals. |
| Corollary 13.1 (p. 31) | [`Revised.cor13_1`](Revision/XNSame.lean#L24) | Uniform recurrence, uniform word frequencies and gaps at most four, together with nil-Bohr exceptions and a Bohr neighbourhood with null exceptional part. |
| Corollary 13.2 (p. 32) | [`Revised.cor13_2`](Revision/XNSame.lean#L52) | A syndetic 2-large set of chromatic number eight and a strictly ergodic obstruction with a clopen eight-translate cover. |
| Lemma 14.1 (p. 33) | [`ShortCover.lemma14_1`](Covers/Four.lean#L33) | From the short orbit estimates and the fifth-power separation to one missed nonempty open set covered in four. Compactness gives a uniform positive margin. |
| Lemma 14.2 (p. 34) | [`CentralShift.printed14_1`](Revision/XPGGraph.lean#L17) | Two directed graphs of the required chromatic size and a continuous sphere map, including the ordered actions in (14.2) and the central neighbourhood form (14.3). |
| Lemma 16.2 (p. 38) | [`Lifting.printed16_2_graph`](Revision/XLGraph.lean#L15)<br>[`Lifting.printed16_2_cyclic`](Revision/XLCyclic.lean#L26) | Both lifting statements, for sequences of labelled graphs and for powers. The cyclic proof uses only the simultaneous divergent subsequence hypothesis. |
| Lemma 17.1 (p. 47) | [`CentralShift.printed17_1`](Revision/XPGIsometry.lean#L31) | Every angle in turns, finite central order explicit, and the Euclidean norm in two complex coordinates. |
| Lemma 19.1 (p. 53) | [`Sampler.lemma19_1`](Revision/HaarPhase.lean#L12) | A continuous sphere map with the required uniform Haar integral approximation on the prescribed finite family. |
| Lemma 19.2 (p. 54) | [`Sampler.printed19_2`](Revision/XGExact.lean#L14) | One map, one denominator and one finite set for all the geometric tests and rotations, with the two additional uniform estimates (19.6)–(19.8). |
| Proposition 20.1 (p. 57) | [`Lifting.skew_proposition20_1`](Revision/RTheoremC.lean#L43) | Every motion in the closure of powers is good for each ergodic distal tower. Definition 16.1 is also checked using the printed rounding convention. |
| Proposition 20.2 (p. 58) | [`ZeroCase.Record.proposition20_2`](Revision/Prescribe.lean#L19) | Approximate an arbitrary prescribed motion while returning the chosen point of an unrelated distal system. The sequence is strictly increasing. |
| Proposition 21.1 (p. 59) | [`Lifting.Averaging.finite_weight_21_1`](Revision/XSFinite.lean#L17) | A single finitely supported probability on a translated window for any finite list of tests, with arbitrary integer polynomial constants and complex L∞ inputs. The ordinary limits are in L². |
| Lemma 21.2 (p. 60) | [`Lifting.Averaging.finite_weight_21_2`](Revision/XSCommon.lean#L16) | One finitely supported probability on the original window, real and complex forms, with the projection onto the second generator’s fixed vectors. |
| Proposition 21.3 (p. 64) | [`Square.proposition21_3`](Revision/Square.lean#L23) | The strictly ergodic distal two-torus example with second coordinate exactly 1/2 at every positive square and a neighbourhood missed at all those times. |
| Lemma 22.1 (p. 66) | [`Eleven.lemma22_1`](Covers/Dilation.lean#L35) | Crossing for directed records: no probability can pass two different profiles in a minimal witness of nonrecurrence. The dilation can be any positive integer. |
| Proposition 22.2 (p. 67) | [`Eleven.proposition22_2`](Covers/Restrict.lean#L35) | A diagram with summable bounds for each restriction separately forces an ergodic law for a given profile. Every qualifying subsequential graph limit is tested. The theorem with final quantifiers constructs the input diagrams. |
| Lemma 25.1 (p. 76) | [`FourCopies.Walk.all_ranks`](Covers/WordBound.lean#L15) | At all ranks of signed words, uniformly in the integer origin: phase, slot and four parity-matched weights including wraps and borrows. The exact lower lag is proved separately. The dynamical proof of D uses an alternate implementation. |
| Lemma 25.2 (p. 76) | [`Eleven.Tempo.finite_comparison`](Covers/CompleteTests.lean#L21) | One finite change handles a finite family of signed pairs, zero records, a unit shift and initial lags at every sufficiently large cutoff, with compatible terminal state. The limit tests hold at every integer translate. |
| Lemma 27.1 (p. 80) | [`Eleven.Charts.lemma27_1`](Covers/Atlas.lean#L23) | Eleven pairs of continuous odd sphere tests with simultaneous strict positivity. Thin levels and the area-zero consequence are both checked. |
| Proposition 27.2 (p. 83) | [`Eleven.Tempo.proposition27_2`](Covers/CommonBit.lean#L21) | There is a common lit bit for successive states; no bit is common to the endpoints of any forbidden displacement. |
| Lemma 28.1 (p. 83) | [`Eleven.Tempo.lemma28_1`](Covers/BeforeCoding.lean#L76) | An ergodic law good for a profile has that eventual profile almost surely. The complementary-bit encoding imposes no condition on the prescribed closed space. |
| Corollary 29.1 (p. 85) | [`Examples.corollary29_1`](Covers/ThreeApplications.lean#L10) | The finite, convergent-sequence and Cantor cases, retaining the same eleven-translate clopen cover in each case. |
| Proposition 30.2 (p. 87) | [`TailBound.proposition30_2`](Covers/EntropyNumbers.lean#L13) | For each n, one system of zero measure-theoretic entropy and one positive-measure event work for all nonempty configurations of size at most n. Each new intersection has measure at most that of the original. Includes the binary version and the density-test equivalence. |
| Lemma A.1 (p. 88) | [`Sphere.cyclic_sphere`](Katznelson/Sphere.lean#L38) | A power of the prescribed order via a direct homotopy; the complex-coordinate formulation is included. |
| Lemma B.1 (p. 89) | [`Hamming.uniform_exception`](Katznelson/Hamming.lean#L43) | Uniform exception budget for every admissible prime, colour count and dimension, by finite cochains. |
| Lemma C.1 (p. 91) | [`Switches.simultaneous`](Katznelson/LocalLemma.lean#L17) | The simultaneous local construction, both conditional rarity estimates, motion controls, and the common-band spectral and independence bounds. |

## How to read the proofs

A distance is a natural number. The recurrence predicates test positive distances, and every set constructed in A–D excludes zero. An action has integer times. `Paper.Mixtures.continuum` proves the observation in §1.2: two distinct invariant probabilities give an injection of [0,1] into the invariant probabilities. [`System`](Katznelson/Dynamics.lean#L13) records the action law and continuity; [`Paper.action`](Katznelson/Generator.lean#L12) and the lemmas about its generator relate this representation to the powers of a homeomorphism. In particular, [`Paper.ergodics`](Katznelson/Generator.lean#L85) takes the subspace of Borel probability measures satisfying Mathlib’s `Ergodic` predicate. The topology on probabilities is weak convergence.

### A. One set, two obstructions

The most inclusive statement is `Katznelson.Revised.fullA`, in `Revision/XNSynthesis.lean`. The two existential variables preceding all its conclusions are the set of distances and the binary system. The rank-two statement is about a separate compact group extension, **not** about the binary coding. Expand [`Revised.RankTwoWitness`](Revision/TheoremA.lean#L25) in `Revision/TheoremA.lean`: the transformation has the form (x,g) ↦ (x+1,A(x)g) on an inverse limit of finite cycles times SU(p) × SU(p+1). The code proves exact topological rank, not just the existence of a presentation of height two. Both covers use precisely the inverse iterates numbered 0, 1, 2, 3. In the binary case the set is the clopen one-cylinder. The lower bound for three translates follows from `three_colors` and `Paper.three_cover`.

* [`NilReturns`](Katznelson/NilGeometry.lean#L16) tests a specified point in a translation on a compact quotient of a finite-dimensional nilpotent Lie group by a discrete subgroup, including disconnected groups and spaces. It does not assume that the point is transitive. `Steps.nil_iff_arithmetic` identifies this with [`NilBohr.NilBohrRecurrent`](NilBohr/Definitions.lean#L81). [`Revised.PolynomialReturns.FullNil`](Revision/XNAll.lean#L14) includes a finite list of possibly different systems, points, open sets and integer-valued polynomials on the integers, with zero constant term. The same infinitely many positive parameters work simultaneously.
* The geometric route through §§5–6 is verified separately. The free directions work in every positive tail at the given point. The catalogue treats compact parameter families. The torus map has a **uniform** bound on an open set meeting the projection of every required real subspace. In Proposition 6.2 the finite set and the periodic word are independent of the member of the family. For Remark 6.3 see `Flag.remark6_3`: finite order precludes a dense cyclic subgroup when the dimension is positive. The construction of A itself schedules arithmetic complexity. Consequently, not every checked lemma needs to occur in the dependencies of the headline theorem.
* In §§7–10 the finite construction uses sign tables, product interpolation weights and estimates for small balls in place of the Gaussian draw. The subspace repair is performed before passing to the quotient. The heights on real lifts agree on equivalent representatives. The unit quaternions in the construction carry the ordinary chord metric: `CentralShift.dist_rot` verifies the conversion to two complex coordinates including the scalar action.
* The central element acts by an approximate antipode on the two-sphere. In Lemma 12.1 the joint probability has both the uniform grid-index marginal and Haar marginal. Remark 11.2 is a separate obstruction for the direct antipodal action, not a second construction. Corollary 13.1 is stated for every point of the resulting subshift; it retains both the recurrent exceptions and the null upper Banach density assertion. Corollary 13.2 uses the product with a two-point space and a clopen cover by eight consecutive inverse translates.

### B. The two ranks

The proof is [`Stack.Clock.paperB`](Covers/Rank.lean#L42). In [`Stack.Clock.construction`](Covers/Rank.lean#L21) the observed coordinate tracks a short sequence of rotations and the missed times track the fifth power. The strict supremum in (14.1) is [`Stack.Clock.equation14_1`](Covers/RankFormula.lean#L16). The cover is produced by [`ShortCover.lemma14_1`](Covers/Four.lean#L33), not by changing the system after extracting a nonreturning set. The universal open tests imply Bohr recurrence by testing the identity time on orbit closures of torus rotations. Hence [`ShortCover.optimalB`](Covers/Sharp.lean#L51) rules out three translates even at arbitrary integer positions. [`ShortCover.optimalC`](Covers/Sharp.lean#L58) uses the same argument.

On the topological side, [`Drive.RankLE`](Revision/Rank.lean#L29) starts at a point and uses a continuous invariant metric on each fibre of an equivariant surjection. [`Drive.ExactRank`](Revision/Rank.lean#L35) also excludes the preceding rank.

On the measured side, [`Lifting.Process`](Revision/UProcess.lean#L16) records a probability space and a measure-preserving integer action. [`Process.Part`](Revision/UProcess.lean#L34) intersects the starting event with **all** the inverse images; [`AdmissibleReturns`](Revision/UHeight.lean#L28) requires a strictly positive intersection for arbitrarily large times. [`Witness.Admissible`](Witness/Times.lean#L24) in `Witness/Times.lean` is the inductively generated ideal with the interior-offset floor rule, not the class of all generalized polynomials vanishing at zero. The two-cycle test in the introduction explicitly rules out the latter replacement.

The formal definition of a compact step uses the skew-product model described in §1. A compact metrizable group with its Haar probability acts by left multiplication depending measurably on the base. [`BasedStep`](Revision/YTBase.lean#L14) takes a measure-preserving equivariant image **over that base**. `Lifting.One.generator_iff` shows that this is equivalent to the corresponding condition for a single generator, even when the multiplier is specified only almost everywhere. The proof includes negative times. For a transitive compact group action with invariant fibre probability, `Lifting.One.haar_orbit` proves by two applications of Fubini that the orbit map sends Haar probability to that law. `Lifting.One.homogeneous` composes the resulting skew cover with the supplied homogeneous model. The equivariance and base identities need hold only almost everywhere; the cover itself need not be ergodic. [`CompactHeight`](Revision/XRHeight.lean#L14) additionally requires the closed span of finite invariant modules over the base to be all of real L² at each step. [`compact_height_iff`](Revision/XRHeight.lean#L19) proves that adding this condition to the model does not change height. The construction does not use an axiom identifying an arbitrary abstract spectral condition with a skew model.

For a nonergodic law, [`Mixture`](Revision/XI2Measure.lean#L14) requires the component integral identity on every measurable event. An individual tower is included by `self_mix`. For the upper rank bound of the witness the proof supplies the tower, its actual factor maps and relatively discrete spectrum. The lower bound excludes even a mixture of the lower-rank towers. The ergodicity convention on a process is the positive-intersection test for a pair of positive events; for the witness the conclusion also uses Mathlib’s `Ergodic`.

### The common lifting argument

`Expressions.Printed.printed_iff` translates Definition 16.1 between two forms. One uses a neighbourhood filter, integer parameters and a centered-expression grammar. The other uses positive natural parameters, a finite list of explicit phases, and the paper’s choice at a rounding tie. Negating the argument and the rounded expression interchanges the tie conventions. The equivalence is for the generated classes, **not** an identity of the two rounding functions.

In (16.1) the finite index set carries a weight. Every nonzero off-diagonal matrix entry runs from a lower to a higher weight, so ordering indices by weight gives the lower unitriangular form. The identities are expressed by two nested eventual quantifiers; the test on the second variable may depend on the first. For (16.2)–(16.8) the proof passes to limiting fibre motions and handles their effect on the rows. The final two interfaces in `Revision/XLGraph.lean` and `Revision/XLCyclic.lean` apply to a skew covering of the extension. They do not assume that a small fibre displacement by itself gives a positive intersection. The graph statement uses the edges in the specified order. The cyclic statement obtains a strictly increasing subsequence from divergent positive powers.

### C. What the one set tests

Read [`Revised.paperC_four`](Covers/Distal.lean#L20) and [`ZeroCase.Clock.same_window`](Covers/SameWindow.lean#L31). At a successor stage in [`JoinedTower`](Revision/XI2Tower.lean#L18) the map to the preceding factor is part of the data. At a limit the earlier factors are countable and directed, and their events **generate** the sigma algebra modulo null sets. No claim that the union of the sigma algebras is already the full sigma algebra is used. `Lifting.joined_of_distal` handles ergodic laws of minimal topologically distal systems.

The measurable and open conclusions permit the starting point to vary. The prescribed-point conclusion permits integer multiples but not a general polynomial in place of the time. In fact [`JointPointwise`](Revision/XCTracks.lean#L13) allows countably many specified systems and points along a common increasing sequence. `Square.proposition21_3` gives the obstruction to replacing the time by its square even with no restriction on positive times.

The entropy assertion uses Mathlib’s open-cover entropy on the whole compact space. The single witness in [`ZeroCase.Clock.CoveredObstruction`](Covers/Obstruct.lean#L25) includes ergodicity of the Cartesian square for the product measure. The estimates in [`ZeroCase.Clock.Estimates`](Covers/SameWindow.lean#L18) are for the projected quaternion words. They include the one-step approximants and the final strict fifth-power threshold. The estimates in (19.6)–(19.8) are separately available in [`Sampler.printed19_2`](Revision/XGExact.lean#L14).

### §21. Common weights and joint roots

The public interfaces `Lifting.Averaging.finite_weight_21_1` and `finite_weight_21_2` use one finite subset of the integers and nonnegative coefficients summing to one. No different coefficient vector is chosen for a second test. Internally a finite probability may have repeated time labels. `Weight.as_sum` collects them without changing any average, and `Weight.Ordinary.display` makes the normalization by M and the sum from 1 to M explicit. Complex inner products in Mathlib are linear in the second variable, so the indicator is written first in `Positive.ordinary_positive`.

There are two offsets. With zero-based index i, [`ZeroCase.Clock.V`](Covers/DeltaWindow.lean#L24) is the displayed window at r = i + 1. The phase test [`ZeroCase.Clock.equation21_2`](Covers/ExactWindows.lean#L47) uses the exponent **1 + v**. In contrast, [`ZeroCase.Clock.fifth_window`](Covers/DeltaWindow.lean#L26) places **5 + v** in S for every v in the first window. The construction can work in smaller windows on unprojected words: [`ZeroCase.Clock.subwindow`](Covers/ExactWindows.lean#L17) and [`ZeroCase.Clock.late`](Covers/Inside.lean#L15) give the required inclusions. An old `inside` lemma for the previous time set is retained for comparison only.

`Plane.of_pair` forms the action of two commuting invertible probability-preserving maps. `Joint.step_homogeneous` and `Joint.limit_of_generated` are entry points for the two kinds of tower stage. Only joint ergodicity of the base is required in the successor argument. Although the Hilbert space argument uses real linear isometries, `Plane.projected` proves that the result of projection is B-invariant almost everywhere and the residual has **complex** inner product zero with every invariant vector. It tests real orthogonality against both g and ig.

There are several logically separate arguments in the source. `Walsh.uniform` treats uniformity in the starting point of the averaging interval. `Joining.equation21_4` records the relation between scalar products on the path space and the shifted polynomial words. For the placement result, `Revision/YPlacement.lean` uses the compact tower of the host and the zero-mean reduction. For the joint-root criterion, `Revision/YBJoint.lean` supplies positivity. [`Lifting.Averaging.Positive.send_five`](Covers/Poly.lean#L17) places the times at the correct offset, and [`Lifting.Averaging.Positive.near_five`](Covers/Poly.lean#L43) gives sufficiency. The earlier conditional route in `Revision/AYResult.lean` is **not** the assertion used to close the proof. The file `Reach.lean` tests this by tracing the kernel declarations.

Here `JointRoot F` quantifies over every positive modulus and asks for one residue that works for all polynomials in the list. It does not require a common integer zero. The criterion `Works S F ↔ JointRoot F` concerns open-set returns in every minimal distal system, for the **same** S as in C. It is not a pointwise assertion. The scalar positivity statement in the guide to §21 concerns indicators of nonempty open sets in minimal distal systems, not every case of the polynomial Szemerédi theorem.

### D. Prescribing the ergodic probabilities

The proof is [`Revised.paperD_eleven`](Covers/Boundary.lean#L11). Profiles are Boolean sequences indexed from zero. Every minimal witness to nonrecurrence admits a **set injection** of P into its ergodic laws. This does not assert continuity. For the witness constructed in the other direction the conclusion is a homeomorphism for the weak topology. The equivalence with the length-eleven word condition, including all integer origins and all forbidden distances, is [`Eleven.Tempo.words`](Covers/Words.lean#L10).

1. **Forcing a law.** [`Eleven.lemma22_1`](Covers/Dilation.lean#L35) separates distinct profiles under nonrecurrence. In [`Eleven.proposition22_2`](Covers/Restrict.lean#L35) the diagrams are hypotheses and the summable error bounds may depend on the restriction. Every qualifying weak limit of the graph laws is tested. The final theorem assumes neither diagrams nor a selected invariant measure. Complementary bits in [`Eleven.Tempo.recode`](Covers/Anti.lean#L36) reduce arbitrary P to an antichain.
2. **Realizing simultaneous motions.** The implementation differs from the paper. A point in the compact inverse system `Loom.Space` consists of control coordinates and compatible states. A finite translation changes a finite set of controls, recomputes the affected prefix and retains the terminal state. [`Eleven.Loom.engine`](Covers/Engine.lean#L29) places all finite translations in the closure of powers of a common generator. A single choice of integer labels then realizes all the required comparisons.
3. **Comparisons and carries.** [`Eleven.Tempo.lemma25_2`](Covers/TwoTests.lean#L24) gives the signed alternatives at every integer origin, after a fixed change of frame on the second quaternion. [`Eleven.Tempo.finite_comparison`](Covers/CompleteTests.lean#L21) proves the joint tests for finite batches at every sufficiently large cutoff, with compatible terminal states. Separately, [`FourCopies.Walk.all_ranks`](Covers/WordBound.lean#L15) proves the four-copy carry inequalities at all places of a signed word. It includes weights of unmatched copies, parity labels, high residues and low-phase error in turns. [`FourCopies.Radices.before_lag`](Covers/AllLags.lean#L21) proves exact agreement below a lag. The code does not identify the entire printed radix construction with this alternate dynamical realization.
4. **Identifying laws and coding.** [`Eleven.Tempo.stable_assignment`](Covers/Assign.lean#L33) gives an eventual profile, and [`Eleven.Tempo.unique_profile`](Covers/UniqueProfile.lean#L32) proves uniqueness for a fixed profile. The eleven pairs of odd sphere tests come from [`Eleven.Charts.lemma27_1`](Covers/Atlas.lean#L23); see also [`Eleven.Charts.chart_levels`](Covers/Area.lean#L66). The proof uses a clock of order eleven with the forbidden times divisible by eleven. [`Eleven.Tempo.within`](Covers/Threshold.lean#L42) gives a visit within eleven successive steps. The graph tests identify the profile before coding in [`Eleven.Tempo.lemma28_1`](Covers/BeforeCoding.lean#L76) and after coding via [`Eleven.Tempo.Classifies.transfer`](Covers/TopologyLaw.lean#L28). The same cylinder records both the visits and the forbidden pairs.
5. **Applications and limits.** [`Examples.corollary29_1`](Covers/ThreeApplications.lean#L10) treats finite, converging-sequence and Cantor profiles. The minima in [`Eleven.range_cover`](Covers/MinCover.lean#L13) allow fresh choices of distances and systems. For closed P with at least two points they satisfy **4 ≤ c(P) ≤ c_con(P) ≤ 11**. The first permits arbitrary integer translates, the second requires consecutive inverse translates. Neither minimum is asserted to equal four or eleven. For a singleton, [`Reading.odd_two`](Covers/Singleton.lean#L11) gives the alternating example.

### §30. Which entropy is zero?

In [`TailBound.proposition30_2`](Covers/EntropyNumbers.lean#L13) the integer n is fixed **before** the new system is chosen. Its one event D has positive measure and its intersection measure is at most the original one for every finite set of at most n times, with no bound on the diameter. The direction matters: positivity in the new system implies positivity in the original one. See also `TailBound.Symbols.binary29_2` and the normalized finite-observation entropy criterion `TailBound.Symbols.rate_zero_iff`.

`Correspondence.patterns_iff` includes the unrestricted positive-upper-Banach-density formulation and does not require bounded cardinality. `Correspondence.bounded_patterns` combines it with the measure-entropy reduction. Neither result asserts minimality or zero **topological** entropy of the new system. In particular, this is not a proof of Conjecture 30.1.

### Statements left open by the article

The definitions [`Paper.Threshold.conjecture1_2`](Revision/XTThreshold.lean#L24) and [`Paper.Configurations.conjecture30_1`](Covers/EntropyNumbers.lean#L23) do not provide proofs or introduce axioms. In §1.6, having fewer ergodic probabilities than profiles is expressed by the absence of an embedding from the profile set into the space of ergodic probabilities. `lower_bound` and `finite_consequence` are conditional. `singleton` is unconditional: every nonempty compact metric system has an ergodic law, so the positive requirement is vacuous there, and the binary witness comes from the prescription theorem.

In §30, the test classes on both sides consist only of minimal systems. `block_translate` identifies a translated intersection with the inverse image of the original one. `pairs_iff` and `pair_test` verify the reduction to ordinary single recurrence. The statement `single_specialization` has the general conjecture as a hypothesis. None of this deduces the topological conjecture from Proposition 30.2.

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

The `Revision/` library of the preceding edition is retained. The cover proofs are in `Covers/`. Do not load another copy of the reused modules in the same environment. The included source is distributed under [Apache 2.0](LICENSE).

The paper supplies historical attribution and references; the code need not follow its proof verbatim. For example, Proposition 1.1 is credited in the paper to the four-colour work, and is proved here. The independent-set example is due to Kříž; the proof also includes the ergodic transfer discussed by McCutcheon. For the interpolation example see [Griesmer, Proposition 2.3](https://arxiv.org/abs/2108.02190). The step example in §1.4 is related to [Frantzikinakis–Lesigne–Wierdl, Theorem 1.4](https://arxiv.org/abs/math/0503367).

For mathematical background to the polynomial arguments, compare [Bergelson–Leibman–Lesigne on intersectivity](https://arxiv.org/abs/0710.4862), Huang–Shao–Ye on [polynomial Furstenberg joinings](https://arxiv.org/abs/2301.07881) and [topological dynamical systems induced by polynomials](https://arxiv.org/abs/2301.07873). For the topology and induction methods compare [Qiu, Theorem 4.2](https://arxiv.org/abs/2202.08782) and [Qiu–Zhao, Theorem 4.6](https://arxiv.org/abs/1911.05435). See also [Austin’s coupling approach](https://arxiv.org/abs/1310.3219). These references explain context and proof ideas. The formal proofs do not import the assertions of these papers as axioms.
