# A monothetic Polish group answering Glasner’s question

The main theorem is `Katznelson.Glasner.glasner` in [Glasner/Result.lean](Glasner/Result.lean#L60). It has **no hypotheses**. It gives a commutative Polish topological group with a dense cyclic subgroup, no nonconstant continuous homomorphism to `Circle`, and a jointly continuous action on a nonempty compact metrizable space for which the generator moves every point. Both action laws are part of the statement. Thus the group is minimally almost periodic but not extremely amenable.

For an independent reading of the target, open [Palomar/Challenge.lean](Palomar/Challenge.lean#L11) first. The statement imports only Mathlib. [Palomar/Solution.lean](Palomar/Solution.lean#L8) applies the main theorem directly to this target.

## Dependency on the revised article

This proof uses [*Extensions of Katznelson's Question and a hierarchy of recurrence properties*](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties) by way of its [pinned modular tree](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties/tree/f1505581dfffdf5140bb9b40c9d9a3554d103c19). This is the only article repository needed for the construction. It is **not** necessary to clone it. All 183 required source files are included unchanged: 112 under [Katznelson/](Katznelson/) and 71 under [NilBohr/](NilBohr/). The latter are the nil-Bohr inputs already included in that tree. The [dependency manifest](DEPENDENCIES.sha256) lists each relative path and its SHA-256 digest, so a reader can verify the included files against the named commit. There is no second Katznelson package on the Lean search path.

[Mathlib](https://github.com/leanprover-community/mathlib4/tree/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6) is the only external Lake dependency. The imported finite input is proved, not postulated. The Glasner-specific modules live under [Glasner/](Glasner/) in the namespace `Katznelson.Glasner`.

## Build and check

Use the supplied `lean-toolchain` (Lean 4.36.0-rc1) and `lake-manifest.json` (Mathlib `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`). With elan installed, run these commands from the directory containing this README. A short checkout path is helpful on Windows.

```text
lake exe cache get
lake build Glasner Palomar.Solution
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Index.lean
lake env lean -DwarningAsError=true Inputs.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

[Audit.lean](Audit.lean) checks transitive axiom dependencies throughout the 199 modules, including private declarations. [Index.lean](Index.lean) prints the types of 25 declarations and highlights the axioms of the main theorem, the solution and the signal. [Replay.lean](Replay.lean) replays the kernel declarations over the external libraries and checks the indexed names in the replayed environment.

[Inputs.lean](Inputs.lean) follows references from the final theorem through its proof terms. It requires that the path to the word and sphere inputs exists and that the discrete theorem `Katznelson.FiniteRotation.finite_rotations` is not used. Imported declarations and proof dependencies are different: the finite theorem can be available in the environment without being used by this proof.

## How the two proofs match

The five-page note uses power-of-two input orders. The formal proof works for every order at least two. Positions within each sequence are indexed by the integers.

1. [Glasner/Signal.lean](Glasner/Signal.lean#L27) calls `Katznelson.Tower.real_word`. This supplies a continuous periodic word on the real line, small increments on the old scale, and approximate scalar rotations on a finite set of positive shifts. `Katznelson.Tower.hit_simple` specializes the arithmetic tests to the simultaneous circle tests required for the character argument. No appeal to the conclusion of Theorem A is needed.
2. `Glasner.stable_reducer` applies `Katznelson.finite_sphere` to get continuous sphere reduction. Here `Spin` denotes the unit quaternions, written as two complex coordinates with the simultaneous scalar action. The proof takes the real signal directly from the first step rather than rounding a discrete signal.
3. `Glasner.clock` supplies the fast scalar factor. `Glasner.glue` passes from the circle to the three-sphere by its two-circle join parametrization. `Glasner.bridge` proves the simultaneous estimates for all old and new powers and the finite torus tests. All names beginning with `Glasner` here have the enclosing namespace `Katznelson`; capitalized source-section names are labels rather than necessarily theorem names.
4. `Glasner.Ladder.apart`, `held`, `free` and `converge` prove the iteration and passage to the compact shift. Instead of taking all words satisfying the closed constraints, the formal proof takes the intersection of the closures of the tails of the families of translated periodic words. This is a nonempty invariant compact subspace of that constraint set, with the same bounds.
5. `Glasner.graph_closed` and `hull_polish` use the compact-open topology on the pair consisting of a homeomorphism and its inverse. `Glasner.Ladder.simultaneous` proves the generator-limit and zero-frequency-limit conditions with the same exponents; `no_characters` rules out every nontrivial continuous circle character.

## Sources and provenance

- [E. Glasner, *On minimal actions of Polish groups* (1998)](https://doi.org/10.1016/S0166-8641(97)00143-0), for the question.
- [L. Nguyen Van Thé, *Glasner’s problem for Polish groups with metrizable universal minimal flow* (2019)](https://doi.org/10.5802/aif.3262), for the restricted case. Metrizability of a particular compact space on which the group acts is not metrizability of its universal minimal flow.
- *Bohr recurrence and the four-color threshold on the integers*, preprint dated 12 December 2026, Ryan Alweiss (submitting contributor), Proposition 4 and Lemma 5; [listing](https://sites.google.com/view/ryan-alweiss/ai-notes).

OpenAI Codex produced this formalization. Local Lean verification is not independent mathematical review or acceptance by a formalization registry.
