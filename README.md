# A monothetic Polish group answering Glasner’s question

The main theorem is `Katznelson.Glasner.glasner` in [Glasner/Result.lean](Glasner/Result.lean#L60). It has **no hypotheses**. It gives a commutative Polish topological group with a dense cyclic subgroup, no nonconstant continuous homomorphism to `Circle`, and a jointly continuous action on a nonempty compact metrizable space for which the generator moves every point. Both action laws are part of the statement. Thus the group is minimally almost periodic but not extremely amenable.

For an independent reading of the target, open [Palomar/Challenge.lean](Palomar/Challenge.lean#L10) first. The statement imports only Mathlib. [Palomar/Solution.lean](Palomar/Solution.lean#L8) applies the main theorem directly to this target.

## Dependency on the Katznelson certificate

This proof **uses Sohail Farhangi’s earlier Lean certificate for Katznelson’s question**, specifically [the modular snapshot at commit `d3b56049c68d45661d223c3f0fdc34c6f9ebc0cd`](https://github.com/Sohail-Farhangi/Lean-Certificates/tree/d3b56049c68d45661d223c3f0fdc34c6f9ebc0cd). It reuses the finite rotation and cyclic sphere-map proofs and supporting constructions, **not** a black-box assumption of the Katznelson conclusion.

The needed sources are included under [Katznelson/](Katznelson/) under the [Apache 2.0 license](LICENSE). Of 76 files, 72 are byte-for-byte identical to that snapshot. The following four files were excerpted or had their imports adjusted for this proof: [Dynamics](Katznelson/Dynamics.lean), [GridSpan](Katznelson/GridSpan.lean), [Signed](Katznelson/Signed.lean), [Wave](Katznelson/Wave.lean). The new construction is in [Glasner/](Glasner/) in the namespace `Katznelson.Glasner`.

You do **not** need a second checkout or a separate Katznelson package. Mathlib is the only direct external Lake dependency. Do not import another copy of the Katznelson declarations in the same environment.

## Build and check

Use the supplied `lean-toolchain` (Lean 4.36.0-rc1) and `lake-manifest.json` (Mathlib `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`). With elan installed, run these commands from the directory containing this README. A short checkout path is helpful on Windows.

```text
lake exe cache get
lake build Glasner Palomar.Solution
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Index.lean
lake env leanchecker Glasner.Result
lake env leanchecker Palomar.Solution
```

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of declarations from all 92 project modules, including private names. It rejects dependencies outside `propext`, `Classical.choice`, and `Quot.sound`. The local audit checked 1,417 declarations, 134 of them private. [Index.lean](Index.lean) shows the exact types of 24 selected results. The last two commands replay the indicated modules against their imports.

## How the two proofs match

The informal argument in the five-page research note deliberately uses just the power-of-two versions of the two inputs. The Lean project proves the finite inputs internally, for every order at least two. It then proves the existence theorem by the following variant, not by formalizing the rounding calculation in the note.

1. `Katznelson.FiniteRotation.finite_rotations` and `Katznelson.finite_sphere` are the two basic inputs. The latter also permits all signed powers. A function into `Spin` is a function into the unit quaternions, written as two complex coordinates with the standard simultaneous scalar action.
2. `Glasner.Smooth` and `Glasner.Signal` use two overlapping weighted charts followed by a continuous sphere reduction in place of the explicit sine-cosine interpolation. The same choice of reducing map works at every accuracy. The signal has a real parameter and an integral period. A dilation can now be chosen with period exactly equal to the cyclic order times the dilation.
3. `Glasner.clock` supplies the fast scalar factor. `Glasner.glue` passes from the circle to the three-sphere by its two-circle join parametrization. `Glasner.bridge` proves the simultaneous estimates for all old and new powers and the finite torus tests. All names beginning with `Glasner` here have the enclosing namespace `Katznelson`; capitalized source-section names are labels rather than necessarily theorem names.
4. `Glasner.Ladder.apart`, `held`, `free` and `converge` prove the iteration and passage to the compact shift. Instead of taking all words satisfying the closed constraints, the formal proof takes the intersection of the closures of the tails of the families of translated periodic words. This is a nonempty invariant compact subspace of that constraint set, with the same bounds.
5. `Glasner.graph_closed` and `hull_polish` use the compact-open topology on the pair consisting of a homeomorphism and its inverse. `Glasner.Ladder.simultaneous` proves the generator-limit and zero-frequency-limit conditions with the same exponents; `no_characters` rules out every nontrivial continuous circle character.

## Sources and provenance

- [E. Glasner, *On minimal actions of Polish groups* (1998)](https://doi.org/10.1016/S0166-8641(97)00143-0), for the question.
- [L. Nguyen Van Thé, *Glasner’s problem for Polish groups with metrizable universal minimal flow* (2019)](https://doi.org/10.5802/aif.3262), for the restricted case. Metrizability of a particular compact space on which the group acts is not metrizability of its universal minimal flow.
- *Bohr recurrence and the four-color threshold on the integers*, preprint dated 12 December 2026, Ryan Alweiss (submitting contributor), Proposition 4 and Lemma 5; [listing](https://sites.google.com/view/ryan-alweiss/ai-notes).

OpenAI Codex produced this formalization. Local Lean verification is not independent mathematical review or acceptance by a formalization registry.
