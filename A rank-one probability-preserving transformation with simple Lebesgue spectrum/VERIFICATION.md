# Verification record for Theorem 1.1

The [proved statement](LeanPool-Palomar/Palomar/Solution.lean) constructs
one invertible ergodic rank-one transformation on a nonatomic standard
probability space. Its Koopman operator on the entire mean-zero space has
simple Lebesgue spectrum. The unitary equivalence and the bilateral
orthonormal orbit are both explicit conclusions. A [separate proof](LeanPool-Palomar/RankOne/Orbit.lean)
gives their equivalence for an arbitrary complex unitary.

The source was Theorem 1.1 of *A rank-one probability-preserving transformation with simple Lebesgue spectrum*.
The SHA-256 digest of `rank_one_lebesgue.tex` is
`2fb92957a432b43c16f998cd5cd386bed8a7eb67ab61db76c9405641aaf831b6`.
The [coverage guide](LeanPool-Palomar/COVERAGE.md) compares the hypotheses
and conclusions with the manuscript and explains the proof differences.
This record concerns Theorem 1.1. It makes no certification claim for
the paper's other results.

## Local verification

Both editions were built with Lean 4.36.0-rc1 and Mathlib revision
[`3d14fd9a313a`](https://github.com/leanprover-community/mathlib4/tree/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6).
Each Lake project started with an empty local build directory. The
pinned third-party dependencies used cached or locally built artifacts.
The project proof files were checked with warnings treated as errors.
The separate challenge produced its expected placeholder warning.

| Check | [Modular project](LeanPool-Palomar/README.md) | [Standalone](Standalone/README.txt) |
| --- | --- | --- |
| Source | 57 proof modules including the solution | One file with 11,882 lines |
| Axiom audit | 1,708 declarations, 447 private | 1,675 declarations, 445 private |
| Kernel replay | 1,704 distinct kernel declarations | 1,671 distinct kernel declarations |
| Duplicate copies of identical generated theorems | 3 | 0 |
| Compiler-only implementations outside replay | 4 | 4 |
| Kernel acceptance at the separate challenge type | Passed | Passed |
| Export comparison and transitive axiom check | Passed | Passed |
| Six checks of the exported proof | Passed | Passed |

The [axiom audit](LeanPool-Palomar/Audit.lean) traverses declarations in
the project, including private auxiliaries. The entire proof uses only
`propext`, `Classical.choice` and `Quot.sound`. There are no admissions,
custom axioms or external theorem hypotheses in the proof.

[Replay](LeanPool-Palomar/Replay.lean) reconstructs the local declarations
in a kernel environment initially containing only external imports.
It checks that repeated generated theorem names have identical level
parameters, types and proof terms. The table counts each such theorem
once. Only compiler implementations of recursive functions or constructor
indices are outside the kernel replay. The axiom audit includes them.

## Independent statement and exported proof

[Challenge](LeanPool-Palomar/Palomar/Challenge.lean) imports Mathlib alone.
Its one intentional `sorry` supplies the comparison statement. Neither
edition of the proof imports the challenge. The expanded statement is
textually identical in the challenge and both solutions.
[Compare](LeanPool-Palomar/Compare.lean) also loads the two modules
separately and asks the kernel to accept the proof at the challenge type.
For the single-file comparison the solution import was changed to
`RankOne`.

[ExportCheck](LeanPool-Palomar/ExportCheck.lean) compares independently
exported declarations with `Lake.Check.compareAt` and checks axiom
dependencies with `Lake.Check.checkAxioms`. The exported solution includes
the proof of `RankOne.Submission.theorem_1_1` and the additional result
`RankOne.model_iff_orbit`. Both editions passed all of the following
toolchain checks.

- `leanchecker` and `leanchecker-paranoid` read the exported proof.
- `nanoda_bin` ran with unpermitted axioms treated as errors.
- `con-ron` and `con-leche` ran in verified mode.
- `lean4lean` checked the exported declarations.

The [export script](LeanPool-Palomar/check_exports.py) reproduced the same
SHA-256 digests as a separate export of the modular challenge and solution
from the clean build. These were local checks on Windows. The Linux
sandboxed `lake comparator`
workflow and registration with Palomar were not performed. Kernel checks
establish the Lean statements. The correspondence to the paper is set out
for mathematical review in the coverage guide.

## Checking the public interface

A separate file importing only the published solution obtained surjectivity,
Haar probability, orthonormality of the actual orbit and density of its span.
The same test passed with the standalone import. This also checks that a
reader can use the public theorem without access to private declarations.

<details>
<summary>Show the Lean test for both editions</summary>

Save the code as `Client.lean` in the modular project and run
`lake env lean -DwarningAsError=true Client.lean`. For the standalone
edition replace `import Palomar.Solution` with `import RankOne`.

```lean
module

import Palomar.Solution

open MeasureTheory Filter
open scoped Topology symmDiff

#check RankOne.Submission.theorem_1_1
#check RankOne.theorem_1_1
#check RankOne.model_iff_orbit
#print axioms RankOne.Submission.theorem_1_1

theorem ordinary_form :
  ∃ (Y : Type) (_ : MeasurableSpace Y), StandardBorelSpace Y ∧
  ∃ (μ : Measure Y) (_ : IsProbabilityMeasure μ) (τ : Y ≃ᵐ Y),
    (∀ D : Set Y, MeasurableSet D → 0 < μ D →
      ∃ E : Set Y, MeasurableSet E ∧ E ⊆ D ∧ 0 < μ E ∧ μ E < μ D) ∧
    NullSingletonClass μ ∧
    MeasurePreserving τ μ μ ∧ MeasurePreserving τ.symm μ μ ∧ Ergodic τ μ ∧
    (∃ (h : ℕ → ℕ) (B : ℕ → Set Y),
      Tendsto h atTop atTop ∧
      (∀ n, 0 < h n ∧ MeasurableSet (B n) ∧ 0 < μ (B n)) ∧
      (∀ n, Pairwise (fun i j : Fin (h n) ↦
        Disjoint (τ^[i.val] '' B n) (τ^[j.val] '' B n))) ∧
      Tendsto (fun n ↦ μ.real (⋃ i : Fin (h n), τ^[i.val] '' B n)) atTop (𝓝 1) ∧
      ∀ D : Set Y, MeasurableSet D → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∃ J : Finset (Fin (h n)),
          μ.real (D ∆ (⋃ i ∈ J, τ^[i.val] '' B n)) < ε) ∧
    ∃ (H : Submodule ℂ (Lp ℂ 2 μ)) (U : H ≃ₗᵢ[ℂ] H)
      (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.haarMeasure ⊤ : Measure Circle)),
      (∀ f : Lp ℂ 2 μ, f ∈ H ↔ (∫ y, f y ∂μ) = 0) ∧
      (∀ f : H, (U f : Lp ℂ 2 μ) =ᵐ[μ] (fun y ↦ (f : Lp ℂ 2 μ) (τ.symm y))) ∧
      (∀ f : H, W (U f) =ᵐ[(Measure.haarMeasure ⊤ : Measure Circle)]
        (fun z : Circle ↦ (z : ℂ) * W f z)) ∧
      Function.Surjective W ∧
      IsProbabilityMeasure (Measure.haarMeasure ⊤ : Measure Circle) ∧
      ∃ f : H, Orthonormal ℂ (fun k : ℤ ↦ (U ^ k) f) ∧
        (Submodule.span ℂ (Set.range fun k : ℤ ↦ (U ^ k) f)).topologicalClosure = ⊤ := by
  obtain ⟨Y,m,hY,μ,hμ,τ,ha,hs,hp,hi,he,hr,H,U,W,hH,hu,hw,f,b,hb⟩ :=
    RankOne.Submission.theorem_1_1
  refine ⟨Y,m,hY,μ,hμ,τ,ha,hs,hp,hi,he,hr,H,U,W,hH,hu,hw,
    W.surjective,RankOne.circle_probability,f,?_⟩
  have eqb : (fun k : ℤ ↦ (U ^ k) f) = ⇑b := funext hb
  rw [eqb]
  exact ⟨b.orthonormal,b.dense_span⟩

#print axioms ordinary_form
```

</details>

## Reproduction and integrity

Follow the [modular instructions](LeanPool-Palomar/README.md) or the
[standalone guide](Standalone/README.txt) in separate directories. To
repeat all six checks after building the modular proof and challenge,
run `lake env python3 check_exports.py --all` from the modular project
directory. On Windows, use `python` in place of `python3` if needed.

The [single proof file](Standalone/RankOne.lean) has SHA-256 digest
`433ae5c43233a18eb13a4849617fa7d93c18e71b03618c5f40badd7eedad9554`.
[SHA256SUMS](SHA256SUMS) covers all the other files here, including
the proof sources, pinned manifests, scripts and guides. Verify the
unmodified LF-terminated files with `sha256sum -c SHA256SUMS` from
this directory.

Sohail Farhangi is the submitting contributor. OpenAI Codex generated
the new formalization and documentation. [NOTICE](LeanPool-Palomar/NOTICE)
identifies the adapted proofs and their sources.
