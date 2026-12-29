# A rank-one probability-preserving transformation with simple Lebesgue spectrum

**Lean certificate for Theorem 1.1.** There exists an invertible ergodic
rank-one transformation of a nonatomic standard probability space whose
Koopman operator on the whole mean-zero space is unitarily equivalent to
multiplication by the coordinate on a single copy of Haar $L^2$ of the
unit circle. In particular, rank one does not force singular spectrum.

**Sohail Farhangi (submitting contributor)**

**100% AI generated** for the new formalization and documentation.
OpenAI Codex developed the proof from the manuscript and the material
credited in [NOTICE](NOTICE).

## What to read first

1. [Palomar/Solution.lean](Palomar/Solution.lean) gives the full statement
   and proof in Mathlib terms. It starts with an existential quantifier
   over the probability space and takes no input hypotheses. The tower
   conditions, zero integral, inverse pullback, coordinate multiplier and
   bilateral orbit basis are explicit.
2. [RankOne.lean](RankOne.lean) puts the construction together. Follow
   [the finite estimate](RankOne/Finite.lean) to see how the copies are
   positioned, or [the realization](RankOne/Limit.lean) to see where
   the measure comes from.
3. [COVERAGE.md](COVERAGE.md) explains why a single phase adjustment
   keeps the inner products between different towers and why the resulting
   isometry is onto. [INDEX.md](INDEX.md) links to individual declarations
   throughout the library.
4. [RankOne/Orbit.lean](RankOne/Orbit.lean) proves the equivalence of the
   two formulations for any complex unitary. Its proof is independent
   of the rank-one construction.

The proof uses the probability-space formulation of the problem.
The infinite-measure result in the manuscript is a separate theorem.

## Import the result

```lean
import Palomar.Solution

#check RankOne.Submission.theorem_1_1
#check RankOne.theorem_1_1
#check RankOne.model_iff_orbit
#print axioms RankOne.Submission.theorem_1_1
```

Import `RankOne` alone to work in the notation of the proof library.
[The expanded target](Palomar/Solution.lean) adds no project-defined
symbols to the statement.

## Build and check the proof

Run the following commands from the directory containing this README.
The project pins [Lean 4.36.0-rc1](lean-toolchain) and [Mathlib at
`3d14fd9a313a`](https://github.com/leanprover-community/mathlib4/tree/3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6).
Keep the checked-in [manifest](lake-manifest.json) to reproduce the
dependency versions. The cache command downloads compiled dependencies.

```text
lake exe cache get
lake build
lake env lean -DwarningAsError=true Palomar/Solution.lean
lake env lean -DwarningAsError=true Index.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
lake env leanchecker -v Palomar.Solution
```

- [Index](Index.lean) prints the statements, key definitions and dependencies.
- [Audit](Audit.lean) visits every declaration in the proof modules, including
  private declarations. It rejects project axioms and any transitive axiom
  outside `propext`, `Classical.choice` and `Quot.sound`.
- [Replay](Replay.lean) loads the external imports into a fresh environment
  and asks the Lean kernel to replay the local declarations. It reports
  duplicate generated equations and compiler-only implementations separately.

## Compare with the independent statement

The [challenge](Palomar/Challenge.lean) imports only Mathlib. It contains
one deliberate `sorry` for the statement, following the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/CONTRIBUTING.md).
The proof library, solution and standalone certificate contain none and
do not import the challenge. The challenge is compiled separately, so
its single placeholder warning is expected.

```text
lake build Palomar.Challenge
lake env lean -DwarningAsError=true --run Compare.lean
```

[Compare](Compare.lean) loads the challenge and solution in separate
environments. It checks their types and asks the kernel to accept the
proved constant at the independently elaborated challenge type.

### Check exported proof terms

For a local check using the toolchain's export readers and kernels,
run the command below after building the proof and the challenge.
It requires Python 3.10 or newer and uses only the standard library.
On Windows, replace `python3` by `python` if necessary.

```text
lake env python3 check_exports.py
```

[The script](check_exports.py) writes separate temporary exports under
`.lake`. [ExportCheck](ExportCheck.lean) imports only the toolchain
comparison libraries. It calls `Lake.Check.compareAt` on the exported
types and their dependencies and `Lake.Check.checkAxioms` on the proof
and the general orbit equivalence. The script then checks the solution
export with `leanchecker`, `nanoda_bin` and `con-ron`. The optional
`--all` also runs `leanchecker-paranoid`, `con-leche` and `lean4lean`.

These are local checks on a trusted checkout. The
[comparator configuration](comparator.json) and
[formalization metadata](formalization.yaml) are included for review.
Running the Linux sandboxed comparator and submitting to a registry are
separate procedures.

## Source and credits

The source is Theorem 1.1 of `rank_one_lebesgue.tex`, identified by SHA-256
`2fb92957a432b43c16f998cd5cd386bed8a7eb67ab61db76c9405641aaf831b6`.
Sohail Farhangi posed the question. OpenAI Codex developed the construction
and proofs and wrote the manuscript. This project certifies the theorem
in Lean and explains its choices of proof in the coverage guide.

The finite argument adapts the [OpenAI Littlewood development](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Analysis/Littlewood).
The isometry extension argument adapts
[an earlier certificate by Sohail Farhangi](https://github.com/Sohail-Farhangi/Lean-Certificates/blob/475445e53c8f3b773b00381273c19542ac13b0b2/Multipliers%20and%20Disjointness%20from%20Mixing/LeanPool-Palomar/Mixing/CyclicIntertwiner.lean).
The adapted proofs are part of the checked library. See [NOTICE](NOTICE)
for provenance and [LICENSE](LICENSE) for the Apache-2.0 terms.
