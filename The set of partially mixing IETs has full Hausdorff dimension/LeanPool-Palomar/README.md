# The set of partially mixing IETs has full Hausdorff dimension

Lean certificate for **Theorems A, B and C** of Sohail Farhangi’s
26 December 2026 manuscript. The new proofs, formalization and
documentation were generated with OpenAI Codex at the contributor's
request. [Source credits](NOTICE) · [Apache-2.0](LICENSE)

## Reading the certificate

- [Coverage and proof guide](COVERAGE.md): statements, proof dependencies,
  conventions and limits of the formalization.
- [Three review targets](Palomar/Solution.lean): the exchange, measure
  conditions and dimensions written using only standard library and
  Mathlib expressions.
- [Pressure formula](PCoeff/CompletedPressure.lean): the additional
  fixed-coefficient assertion in B, with the maximum and its unique roots.
- [Finite minimum](PCoeff/ChartConstant.lean): a supplementary formula
  for the leading coefficient of C in return-section coordinates.
- [Verification](VERIFICATION.md): toolchain, checks, counts and scope.

For every k ≥ 4 the dimension of each union over positive coefficients
is k−1. For every sufficiently small fixed α > 0, requiring in addition
a common rigidity sequence of weight 1−α leaves the dimension unchanged.
The dimension deficit is asymptotic to Cₖ α^(k−1) log(1/α). A single
positive finite Cₖ works for both dimensions with either convention on
genuine cuts. The geometric evaluation in equation (1.2) and the subsequent
numerical values are **not** certified. The manuscript itself is not
included.

The three comparison targets cover A, the equality in B and the expansion
in C. The additional pressure formula and finite return-section minimum
are proved in the library and included in the audit and kernel replay.

## Reproduction

This directory is a project root. Use the pinned Lean 4.36.0-rc1
toolchain and the committed Lake manifest. With elan and Lake installed:

```text
lake exe cache get
lake build PMix PCoeff Palomar.Solution
lake env lean -j1 -DwarningAsError=true Statements.lean
lake env lean -j1 -DwarningAsError=true Audit.lean
lake env lean -j1 -DwarningAsError=true --run Trace.lean
lake env lean -j1 -DwarningAsError=true --run Replay.lean
```

Building from scratch is substantial. Use a short checkout path and
limit parallelism where memory is tight. The proof library uses the
Lean module system. The two umbrella modules are deliberately exhaustive;
the separate trace checks the narrower dependency paths of the conclusions.

### Independent statement comparison

```text
lake build Palomar.Challenge
lake env lean -j1 -DwarningAsError=true --run Compare.lean
```

[Challenge](Palomar/Challenge.lean) is a **statement-only** comparison
input with three intentional placeholders. Neither the proof nor its
default build imports the challenge. [Compare](Compare.lean) loads it and
the proved [solution](Palomar/Solution.lean) separately. For each target
it checks the type and asks Lean's kernel to check the solution at the
independent challenge type. The separate [Statements](Statements.lean)
check includes B's pressure formula. See [comparator.json](comparator.json)
and [formalization.yaml](formalization.yaml) for the machine-readable
scope. Local checks do not imply registry acceptance or external review.
