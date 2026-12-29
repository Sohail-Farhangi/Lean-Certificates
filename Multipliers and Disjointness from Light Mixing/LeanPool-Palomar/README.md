# Multipliers and disjointness from light mixing

This project contains Lean proofs for the 29 numbered results of the revised manuscript, including Theorems A, B and C and Proposition A.1. [Coverage](COVERAGE.md) links each result to the proof, identifies additional statements and explains the external inputs in the further flow applications.

**Sohail Farhangi (submitting contributor)**

**100% AI generated**

The formalization was developed with OpenAI Codex. Its source is the six-section TeX manuscript with SHA-256 digest `eb4639e6000ae28f369a98c8203406dd6c6dab759fa388424260f55b4c527da3`. The earlier [Multipliers and Disjointness from Mixing](https://github.com/Sohail-Farhangi/Lean-Certificates/tree/main/Multipliers%20and%20Disjointness%20from%20Mixing) project supplies the material in `Mixing/`, with compatibility changes and related files grouped together. The repository license is [Apache-2.0](LICENSE).

## Building and checking

Use the pinned Lean 4.36.0-rc1 toolchain and Mathlib revision `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`. The following commands start in the directory containing this README.

    lake exe cache get
    lake build LightMixing Palomar.Solution
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true --run Replay.lean

[LightMixing.lean](LightMixing.lean) imports the proof library. To use the results in another file, write `import LightMixing`. Import `Palomar.Solution` to use the aliases in `LightMixing.Submission`.

[Audit.lean](Audit.lean) traverses public and private declarations in every project proof module and the solution interface. It rejects transitive axioms outside `propext`, `Classical.choice` and `Quot.sound`.

> Checked 8537 declarations, including 1453 private names. Permitted axioms only.

[Replay.lean](Replay.lean) collects the declarations of every proof module and the solution interface. It submits the entire collection to Lean's kernel in an environment containing only the external imports.

## Checking the separate challenge

[Palomar/Challenge.lean](Palomar/Challenge.lean) imports the external libraries directly. It supplies the shared definitions and 50 challenge statements with one intentional placeholder per target. The proof library and [Palomar/Solution.lean](Palomar/Solution.lean) do not import the challenge. There are no placeholders in the proof modules. Run the challenge checks separately.

    lake build Palomar.Challenge
    lake env lean -DwarningAsError=true --run Compare.lean

[Compare.lean](Compare.lean) reads the challenge and solution in separate environments. It checks the shared declaration types and definition bodies reachable from the target types, expanding generated proof helpers and pattern matchers when necessary. For each target it asks the kernel to type-check a fresh theorem with the challenge type and the corresponding solution theorem as its proof.

> Kernel-checked targets 50/50, declaration types 470, definition bodies 278, errors 0.

The [target list](comparator.json) and [metadata](formalization.yaml) describe a local comparison. The external Palomar comparator and registry review are separate processes.

## Mathematical conventions

The group law is multiplicative. Integer actions use `Multiplicative ℤ`. The Koopman operator acts by forward composition. Event correlations are the real probabilities of `A ∩ (Tᵍ)⁻¹ B`. Exchanging the test sets gives the image convention. Support algebras include the measurable null sets of the ambient probability space. Factor statements are understood modulo null sets. Vector-valued operator limits also appear as scalar coefficients, tests on rectangles or their associated couplings.

The project uses standard Borel models, with explicit measurability and separability assumptions as required. The relative independence arguments use conditional laws. The joining and operator formulations are connected by equalities on measurable rectangles. The coverage guide identifies changes in proof strategy.

## Source index

The proof library has 45 modules grouped by topic. [The source index](INDEX.md) links to their individual sections. The full development also has a standalone build in the main repository.
