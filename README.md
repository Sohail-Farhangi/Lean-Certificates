# Sharp s-nice recurrence without the van der Corput property

Lean formalization of [Sohail Farhangi’s preprint, arXiv:2611.28496v2](https://arxiv.org/abs/2611.28496v2). The certificate code was generated entirely with OpenAI Codex at the author’s request.

**Start here:** [30-target coverage guide](COVERAGE.md) · [definitions](Sharp/Statements.lean) · [nested theorem](Sharp/MainTargets.lean#L31) · [density Frankl–Rödl theorem](Sharp/CubeTargets.lean#L20) · [Boolean group theorem](Sharp/BooleanTargets.lean#L24).

There is a single family of sets of positive integers, strictly decreasing as the real parameter $s>2$ increases. The set at $s$ is $t$-nicely recurrent exactly for $t\ge s$. A symmetric probability law has every prescribed Fourier coefficient zero and atom $(s-2)/(2(s-1))$ at zero. The matching upper bound holds without assuming symmetry. The Boolean construction supplies an actual bounded real observable and a unit-norm extremizer.

## Reproduce

Use the pinned toolchain via elan. In this directory (or at the root of the dedicated modular snapshot), run:

```sh
lake exe cache get
lake build Sharp Palomar.Solution
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
```

The cache command downloads Mathlib build artifacts and is optional if building dependencies from source. The project requires Lean 4.36.0-rc1 and Mathlib at `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`. No other article or private library is required. On Windows, use a short checkout path.

* [Audit.lean](Audit.lean) checks transitive axiom dependencies, including private names. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.
* [Replay.lean](Replay.lean) replays all project declarations together using Lean’s kernel, starting from the external imports. Expect 1,157 declarations from 82 modules, including the aggregate import module and the solution exports.

## Compare the statements

```sh
lake build Palomar.Challenge
lake env lean -DwarningAsError=true --run Compare.lean
```

The [challenge](Palomar/Challenge.lean) intentionally contains 30 `sorry` markers. It imports only Mathlib modules. **Neither the proofs nor the solution import the challenge.** The [solution](Palomar/Solution.lean) exports the proven theorems under the corresponding names. There are no proof placeholders in the solution or its proof library.

[Compare.lean](Compare.lean) loads the two environments separately, compares types and reachable definitions, and checks a fresh theorem declaration for each solution constant against its challenge type. The expected result is 30/30 targets, 84 declaration types, 50 definition bodies and zero errors. The comparison tests Lean statements; it does not automate the semantic comparison with prose. No external Palomar review or acceptance is claimed.

[Target configuration](comparator.json) · [Formalization metadata](formalization.yaml) · [License](LICENSE) · [Notices](NOTICE)
