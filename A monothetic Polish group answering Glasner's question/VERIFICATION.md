# Verification record and proof index

The [statement](LeanPool-Palomar/Palomar/Challenge.lean#L11) is a proposition defined using Mathlib only. The [solution](LeanPool-Palomar/Palomar/Solution.lean#L8) is the term `Katznelson.Glasner.glasner`. Its conclusion includes both action laws and joint continuity. The generator moves every point, which is stronger than saying there is no common fixed point of the group. The conclusion does not concern metrizability of the universal minimal flow.

The only article dependency is [the revised nil-Bohr proof](https://github.com/Sohail-Farhangi/Extensions-of-Katznelsons-Question-and-a-hierarchy-of-recurrence-properties/tree/f1505581dfffdf5140bb9b40c9d9a3554d103c19). The [183 dependency digests](LeanPool-Palomar/DEPENDENCIES.sha256) can be checked at the root of that exact commit. In this project the paths are relative to `LeanPool-Palomar/`. Both projects build independently using only the pinned Lean and Mathlib ecosystem. See the [Glasner guide](LeanPool-Palomar/README.md) for the comparison with the note.

## Verification

Local checks used **Lean 4.36.0-rc1** with Mathlib at `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`. The nine dependency checkouts matched their pinned commits with no tracked changes. Lake resolved the packages using local copies of those checkouts. The two editions used separate search paths. This was not a test of a fresh public download.

| Edition | Project declarations audited | Private names included | Replay |
|---|---:|---:|---|
| [Modular](LeanPool-Palomar/README.md) | 3,373 | 490 | 3,364 kernel declarations across 199 modules |
| [Standalone](Standalone/README.txt) | 3,318 | 488 | `leanchecker -v Glasner` on one 19,659-line file |

* **Compilation.** Project modules were built from source with warnings treated as errors. Previously checked project modules were reused only on matching source hashes, recursive dependency keys and object hashes. All source and object hashes were verified again when staging the modular Lake check. The standalone file was compiled separately. Its local imports have been consolidated and replaced by scoped sections; no project object files are needed to compile it.
* **Axioms.** Both editions use `import all` in their [audits](LeanPool-Palomar/Audit.lean), including private auxiliaries. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. No local axioms, unfinished proofs, native decision shortcuts or external theorem postulates were used.
* **Public interface.** The ordinary imports of the [modular index](LeanPool-Palomar/Index.lean) and [standalone index](Standalone/Index.lean) resolve all 25 names. Lean printed identical types and 3 matching axiom reports in the two editions.
* **Kernel replay.** [Replay.lean](LeanPool-Palomar/Replay.lean) loads the external libraries, checks that this environment contains no project modules, and replays the project declarations in dependency order. It rejects project axioms, omits 15 compiler-only implementation entries as described in the script, and requires all indexed targets in the resulting environment. The audit counts names in the imported environment; replay processes records from the individual modules. The two counts need not agree. The standalone replay uses Lean's own `leanchecker` against its imports. These tests are not an independent kernel implementation or an external mathematical review.
* **Fresh replay.** After compiling the standalone version, we also ran `lake env leanchecker --fresh -v Glasner` in the standalone project. This replays the proof **and its imports** into an empty kernel environment. It passed. The command can be much slower than the ordinary replay. It is a kernel check, not a reinstall of the toolchain or a new download of Mathlib.
* **Lake build.** In a separate test directory with isolated local copies of the pinned dependencies, `lake build Glasner` from the standalone project also passed, as did its audit and public index.
* **Actual dependencies.** [Inputs.lean](LeanPool-Palomar/Inputs.lean) confirms in both editions that the proof of `Katznelson.Glasner.glasner` reaches `Glasner.signal`, `Tower.real_word`, `Tower.hit_simple` and `finite_sphere`, and does not use `FiniteRotation.finite_rotations`. All four names after the main theorem are relative to `Katznelson`.

## Identifying the files

| Artifact | SHA-256 |
|---|---|
| Manuscript PDF | `946a1078bb7dac6d8c973614a9a5babf92ee404d374bf00cd63be426c36a68ff` |
| Standalone Lean | `e171c9953ec382c24957a2dcdbc0660e7354e0fef19bb4d1cce205b6914eef69` |

The manuscripts are identified for comparison but are not included. The [file manifest](SHA256SUMS) covers all other files under this directory. To verify it with GNU coreutils run `sha256sum -c SHA256SUMS` here. Checksums identify files, not the correctness of mathematical translations.

## Declarations in both editions

Names below are relative to `Katznelson`. Each link points to a declaration, not merely to its import.

### Glasner’s construction

| Declaration | Module | Standalone |
|---|---|---|
| `Glasner.glasner` | [Glasner.Result.lean:60](LeanPool-Palomar/Glasner/Result.lean#L60) | [L19613](Standalone/Glasner.lean#L19613) |
| `Submission.solution` | [Palomar.Solution.lean:8](LeanPool-Palomar/Palomar/Solution.lean#L8) | [L19656](Standalone/Glasner.lean#L19656) |
| `Tower.real_word` | [Katznelson.RealWord.lean:26](LeanPool-Palomar/Katznelson/RealWord.lean#L26) | [L18910](Standalone/Glasner.lean#L18910) |
| `Tower.hit_simple` | [Katznelson.SimpleTests.lean:11](LeanPool-Palomar/Katznelson/SimpleTests.lean#L11) | [L18969](Standalone/Glasner.lean#L18969) |
| `finite_sphere` | [Katznelson.Rotation.lean:24](LeanPool-Palomar/Katznelson/Rotation.lean#L24) | [L2395](Standalone/Glasner.lean#L2395) |
| `Glasner.stable_reducer` | [Glasner.Smooth.lean:11](LeanPool-Palomar/Glasner/Smooth.lean#L11) | [L6152](Standalone/Glasner.lean#L6152) |
| `Glasner.smooth` | [Glasner.Smooth.lean:38](LeanPool-Palomar/Glasner/Smooth.lean#L38) | [L6179](Standalone/Glasner.lean#L6179) |
| `Glasner.weave_cont` | [Glasner.Smooth.lean:58](LeanPool-Palomar/Glasner/Smooth.lean#L58) | [L6199](Standalone/Glasner.lean#L6199) |
| `Glasner.signal` | [Glasner.Signal.lean:27](LeanPool-Palomar/Glasner/Signal.lean#L27) | [L19016](Standalone/Glasner.lean#L19016) |
| `Glasner.clock` | [Glasner.Clock.lean:24](LeanPool-Palomar/Glasner/Clock.lean#L24) | [L19056](Standalone/Glasner.lean#L19056) |
| `Glasner.glue` | [Glasner.Join.lean:53](LeanPool-Palomar/Glasner/Join.lean#L53) | [L19150](Standalone/Glasner.lean#L19150) |
| `Glasner.bridge` | [Glasner.Bridge.lean:22](LeanPool-Palomar/Glasner/Bridge.lean#L22) | [L19195](Standalone/Glasner.lean#L19195) |
| `Glasner.advance` | [Glasner.Stages.lean:45](LeanPool-Palomar/Glasner/Stages.lean#L45) | [L19267](Standalone/Glasner.lean#L19267) |
| `Glasner.ladder` | [Glasner.Stages.lean:68](LeanPool-Palomar/Glasner/Stages.lean#L68) | [L19290](Standalone/Glasner.lean#L19290) |
| `Glasner.Ladder.apart` | [Glasner.Bounds.lean:24](LeanPool-Palomar/Glasner/Bounds.lean#L24) | [L19331](Standalone/Glasner.lean#L19331) |
| `Glasner.Ladder.held` | [Glasner.Bounds.lean:46](LeanPool-Palomar/Glasner/Bounds.lean#L46) | [L19353](Standalone/Glasner.lean#L19353) |
| `Glasner.Ladder.free` | [Glasner.Limit.lean:21](LeanPool-Palomar/Glasner/Limit.lean#L21) | [L19464](Standalone/Glasner.lean#L19464) |
| `Glasner.Ladder.converge` | [Glasner.Convergence.lean:46](LeanPool-Palomar/Glasner/Convergence.lean#L46) | [L19534](Standalone/Glasner.lean#L19534) |
| `Glasner.graph_closed` | [Glasner.Aut.lean:39](LeanPool-Palomar/Glasner/Aut.lean#L39) | [L144](Standalone/Glasner.lean#L144) |
| `Glasner.aut_complete` | [Glasner.Aut.lean:61](LeanPool-Palomar/Glasner/Aut.lean#L61) | [L166](Standalone/Glasner.lean#L166) |
| `Glasner.hull_polish` | [Glasner.Hull.lean:42](LeanPool-Palomar/Glasner/Hull.lean#L42) | [L633](Standalone/Glasner.lean#L633) |
| `Glasner.dense_powers` | [Glasner.Hull.lean:33](LeanPool-Palomar/Glasner/Hull.lean#L33) | [L624](Standalone/Glasner.lean#L624) |
| `Glasner.Ladder.simultaneous` | [Glasner.Result.lean:18](LeanPool-Palomar/Glasner/Result.lean#L18) | [L19571](Standalone/Glasner.lean#L19571) |
| `Glasner.Ladder.no_characters` | [Glasner.Result.lean:34](LeanPool-Palomar/Glasner/Result.lean#L34) | [L19587](Standalone/Glasner.lean#L19587) |
| `Glasner.Ladder.act_cont` | [Glasner.Result.lean:53](LeanPool-Palomar/Glasner/Result.lean#L53) | [L19606](Standalone/Glasner.lean#L19606) |
