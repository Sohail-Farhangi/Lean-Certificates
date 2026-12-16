# Verification record and proof index

The [statement](LeanPool-Palomar/Palomar/Challenge.lean#L10) is a proposition defined using Mathlib only. The [solution](LeanPool-Palomar/Palomar/Solution.lean#L8) is the term `Katznelson.Glasner.glasner`. Its conclusion includes both action laws and joint continuity. The generator moves every point, which is stronger than saying there is no common fixed point of the group. The conclusion does not concern metrizability of the universal minimal flow.

## Checks performed

Local checks on 16 December 2026 used Lean 4.36.0-rc1 and Mathlib `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`. The Lake checks used local copies of the pinned dependencies.

| Edition | Project declarations audited | Private names included | Modules replayed with leanchecker |
| --- | ---: | ---: | --- |
| [Modular](LeanPool-Palomar/README.md) | 1,417 | 134 | `Glasner.Result`, `Palomar.Solution` |
| [Standalone](Standalone/README.txt) | 1,388 | 134 | `Glasner` |

The modular build covered 92 project modules. It reused 71 previously checked compiled modules after comparing their recursive source keys and object hashes. The count of 71 is smaller than the 72 unchanged source files because one unchanged source imports a changed dependency. The remaining modules were compiled with warnings treated as errors. The modular [index](LeanPool-Palomar/Index.lean) was also checked.

Both axiom audits examine transitive dependencies, including private declarations. The main theorem in each edition depends on precisely `propext`, `Classical.choice`, and `Quot.sound`. The replays check the indicated modules against their imported environments, not an independent rebuild of Mathlib.

The standalone file contains the same 89 proof sections (76 Katznelson and 13 Glasner) with module headers and imports consolidated, sections closed, whitespace normalized, and a comment omitted. The modular root and the two Palomar modules are packaging, not additional mathematical inputs. See the [dependency and proof guide](LeanPool-Palomar/README.md) for provenance and differences from the informal argument.

## Proof index

The last column gives line numbers in [Standalone/Glasner.lean](Standalone/Glasner.lean).

| Declaration | Modular source | Standalone |
| --- | --- | ---: |
| `Katznelson.Glasner.glasner` | [Result.lean:60](LeanPool-Palomar/Glasner/Result.lean#L60) | [5849](Standalone/Glasner.lean#L5849) |
| `Katznelson.Submission.solution` | [Solution.lean:8](LeanPool-Palomar/Palomar/Solution.lean#L8) | Modular wrapper only |
| `Katznelson.FiniteRotation.finite_rotations` | [FiniteInput.lean:29](LeanPool-Palomar/Katznelson/FiniteInput.lean#L29) | [4821](Standalone/Glasner.lean#L4821) |
| `Katznelson.finite_sphere` | [Rotation.lean:24](LeanPool-Palomar/Katznelson/Rotation.lean#L24) | [2143](Standalone/Glasner.lean#L2143) |
| `Katznelson.Glasner.stable_reducer` | [Smooth.lean:11](LeanPool-Palomar/Glasner/Smooth.lean#L11) | [5137](Standalone/Glasner.lean#L5137) |
| `Katznelson.Glasner.smooth` | [Smooth.lean:38](LeanPool-Palomar/Glasner/Smooth.lean#L38) | [5164](Standalone/Glasner.lean#L5164) |
| `Katznelson.Glasner.weave_cont` | [Smooth.lean:58](LeanPool-Palomar/Glasner/Smooth.lean#L58) | [5184](Standalone/Glasner.lean#L5184) |
| `Katznelson.Glasner.signal` | [Signal.lean:24](LeanPool-Palomar/Glasner/Signal.lean#L24) | [5223](Standalone/Glasner.lean#L5223) |
| `Katznelson.Glasner.clock` | [Clock.lean:24](LeanPool-Palomar/Glasner/Clock.lean#L24) | [5292](Standalone/Glasner.lean#L5292) |
| `Katznelson.Glasner.glue` | [Join.lean:53](LeanPool-Palomar/Glasner/Join.lean#L53) | [5386](Standalone/Glasner.lean#L5386) |
| `Katznelson.Glasner.bridge` | [Bridge.lean:22](LeanPool-Palomar/Glasner/Bridge.lean#L22) | [5431](Standalone/Glasner.lean#L5431) |
| `Katznelson.Glasner.advance` | [Stages.lean:45](LeanPool-Palomar/Glasner/Stages.lean#L45) | [5503](Standalone/Glasner.lean#L5503) |
| `Katznelson.Glasner.ladder` | [Stages.lean:68](LeanPool-Palomar/Glasner/Stages.lean#L68) | [5526](Standalone/Glasner.lean#L5526) |
| `Katznelson.Glasner.Ladder.apart` | [Bounds.lean:24](LeanPool-Palomar/Glasner/Bounds.lean#L24) | [5567](Standalone/Glasner.lean#L5567) |
| `Katznelson.Glasner.Ladder.held` | [Bounds.lean:46](LeanPool-Palomar/Glasner/Bounds.lean#L46) | [5589](Standalone/Glasner.lean#L5589) |
| `Katznelson.Glasner.Ladder.free` | [Limit.lean:21](LeanPool-Palomar/Glasner/Limit.lean#L21) | [5700](Standalone/Glasner.lean#L5700) |
| `Katznelson.Glasner.Ladder.converge` | [Convergence.lean:46](LeanPool-Palomar/Glasner/Convergence.lean#L46) | [5770](Standalone/Glasner.lean#L5770) |
| `Katznelson.Glasner.graph_closed` | [Aut.lean:39](LeanPool-Palomar/Glasner/Aut.lean#L39) | [5037](Standalone/Glasner.lean#L5037) |
| `Katznelson.Glasner.aut_complete` | [Aut.lean:61](LeanPool-Palomar/Glasner/Aut.lean#L61) | [5059](Standalone/Glasner.lean#L5059) |
| `Katznelson.Glasner.hull_polish` | [Hull.lean:42](LeanPool-Palomar/Glasner/Hull.lean#L42) | [5106](Standalone/Glasner.lean#L5106) |
| `Katznelson.Glasner.dense_powers` | [Hull.lean:33](LeanPool-Palomar/Glasner/Hull.lean#L33) | [5097](Standalone/Glasner.lean#L5097) |
| `Katznelson.Glasner.Ladder.simultaneous` | [Result.lean:18](LeanPool-Palomar/Glasner/Result.lean#L18) | [5807](Standalone/Glasner.lean#L5807) |
| `Katznelson.Glasner.Ladder.no_characters` | [Result.lean:34](LeanPool-Palomar/Glasner/Result.lean#L34) | [5823](Standalone/Glasner.lean#L5823) |
| `Katznelson.Glasner.Ladder.act_cont` | [Result.lean:53](LeanPool-Palomar/Glasner/Result.lean#L53) | [5842](Standalone/Glasner.lean#L5842) |

## File integrity

The [checksum list](SHA256SUMS) covers this directory except for the checksum list itself. On a system with GNU coreutils, run `sha256sum -c SHA256SUMS` here on an unmodified LF checkout. The checksums identify the files; they are not a review of the mathematics.
