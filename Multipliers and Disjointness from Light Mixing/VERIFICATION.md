# Verification record

## Scope

[The coverage guide](LeanPool-Palomar/COVERAGE.md) maps all 29 numbered statements of *Multipliers and disjointness from light mixing* to the formal development. It lists the main proof variants and identifies external inputs in the applications of cited flow theorems. The 50 comparison targets include multiple parts of some statements and further results in the exposition.

The manuscript source was `Multipliers_and_disjointness_from_light_mixing.tex` with SHA-256 digest `eb4639e6000ae28f369a98c8203406dd6c6dab759fa388424260f55b4c527da3`. The source files were generated with OpenAI Codex for Sohail Farhangi, the submitting contributor.

## Local checks

The checks used Lean 4.36.0-rc1, the pinned Mathlib revision `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6` and its compiled dependencies. The project was checked by invoking Lean directly on the modules in dependency order, with warnings treated as errors in the proof files. The readmes provide Lake commands for reproduction.

| Check | Modular library and solution | Standalone proof |
|---|---|---|
| Lean elaboration | 45 proof modules, aggregate and solution | One source of 69,944 lines |
| Transitive axiom audit | Checked 8537 declarations, including 1453 private names. Permitted axioms only. | Checked 8123 declarations, including 1311 private names. Permitted axioms only. |
| Challenge comparison | Kernel-checked targets 50/50, declaration types 470, definition bodies 278, errors 0. | Kernel-checked targets 50/50, declaration types 470, definition bodies 278, errors 0. |
| Kernel replay | All proof modules and solution against external imports | `leanchecker -v LightMixing` |
| Proof placeholders | 0 | 0 |

The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The [modular audit](LeanPool-Palomar/Audit.lean) and the [standalone audit](Standalone/Audit.lean) check private declarations as well. The totals differ because of compiler-generated auxiliary declarations and the modular solution aliases.

The [challenge](LeanPool-Palomar/Palomar/Challenge.lean) has 50 intentional placeholders and is excluded from both proof dependency graphs. The [comparison](LeanPool-Palomar/Compare.lean) uses the Lean kernel to check a fresh declaration for each target with the challenge type and the solution constant as proof. For the standalone check the same alias file was compiled against the single-file library in a separate search path.

The installed Windows `leanchecker` crashed twice when given all modular targets together, including a retry with one worker. Its separate runs for `Palomar.Solution` and the full standalone source succeeded. The modular proof library was also checked in full using [Replay.lean](LeanPool-Palomar/Replay.lean). It replayed all 8,537 modular declarations, matching the axiom audit.

The program imports the external dependencies into a fresh environment and submits the project declarations to Lean's kernel together. This replay and `leanchecker` use Lean's own kernel. No independent external proof checker, registry acceptance or human assessment of manuscript fidelity is claimed.

* [Modular build instructions](LeanPool-Palomar/README.md)
* [Standalone build instructions and line index](Standalone/README.txt)
* [Source checksums](SHA256SUMS)
