# Verification record

**Source.** Sohail Farhangi, [*Sharp s-nice recurrence without the van der Corput property*, arXiv:2611.28496v2](https://arxiv.org/abs/2611.28496v2). The [coverage guide](LeanPool-Palomar/COVERAGE.md) gives the exact mapping from the article to 30 Lean targets, including the strict simultaneous version in Section 5 and both appendices. The error refinement in Remark A.5 is omitted. The certificate proves the stated equivalence involving Question 5.2, not the truth of the two equivalent propositions.

| Source retrieved | SHA-256 |
|---|---|
| [Version 2 PDF](https://arxiv.org/pdf/2611.28496v2) | `1b460900f22cdfe0263b9b650e5177da3ee8bd430beeadf388019efb42f6169d` |
| [Version 2 source archive](https://arxiv.org/src/2611.28496v2) | `70521fa913e3d9178d55475dfcd11e61ee8cce07f12d10e94ea4ceebf9800e7a` |

## Local verification

The Lean code was generated with OpenAI Codex for the author. Both editions were built with Lean 4.36.0-rc1 and Mathlib commit `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`. For the local Lake runs, the nine packages in the manifest were resolved to existing checkouts at their pinned revisions using a package-path override. The distributed manifests use the Git revisions, not local paths. No other research certificate is a dependency.

| Check | Modular | Standalone |
|---|---|---|
| Elaboration | 80 source modules, aggregate and solution | One proof file, 6,516 lines |
| Project declarations checked for transitive axioms | 1,157, including 184 private | 1,103, including 184 private |
| Kernel comparison with challenge | 30/30 targets, 84 types, 50 definition bodies, 0 errors | 30/30 targets, 84 types, 50 definition bodies, 0 errors |
| Kernel replay | All 1,157 project declarations in one replay | `leanchecker -v Sharp` passed |
| Proof placeholders | 0 | 0 |

Both axiom audits include auxiliary and private declarations and allow only `propext`, `Classical.choice` and `Quot.sound`. The modular count includes solution aliases; merging modules also changes the number of compiler-generated declarations.

The [challenge](LeanPool-Palomar/Palomar/Challenge.lean) contains the 30 intentional statement holes. It is built separately and is absent from both proof dependency graphs. [Compare.lean](LeanPool-Palomar/Compare.lean) checks reachable statement types and defining bodies in separate environments, then asks the kernel to type-check a fresh theorem with each challenge type and its solution constant. For the single-file comparison the same solution aliases were compiled against the standalone library on a separate search path. The [single-file proof](Standalone/Sharp.lean) does not require any of that comparison machinery.

## Replay details

[Replay.lean](LeanPool-Palomar/Replay.lean) starts from only the external imports and submits all modular project declarations to Lean’s kernel in one environment. Its declaration count matches the axiom audit. It passed. The separate invocation of `leanchecker -v Palomar.Solution` also passed.

The stronger **fresh kernel replay also passed**. This command takes the complete solution and its imports back to an empty Lean environment (including replaying the imported dependencies). It ran with one worker on the verification machine and completed in about nine minutes:

```sh
lake env leanchecker -v --fresh Palomar.Solution
```

The Windows batch command `leanchecker -v Sharp` on the **modular** project, which dispatches a task for every module with this prefix, terminated with Windows status `0xC0000005`. This happened both with and without the solution module on the command line and also with one worker. It did not report a rejected declaration. The same command on the **standalone** project completed successfully. For the modular project use the reproducible single-environment replay above.

As an additional interface check, a local client importing only `Sharp` derived the expanded nested statement (including the explicit Fourier integrals) and the real Boolean witness with its normalization and correlation equations. The same client elaborated against each edition.

These checks use Lean’s own kernel. They are not external certification, a claim of registry acceptance, or an independent human check that the formal definitions match the prose.

* [Modular reproduction commands](LeanPool-Palomar/README.md)
* [Standalone reproduction commands and line numbers](Standalone/README.txt)
* [SHA-256 inventory](SHA256SUMS), covering this record and all distributed files except the inventory itself
