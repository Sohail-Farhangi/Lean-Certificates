# The set of partially mixing IETs has full Hausdorff dimension

Lean certificates for **Theorems A, B and C** of Sohail Farhangi's
26 December 2026 manuscript. The [coverage guide](LeanPool-Palomar/COVERAGE.md)
explains the statements, hypotheses, proof structure and scope. The new
formalization and documentation were generated with OpenAI Codex.
See [credits](LeanPool-Palomar/NOTICE) and [license](LeanPool-Palomar/LICENSE).

## What to open

| Purpose | Entry point |
| --- | --- |
| Read the three review statements and proofs | [A](LeanPool-Palomar/Palomar/Solution.lean#L23) · [B](LeanPool-Palomar/Palomar/Solution.lean#L50) · [C](LeanPool-Palomar/Palomar/Solution.lean#L77) |
| Read B's attained maximum formula | [CompletedPressure.lean](LeanPool-Palomar/PCoeff/CompletedPressure.lean) |
| Read C's four expansions | [CompletedAsymptotics.lean](LeanPool-Palomar/PCoeff/CompletedAsymptotics.lean) |
| Check the finite induced minimum for the constant | [ChartConstant.lean](LeanPool-Palomar/PCoeff/ChartConstant.lean) |
| Rebuild the modular project | [Instructions](LeanPool-Palomar/README.md) and [local verification record](LeanPool-Palomar/VERIFICATION.md) |
| Read the complete proof in one file | [PartialMixing.lean](Standalone/PartialMixing.lean) and [line guide](Standalone/README.txt) |

[PMix.lean](LeanPool-Palomar/PMix.lean) and [PCoeff.lean](LeanPool-Palomar/PCoeff.lean)
list the 1,106 and 4,320 modules in their respective subdirectories. A dot maps to a folder separator:
`PMix.TheoremA` means [PMix/TheoremA.lean](LeanPool-Palomar/PMix/TheoremA.lean).

The one-file proof is large. If GitHub does not display its contents,
use the raw file or download the repository and open it locally.

## Provenance and integrity

* [Parentless modular snapshot](https://github.com/Sohail-Farhangi/Lean-Certificates/tree/ecb894fb5097374e9a971dfa3b8237daba22de8c):
  `ecb894fb5097374e9a971dfa3b8237daba22de8c`.
* Branch at publication: `palomar/partially-mixing-iets`. Its root tree is
  `7cf88fd49058826e951809ea7a61221270a8cbf9`, identical to the
  `LeanPool-Palomar` subtree here. Compare tree IDs to check names,
  modes and file contents without relying on a working tree's line endings.
* Both editions use Lean `v4.36.0-rc1` and Mathlib
  `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`. The nine local
  dependency checkouts had the revisions in the committed manifest;
  their tracked Lean sources and Lake configurations showed no diffs.
* [SHA256SUMS](SHA256SUMS) covers every other file in this folder.
  Run `sha256sum -c SHA256SUMS` from this directory on an unmodified
  archive or checkout with line-ending conversion disabled.

## Modular checks

All 5,480 proof-library source files were matched byte for byte with
the saved local certificate. The release adds the review targets and
separate verification tools.

The modular source and proof audits, statement checks and kernel replay
are detailed in the [project record](LeanPool-Palomar/VERIFICATION.md).
The audit examined 29,320 local declarations including 3,185 private names.
The kernel replay checked 29,385 records from 5,481 modules, excluding
49 generated compiler implementations. These are different counts:
imported declaration names versus records submitted to the kernel.

Only the separate comparison input [Challenge.lean](LeanPool-Palomar/Palomar/Challenge.lean)
contains three intentional statement placeholders. The solution does not
import it. The comparator loads two environments separately and checks a
kernel witness for each theorem at its independent challenge type. These
targets cover A, the equality in B and the asymptotic statement in C;
B's additional pressure formula has its own proof and statement check.

## Standalone checks

[PartialMixing.lean](Standalone/PartialMixing.lean) is one Lean module,
not a wrapper around a precompiled project. Its 214 direct imports are
all Mathlib modules. It contains the proof sections in dependency order
and the three review declarations. It does not include the challenge.

To combine the sources, the module headers were consolidated, section
boundaries closed explicitly, and imports-only files omitted. A shared
environment exposes names and simplification lemmas that are not visible
in the corresponding isolated imports. In particular, the file qualifies
short names such as `Thread`, `point` and `cost`, and a simplification in
`PMix.SlideBalance` closes directly with `simp`.

A source comparison matched the 5,478 body sections against the
staged modular sources (including `Palomar.Solution`). The omitted files
`PMix.lean`, `PCoeff.lean` and `PCoeff/LineageLaw.lean` contribute no
bodies. Ignoring module wrappers and trailing whitespace, the line
changes were 480 lines of name qualification and the simplification
just mentioned. This textual comparison is separate from the kernel
checks below.

An ordinary command-line elaboration trial on a preliminary assembly
reached the local memory ceiling. The complete check reported below used
the [bounded-memory driver](Standalone/Compile.lean) with the pinned
toolchain and existing external dependencies. It invokes Lean's parser,
command elaborator and module linters, with warnings treated as errors.
It reports diagnostics in batches but keeps one parser and environment
for the whole source. No project object is imported. The driver runs
separately from the proof; its initializer call is not an assumption in
any declaration. With six Lean workers the Windows process peaked at
13,717 MiB of sampled private memory. This is not a minimum RAM estimate.
The driver rejected both an invalid proof and a valid but
incomplete test file. The [reader guide](Standalone/README.txt) explains
how to run the checks.

The final one-file source has SHA-256
`1f47d0159138c5be9ed8849072d66766f795383b084299a8f5ef28d6396364bc`.

[Index.lean](Standalone/Index.lean) redefines the measurable-set tests,
Euclidean dimensions and exchange and applies the completed-measure
theorems. [Audit.lean](Standalone/Audit.lean) checks every imported
local declaration against `propext`, `Classical.choice` and `Quot.sound`.
[Replay.lean](Standalone/Replay.lean) replays the one-file module in an
environment containing only its external imports. The stock `leanchecker`
was also run with the explicit module name `PartialMixing`.

```text
Checked through line 421238 (176253 commands); errors so far: false
Checked 28406 local declarations including 3097 private names.
Replayed 28357 declarations from 1 modules. Skipped 49 compiler implementations.
replaying PartialMixing
```

A combined module and a library of thousands of modules need not have
the same generated declarations or private names. The comparison here
uses the actual statements and the definitions they depend on, not
equality of the declaration counts.

The same independent challenge types were tested against the standalone
proof using [Compare.lean](LeanPool-Palomar/Compare.lean) with only its
solution-module import changed to `PartialMixing`.

```text
Kernel accepted PMix.Submission.theoremA at the independent challenge type.
Kernel accepted PMix.Submission.theoremB at the independent challenge type.
Kernel accepted PMix.Submission.theoremC at the independent challenge type.
```

## Comparing the two editions

[Bridge.lean](Bridge.lean) imports the proofs into **separate**
environments. Starting from twelve named conclusions, it compares their
types and follows local constants in those types and in the bodies of
definitions reached this way. It checks constructor lists and follows
constructors as well. It allows definitional equality in both kernel
environments when structural comparison is insufficient. It does not
require the same tactic scripts or compare the proofs of named results.

The first name-by-name comparison encountered generated helpers with
different names. Lean can reuse a proof or a pattern matcher from an
earlier section when both sections are in the same module. For local
`_proof_*` and `match_*` auxiliaries, the checker substitutes the stored
body at the occurrence's universe arguments. It checks the expanded
expression against the original in its own environment before comparing
the two editions. Remaining project symbols encountered are followed
in both directions. The counts below are after expansion; helpers are
not counted again as separate declarations.

```text
Targets: 12; local types: 376; definition bodies: 276; pairs with expansions: 33; nonstructural conversions: 9; mismatches: 0.
```

To reproduce after building both projects with Lake, start in the
`LeanPool-Palomar` directory. In a POSIX shell, run:

```sh
LEAN_PATH="$(cd ../Standalone/.lake/build/lib/lean && pwd)" lake env lean -j1 -DwarningAsError=true --run ../Bridge.lean
```

If the one-file proof was built directly with the bounded-memory driver,
replace `../Standalone/.lake/build/lib/lean` by `../Standalone`. Both
environments are loaded at once, so this comparison can use substantially
more memory than the statement check alone.

## Scope

The proof establishes both full-dimension statements over all orders,
the small-coefficient equality with its attained pressure formula, and
the first-order term in (1.1) for both dimensions with either convention
on cuts. It also proves an attained minimum in return-section coordinates.
The identification with the geometric volume expression in (1.2) and
its numerical illustrations are **not** certified. The manuscript is
not bundled. These are local Lean checks, not a formal statement about
the TeX source, external peer review, or Palomar acceptance.
