# Verification record — Theorem A

**Interval exchanges with and without flips: spectral disjointness from strong mixing.**
Checked 26 December 2026. The [modular](LeanPool-Palomar/README.md) and
[standalone](Standalone/README.txt) directories are separate Lake projects.
Use one directory at a time. Both use Lean 4.36.0-rc1 and mathlib
`3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`.

## What to check

The following are the three entry points printed by Lean, with their universe
parameters suppressed:

```lean
IET.theoremA        : IET.StatementA
IET.solve           : IET.TheoremA
IET.solve_partition : IET.PartitionTheorem
```

* [Statement](LeanPool-Palomar/IET/Statement.lean) quantifies over signed
  piecewise isometries of bounded intervals with normalized length.
  [IET.lean](LeanPool-Palomar/IET.lean) discharges the final obstruction;
  it takes no hypothesis supplying a result for ordinary exchanges.
* [Partition](LeanPool-Palomar/IET/PaperPartition.lean) gives the geometric
  input without asking for a proof of measure preservation from the user.
  [PaperVectors](LeanPool-Palomar/IET/PaperVectors.lean) proves existence
  of maximal type and formulates the comparison of individual vector
  spectral measures. [Solution](LeanPool-Palomar/Palomar/Solution.lean)
  proves this comparison and all five clauses of the theorem.
* The [proof guide](LeanPool-Palomar/COVERAGE.md) describes the correspondence
  with the manuscript. The [algebra guide](LeanPool-Palomar/ALGEBRA.md)
  explains the more specific section rule used instead of a general
  invariant complement theorem.

## Checks run

The modular build used `lake build Palomar.Solution` (7,699 jobs including
dependencies). The standalone proof was elaborated directly with
`lean -j4 -DwarningAsError=true -o .lake/build/lib/lean/IET.olean IET.lean`
in a separate Lake environment pointing to the locally cached, pinned
dependencies. Its imports contain no project modules. Both editions treat
warnings as errors. The single-file edition has explicit scopes in place of
module boundaries and disambiguates three names. See the two reader guides
for rebuild commands without local paths.

The two [Index.lean](LeanPool-Palomar/Index.lean) outputs were byte-for-byte
identical (SHA-256 `770b44138c68c0d261da8fa028375a96abb32d587a195dc522dbe6d181002462`).
They print the target types, principal definitions, proof of `IET.theoremA`
and axiom lists. This compares the displayed statements and final proof,
not every intermediate proof term.

| Check | Modular | Standalone |
| --- | ---: | ---: |
| Project modules | 421 | 1 |
| Declarations audited | 6,465 | 6,226 |
| Private names included | 625 | 624 |
| Declarations replayed | 6,460 | 6,208 |
| Compiler implementations skipped | 18 | 18 |

Combining modules changes Lean's auxiliary declarations. Of the 239
fewer names in the standalone audit, 230 are the net difference in
nonprivate `._proof_*` names. The rest are eight pattern-matching names,
a simplification lemma, an instance name in the other direction, and one
fewer private name. Both editions were checked separately.

The axiom audit collects dependencies transitively, including private
declarations. For each entry point, the complete list is `propext`,
`Classical.choice`, `Quot.sound`. No project axiom or proof placeholder is
used. The audit and replay enumerate declarations differently; the counts
are not intended to agree.

[Replay.lean](LeanPool-Palomar/Replay.lean) builds a fresh kernel environment
from external imports, checking that no project module is already loaded.
It rejects project axiom declarations and replays the project constants in
dependency order. Only compiler-generated implementations with the two
suffixes listed in that file may be skipped. This uses Lean's own kernel,
not a second independent implementation. The stock `leanchecker -v` check
was also run on `Palomar.Solution` and on the standalone `IET` module.

## Scope and provenance

This AI-generated certificate concerns the formal statements, not every
auxiliary claim, historical reference or argument in the manuscript. No
external Palomar acceptance or peer review is asserted. The included
`Mixing` sources come from the author's earlier Lean development.
Both projects are licensed under Apache-2.0.

[SHA256SUMS](SHA256SUMS) records the exact source bytes of both directories
and this file, excluding the checksum list itself. Verify using
`sha256sum -c SHA256SUMS` in this directory on a checkout without line-ending
conversion.
