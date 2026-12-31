# Verification — Theorems A, B and C

This is a local verification record for the modular sources, not a
report of external review. See [COVERAGE.md](COVERAGE.md) for the
mathematical scope and [README.md](README.md) for reproduction commands.

* Sohail Farhangi, *The set of partially mixing IETs has full Hausdorff
  dimension*, 26 December 2026, main theorems `thm:free`, `thm:exact` and
  `thm:sharp` (equation (1.1)).
* TeX file `Partially_mixing_IETs_full_Hausdorff_dimension.tex`, SHA-256
  `12E89C7D905759C107FA914E60EC8D72F5EEF5E05CF612A2632203D5331AD43B`.
* Toolchain `leanprover/lean4:v4.36.0-rc1`, Lean commit
  `c9afcddf514a6772bd4d649f7cfc04eff0b9f15e`.
* mathlib commit `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`.

## Statement and proof checks

The libraries were compiled incrementally on Windows with pinned local
dependencies. The PCoeff and PMix developments and the final solution
were checked with warnings treated as errors. The 5,480 non-challenge
library modules comprise 4,321 PCoeff, 1,107 PMix, 6 IET and 46 Mixing
modules, counting both umbrellas. The release also checks the separate
Palomar.Solution module. The 1,159 files in the earlier Theorem A
certificate's proof closure match its SHA-256 inventory. This record
distinguishes local compilation and kernel replay from a clean Lake
build on another machine.

The three public review targets contain no project-specific constants in
their statements. [Compare.lean](Compare.lean) loads the Mathlib-only
challenge separately from the solution, checks the import boundary,
checks definitional equality of the target types and asks the kernel
to accept the solution declaration at each challenge type.

```text
Kernel accepted PMix.Submission.theoremA at the independent challenge type.
Kernel accepted PMix.Submission.theoremB at the independent challenge type.
Kernel accepted PMix.Submission.theoremC at the independent challenge type.
```

[Statements.lean](Statements.lean) independently redefines the
permutation action, normalized lengths and test properties. Its three
examples check direct applicability of the completed-measure theorems,
including the real-valued maximum of pressure dimensions. This check
also passed. The three intentional placeholders in the comparison-only
challenge are never imported into the solutions or the proof audit.

## Full audit and replay

[Audit.lean](Audit.lean) imports all project bodies and checks the
transitive axiom set of each local declaration, including private names.

```text
Checked 29320 local declarations including 3185 private names.
'PMix.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound]
'PMix.Lebesgue.theoremA_completed' depends on axioms: [propext, Classical.choice, Quot.sound]
'PMix.Fixed.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PMix.Fixed.equalityB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PMix.Lebesgue.theoremB_completed' depends on axioms: [propext, Classical.choice, Quot.sound]
'PMix.Lebesgue.theoremB_pressure_completed' depends on axioms: [propext, Classical.choice, Quot.sound]
'PMix.Fixed.theoremC' depends on axioms: [propext, Classical.choice, Quot.sound]
'PMix.Lebesgue.theoremC_completed' depends on axioms: [propext, Classical.choice, Quot.sound]
'PMix.Fixed.Prism.explicitConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
'PMix.Submission.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound]
'PMix.Submission.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound]
'PMix.Submission.theoremC' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[Replay.lean](Replay.lean) starts from an external-only environment and
replays the library and public solution with Lean's kernel. The script
rejects project axioms and unexpected non-kernel declarations. The only
exclusions are generated implementations ending in `._unsafe_rec` or
`.ctorIdx._impl`; each is named in the output.

```text
Replayed 29385 declarations from 5481 modules. Skipped 49 compiler implementations.
Lean peak private MiB: 11103
```

The audit counts imported declaration names; the replay counts records
submitted to the kernel. These counts differ. The [trace](Trace.lean)
is a third, narrower check: it follows dependencies in the types and
proof bodies of selected targets. Counts on different paths overlap.

```text
PMix.Fixed.theoremB: 13730 local declarations in 2387 modules.
PMix.Fixed.theoremC: 20540 local declarations in 4523 modules.
PMix.Lebesgue.theoremB_pressure_completed: 13747 local declarations in 2391 modules.
PMix.Lebesgue.theoremC_completed: 20556 local declarations in 4527 modules.
PMix.Fixed.Prism.explicitConstant: 20551 local declarations in 4526 modules.
```

The source alignment is by inspection and by the statement checks, not a
formal assertion concerning a TeX file. The project proves the common
positive constant and an attained minimum in induced coordinates. It
does not establish the identification with the particular stratum
volume formula (1.2), its numerical examples, or every intermediate
argument of the manuscript. No Palomar registration, external comparator
result or referee judgment is implied.
