# Proof index and verification record

**Multiple topological recurrence along generalized polynomials without measurable recurrence**

The source manuscript is dated 23 December 2026. This record identifies the requested assertions by their location in the TeX source, SHA-256 `58161ed5138e4c757957a8ef6179e6a755bea89617f522c061d37256d8776dbd`. That identifier refers to the **TeX file**, not a PDF. The formalization is the artifact here; the manuscript is not redistributed.

## Statements to inspect first

1. [`Witness.Submission.for_infinite_limit`](LeanPool-Palomar/Palomar/Solution.lean#L60) is the most literal version of Theorem A. Its hypotheses are positive periods, divisibility, infinitude of the inverse limit, and $0<\eta<1/2$. It uses the [canonical inverse limit and Haar law](LeanPool-Palomar/Witness/InverseLimit.lean).
2. [`Witness.Submission.theoremA_and_1_4`](LeanPool-Palomar/Palomar/Solution.lean#L49) works directly with a supplied base and its coordinate maps. Its result is [`Conclusion`](LeanPool-Palomar/Palomar/Challenge.lean#L95). The full assertion is one existential statement, including the operator limit on the same witness as part (2d). [`Witness.theoremA`](LeanPool-Palomar/Witness/Main.lean) constructs the objects used by the proof.
3. [`Witness.Tower.Plan.Balanced.limit`](LeanPool-Palomar/Witness/Equation.lean#L12) proves the weak limit from the placement conditions. [`Witness.equation_1_4`](LeanPool-Palomar/Witness/Limits.lean#L44) rewrites it using the positive powers and the filter of tails in $S$. **The rewriting lemma alone is not the existence proof.** See [`Submission.mild`](LeanPool-Palomar/Palomar/Solution.lean#L38) and the joint theorem for the application.
4. The [coverage map and build instructions](LeanPool-Palomar/README.md) explain how ranks, eigenfunctions, analytic lifts, positive powers, exact intersections and reduced spectral measures are represented. The [standalone guide](Standalone/README.txt) points to the corresponding source sections.

## Reproducibility

- **Prover:** Lean 4.36.0-rc1, commit `c9afcddf514a6772bd4d649f7cfc04eff0b9f15e`, x86_64 Windows.
- **Dependencies:** mathlib `3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6`. The build uses the pinned dependency checkouts, with their existing build cache, via local Lake package overrides. The commits of all nine packages in the lockfile were checked. There is no override in the distributed project.
- **Proof closure:** 241 project modules in the modular version (174 Witness, 49 Mixing, 16 Katznelson and 2 Palomar). The standalone file contains 240 source sections; it omits the import-only Witness root. Its 102 external imports are all mathlib modules. The sections were matched to the modular bodies after removing module/import headers, changing the public-section wrapper and closing scopes.
- **Standalone proof SHA-256:** `1cb0accdb8051b52cc4e1d357b490311e5273574c96871d7c85d5fdd17a2a9a2`.

## Check results

Both editions passed `lake check-build`, the requested Lake build, and `Index.lean`, `Audit.lean` and `Replay.lean` with warnings treated as errors. The files in each build directory were hashed against this distribution before and after verification.

| Edition | Declarations inspected for axioms | Private names included | Kernel replay | Compiler entries skipped |
|---|---:|---:|---:|---:|
| Modular (241 modules) | 3,424 | 408 | 3,418 | 10 |
| Standalone (1 module) | 3,259 | 404 | 3,249 | 10 |

The audit counts distinct names in the imported environment. Replay counts the declarations supplied to the kernel in per-module batches. These counts need not add up to the same total across modules. Each replay also checked for the presence of all 29 indexed targets.

- The two `Index.lean` outputs were byte-for-byte identical, including the types of all 29 targets, 38 printed definitions and structures, and the 29 axiom reports. SHA-256 of the output in these builds: `a762cd5000b555b1a24ddea2d3a45d91331e4ee63e5db7229cc3dc5d856d49d0`.
- Both audits found only the three standard axioms listed below. There are no proof placeholders or project axioms.
- The standalone file passed both `lake env leanchecker -v Witness` and `lake env leanchecker --fresh -v Witness`. The second command replays the standalone module **and its imports** into an empty kernel environment. It does not reinstall the toolchain or redownload mathlib.
- A separate standalone build passed the plain command `lake build Witness` with no package overrides and no prior project build artifacts. The nine pinned checkouts and their existing dependency caches were copied into the standard `.lake/packages` location for this test. This was not a test of downloading the dependencies from scratch.

## Two checks from a reader's perspective

These optional tests import only the public entry points. Neither is a dependency of the proof.

- [NonlinearApplication.lean](Examples/NonlinearApplication.lean) obtains Theorem A and specializes both return assertions to the three simultaneous shifts $n^2$, $n\lfloor a n\rfloor$ and $\lfloor\theta+b n^2\rfloor$ for arbitrary real $a,b$ and $0<\theta<1$. The same $S$ works for all three parameters and retains all four witnesses.
- [DyadicApplication.lean](Examples/DyadicApplication.lean) uses periods $2^i$ and $\eta=1/100$. It extracts all four events of measure $>49/100$ with literal empty intersections written using ordinary function iterates. It also extracts the weak limit on the very same fourth system.

After building the respective edition, run these commands from the indicated directories of the main release:

```sh
# From LeanPool-Palomar/
lake env lean -DwarningAsError=true ../Examples/NonlinearApplication.lean

# From Standalone/
lake env lean -DwarningAsError=true ../Examples/DyadicApplication.lean
```

Both tests passed. Their printed axiom reports contained only the three standard axioms.

## What these checks establish

The audit collects transitive kernel dependencies on axioms and permits only `propext`, `Classical.choice` and `Quot.sound`. Replay imports the external libraries into a separate environment and rechecks project declarations in dependency order. It rejects project axioms and requires the named targets to survive replay. Only compiler-generated implementation entries recognized in [Replay.lean](LeanPool-Palomar/Replay.lean) are skipped, not theorem proofs.

These checks concern the Lean statements. They are not an independent proof assistant, a certification of the manuscript's exposition or historical claims, or external peer review. In particular, the construction is allowed to differ from the manuscript's intermediate arguments.

## Declaration index

All names in this table are relative to `Witness`. The order matches [Index.lean](LeanPool-Palomar/Index.lean).

| Target | Modular file | Single-file line |
|---|---|---:|
| `Submission.solve` | [Palomar.Solution:55](LeanPool-Palomar/Palomar/Solution.lean#L55) | [21327](Standalone/Witness.lean#L21327) |
| `Submission.inverseLimit` | [Palomar.Solution:57](LeanPool-Palomar/Palomar/Solution.lean#L57) | [21329](Standalone/Witness.lean#L21329) |
| `Submission.theoremA_and_1_4` | [Palomar.Solution:49](LeanPool-Palomar/Palomar/Solution.lean#L49) | [21321](Standalone/Witness.lean#L21321) |
| `theoremA` | [Witness.Main:13](LeanPool-Palomar/Witness/Main.lean#L13) | [21015](Standalone/Witness.lean#L21015) |
| `equation_1_4` | [Witness.Limits:44](LeanPool-Palomar/Witness/Limits.lean#L44) | [21122](Standalone/Witness.lean#L21122) |
| `Tower.Plan.Balanced.limit` | [Witness.Equation:12](LeanPool-Palomar/Witness/Equation.lean#L12) | [19796](Standalone/Witness.lean#L19796) |
| `positive` | [Witness.Positive:35](LeanPool-Palomar/Witness/Positive.lean#L35) | [17004](Standalone/Witness.lean#L17004) |
| `Torus.Score.analytic_witness` | [Witness.AnalyticWitness:33](LeanPool-Palomar/Witness/AnalyticWitness.lean#L33) | [17633](Standalone/Witness.lean#L17633) |
| `Tower.Ready.two` | [Witness.Three:20](LeanPool-Palomar/Witness/Three.lean#L20) | [20980](Standalone/Witness.lean#L20980) |
| `Placed.odometer` | [Witness.Odometer:33](LeanPool-Palomar/Witness/Odometer.lean#L33) | [17103](Standalone/Witness.lean#L17103) |
| `rank_torus` | [Witness.RankTwo:24](LeanPool-Palomar/Witness/RankTwo.lean#L24) | [21257](Standalone/Witness.lean#L21257) |
| `rank_coin` | [Witness.RankTwo:15](LeanPool-Palomar/Witness/RankTwo.lean#L15) | [21248](Standalone/Witness.lean#L21248) |
| `sheets_swap` | [Witness.Sheets:13](LeanPool-Palomar/Witness/Sheets.lean#L13) | [21195](Standalone/Witness.lean#L21195) |
| `sheets_torus` | [Witness.Sheets:24](LeanPool-Palomar/Witness/Sheets.lean#L24) | [21206](Standalone/Witness.lean#L21206) |
| `Equation14.generated` | [Witness.Generation:41](LeanPool-Palomar/Witness/Generation.lean#L41) | [12547](Standalone/Witness.lean#L12547) |
| `Equation14.singular` | [Witness.Singular:62](LeanPool-Palomar/Witness/Singular.lean#L62) | [13016](Standalone/Witness.lean#L13016) |
| `FlipLimit.rigidity` | [Witness.Limits:51](LeanPool-Palomar/Witness/Limits.lean#L51) | [21129](Standalone/Witness.lean#L21129) |
| `Clock.hasSpectralType` | [Witness.Separable:29](LeanPool-Palomar/Witness/Separable.lean#L29) | [21060](Standalone/Witness.lean#L21060) |
| `Recurring.free` | [Witness.Separable:39](LeanPool-Palomar/Witness/Separable.lean#L39) | [21070](Standalone/Witness.lean#L21070) |
| `Periods.clock_step` | [Witness.InverseLimit:109](LeanPool-Palomar/Witness/InverseLimit.lean#L109) | [4225](Standalone/Witness.lean#L4225) |
| `ColorReturns.allOpenReturns` | [Witness.Arbitrary:17](LeanPool-Palomar/Witness/Arbitrary.lean#L17) | [5114](Standalone/Witness.lean#L5114) |
| `MixingEvents.spectral` | [Witness.EventTest:44](LeanPool-Palomar/Witness/EventTest.lean#L44) | [13390](Standalone/Witness.lean#L13390) |
| `Submission.Spectra.for_system` | [Witness.EventTest:59](LeanPool-Palomar/Witness/EventTest.lean#L59) | [13405](Standalone/Witness.lean#L13405) |
| `Submission.Spectra.representatives` | [Witness.EventTest:67](LeanPool-Palomar/Witness/EventTest.lean#L67) | [13413](Standalone/Witness.lean#L13413) |
| `Equation14.inverses` | [Witness.Onto:66](LeanPool-Palomar/Witness/Onto.lean#L66) | [13090](Standalone/Witness.lean#L13090) |
| `Torus.Score.analytic` | [Witness.Series:45](LeanPool-Palomar/Witness/Series.lean#L45) | [14213](Standalone/Witness.lean#L14213) |
| `finite_tiles` | [Witness.Positive:9](LeanPool-Palomar/Witness/Positive.lean#L9) | [16978](Standalone/Witness.lean#L16978) |
| `Periods.infinite_iff` | [Witness.Infinite:16](LeanPool-Palomar/Witness/Infinite.lean#L16) | [13443](Standalone/Witness.lean#L13443) |
| `Submission.for_infinite_limit` | [Palomar.Solution:60](LeanPool-Palomar/Palomar/Solution.lean#L60) | [21332](Standalone/Witness.lean#L21332) |
