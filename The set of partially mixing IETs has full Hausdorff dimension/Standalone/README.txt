The set of partially mixing IETs has full Hausdorff dimension
=============================================================

Sohail Farhangi, manuscript dated 26 December 2026
Theorems A, B and C | Lean 4.36.0-rc1 | Apache-2.0
Formalization and documentation generated with OpenAI Codex. See NOTICE.

Start here
----------

PartialMixing.lean contains the entire proof, with only Mathlib imports.
To read the statements first, search for "namespace PMix.Submission" near
the end of the file. The targets use only standard Lean and Mathlib terms:

    421149  PMix.Submission.theoremA     Full dimension of both unions
    421176  PMix.Submission.theoremB     Equality at small fixed coefficients
    421203  PMix.Submission.theoremC     Common first-order dimension deficit

For the additional maximum formula and the uniqueness of the pressure
roots, see PMix.Lebesgue.theoremB_pressure_completed. The supplementary
PMix.Fixed.Prism.explicitConstant expresses the leading constant as an
attained finite minimum in induced coordinates. This does not identify
it with the stratum-volume expression (1.2) or certify numerical values.

Here k >= 4 and 0 < alpha < 1. Take the supremum over all orders in
normalized length coordinates. Write P for the Hausdorff dimension with
partial mixing coefficient at least alpha and D for the dimension with
the additional rigidity inequality of weight 1 - alpha. Partial mixing
uses a liminf over all times. For rigidity a single escaping sequence
must work for all measurable test sets.

In A the coefficient may vary with the exchange. Both unions have
dimension k - 1, even when every interior cut must be a discontinuity.
In B the coefficient is fixed and sufficiently small, and no genuine-cut
condition is imposed. Then D = P. In C the deficits k - 1 - D and
k - 1 - P, with either convention on cuts, are asymptotic to
c_k times alpha^(k-1) log(1/alpha), with the same c_k > 0.

The proof is assembled in dependency order. Module headings in the
one-file version correspond to paths in the companion LeanPool-Palomar
directory: for example, PCoeff.CompletedPressure corresponds to
PCoeff/CompletedPressure.lean. Read its COVERAGE.md for a longer tour
of the arguments. In this file the line guide below lists selected
headings in reading order, not file order.

File details
------------

421,237 lines, 5,478 sections, 13,133,288 bytes (UTF-8, LF)
SHA-256: 1f47d0159138c5be9ed8849072d66766f795383b084299a8f5ef28d6396364bc

Checking the proof
------------------

Start in this Standalone directory with elan and Lake installed. Use the
committed lean-toolchain, lakefile.toml and lake-manifest.json. For a
conventional build on a machine with ample memory:

    lake exe cache get
    lake build PartialMixing
    lake env lean -j1 -DwarningAsError=true Index.lean
    lake env lean -j1 -DwarningAsError=true Audit.lean
    lake env lean -j1 -DwarningAsError=true --run Replay.lean
    lake env leanchecker -v PartialMixing

Compiling one very large module can require much more memory than the
modular project. For a smaller memory footprint the following alternative
uses Compile.lean. Use a fresh shell in a clean Standalone directory and run
"lake exe cache get". Then use these commands (POSIX shell):

    export LEAN_PATH="$PWD"
    lake env lean -j6 -DwarningAsError=true --run Compile.lean
    lake env lean -j1 -DwarningAsError=true Index.lean
    lake env lean -j1 -DwarningAsError=true Audit.lean
    lake env lean -j1 -DwarningAsError=true --run Replay.lean
    lake env leanchecker -v PartialMixing

In PowerShell replace the export line by:

    $env:LEAN_PATH = $PWD.Path

The alternative writes PartialMixing.olean and its companion files
directly in this directory. Do not mix these commands with a previous
Lake build: check which copy you import. A direct Lean invocation with
the pinned external dependencies on LEAN_PATH is also sufficient.

Compile.lean is a command-line helper, not a dependency of the proof.
It runs Lean's own parser and command elaborator in one continuous
environment and reports diagnostic tasks in batches. Its initializer
call is for running imported elaborators. The proof itself imports no
helper, comparison challenge, or local module. The driver takes no
arguments and checks for twelve named theorems before writing output.

Index.lean restates the definitions and checks applicability to the
completed-measure statements, including the pressure formula. Audit.lean
checks transitive axiom dependencies, including private declarations.
Replay.lean imports the external dependencies into a separate environment,
rejects project axioms and replays the project declarations with Lean's
kernel. It lists the generated compiler implementation records it skips.
The separate leanchecker command uses the tool provided with Lean.

The comparison-only input with three unproved statements is confined to
the modular project. For the same comparison in this edition, use its
Palomar/Challenge.lean and Compare.lean in a separate working copy,
preserving the Palomar subdirectory. In the copy of Compare.lean change

    let sol ← importModules #[{ module := `Palomar.Solution, importAll := true }] {}

to

    let sol ← importModules #[{ module := `PartialMixing, importAll := true }] {}

With the Standalone directory on LEAN_PATH as above, run:

    lake env lean -j1 -o Palomar/Challenge.olean Palomar/Challenge.lean
    lake env lean -j1 -DwarningAsError=true --run Compare.lean

Only this comparison input is expected to warn about placeholders. Do
not import it into the proof.

The verification record in the parent folder distinguishes local checks
from external review and lists the observed results.

Line guide to PartialMixing.lean
================================

Conclusions and conventions
---------------------------

421131  Palomar.Solution
        Three review targets in Mathlib notation
 70888  PMix.Manuscript
        A for completed-measure tests
407463  PCoeff.CompletedLevels
        B: equality for small fixed positive coefficients
407502  PCoeff.CompletedPressure
        B: attained maximum and unique pressure roots
407542  PCoeff.CompletedAsymptotics
        C: common first-order term, four expansions
407689  PCoeff.ChartConstant
        Finite minimum in induced coordinates
   259  PMix.Exchange
        Permutation convention and half-open intervals
   227  PMix.Dynamics
        Two mixing and rigidity predicates
   707  PMix.Completed
        Conversion to Lebesgue-measurable tests
   584  PMix.Statement
        Length spaces, genuine cuts, dimensions of unions
 75193  PCoeff.Statement
        Fixed coefficients, dimensions, expansions

Proof of A
----------

 70847  PMix.TheoremA
        Final comparison and conclusion
  9671  PMix.Bounds
        Upper bound and reduction to genuine cuts
 10366  PMix.EvenReduction
        Passage between sizes
 10217  PMix.Product
        One-dimensional gain by slicing
 27122  PMix.FavorableAtlas
        Dimension of the constructed family
 67285  PMix.FavorableComparison
        Comparison required on every regular path
 67246  PMix.ProductComparison
        Product bound on escaping graph limits
 27408  PMix.Extraction
        Complementary coefficients from near returns
 67430  PMix.TheoremViews
        Choose a view of a graph limit
 67054  PMix.DepthProduct
        Off-diagonal identity
 69862  PMix.ScreenLimit
        Relations between adjacent floors
 70704  PMix.OffFactor
        Factorization
 70252  PMix.OffStationary
        Stationarity of the limit
 70768  PMix.OffUniform
        First marginal and normalization

Proof of B
----------

164538  PCoeff.TheoremB
        Pressure formula and equality
112349  PCoeff.Peak
        Selection of candidate orders
164373  PCoeff.ShiningFamily
        Marked return sections
 76253  PCoeff.Window
        Safety of every realization of a word
 76712  PCoeff.Root
        Existence and uniqueness of pressure roots
 76774  PCoeff.Location
        Location of the root as the coefficient decreases
 92270  PCoeff.Section
        Upper and lower dimension tasks
164454  PCoeff.TrapReach
        Reachability estimate for the lower bound
164409  PCoeff.ShiningFormula
        Comparison of the two dimensions
164493  PCoeff.PressureMaximum
        Attainment of the maximum

Proof of C
----------

407443  PCoeff.TheoremC
        Assemble the common asymptotics
275483  PCoeff.FlintGoal
        Final sufficient estimate
274936  PCoeff.TwinGoal
        Symmetric test sections
273358  PCoeff.SolitaryGoal
        Discard sections with faster loss
274883  PCoeff.TwinReverse
        A solitary section
273401  PCoeff.HingeAll
        Positivity
226219  PCoeff.FixedLeading
        From local probabilities to pressure signs
273143  PCoeff.BulkSelect
        Selection of the coefficient
121972  PCoeff.Loss
        Compare the four losses
269859  PCoeff.GateVisit
        Limit of a normalized site volume
270566  PCoeff.GateFirst
        Finite first moment
275211  PCoeff.FlintCover
        Residual part of the cover
275392  PCoeff.FlintLimitGoal
        Sufficiency of negligibility
407245  PCoeff.WalnutPins
        Negligible residual sets
407061  PCoeff.WalnutNoPivot
        Final pivot contradiction
