A rank-one probability-preserving transformation with simple Lebesgue spectrum
Lean certificate for Theorem 1.1
Sohail Farhangi (submitting contributor)

All new proof code and documentation were generated with OpenAI Codex.
The modified OpenAI and earlier Lean-Certificates material is credited
in NOTICE. The sources are distributed under Apache-2.0.

What is proved
==============

There is an invertible ergodic rank-one transformation of a nonatomic
standard probability space with simple Lebesgue spectrum on the entire
mean-zero space. The proof gives both a unitary equivalence and a vector
whose bilateral orbit is an orthonormal basis. There are no assumptions
on an auxiliary transformation or on a finite polynomial construction.

Read line 11,853 for the expanded result in Mathlib vocabulary,
line 11,809 for the construction in the library's notation and line
11,734 for the general equivalence of the two spectral formulations.
The map acts by inverse pullback. The multiplier is the coordinate
on the complex unit circle with Haar probability measure.

Using this directory
====================

RankOne.lean is the whole proof in one file. It imports Mathlib alone.
Use this directory on its own. The modular project contains another
module named RankOne and should be built in its own directory.

Lean 4.36.0-rc1 and Mathlib 3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6
are pinned here. From this directory run

    lake exe cache get
    lake build
    lake env lean -DwarningAsError=true Index.lean
    lake env lean -DwarningAsError=true Audit.lean
    lake env lean -DwarningAsError=true --run Replay.lean
    lake env leanchecker -v RankOne

Index prints the theorem and its key definitions. Audit checks the
transitive axiom dependencies of every local declaration, including
private helpers. Replay submits the local declarations to a fresh
kernel environment with just the external imports.

The proof uses propext, Classical.choice and Quot.sound. There are
no placeholders or new axioms in this edition. The separate comparison
statement is confined to the modular edition.

RankOne.lean has 11,882 lines. Its SHA-256 digest is
433ae5c43233a18eb13a4849617fa7d93c18e71b03618c5f40badd7eedad9554

Theorems in the file can be used with

    import RankOne
    #check RankOne.Submission.theorem_1_1
    #check RankOne.theorem_1_1
    #check RankOne.model_iff_orbit

Reader guide
============

The entries below give section headings and their line numbers in
RankOne.lean. Each heading is the module name in the companion project.
The order here follows the argument. The file puts the adapted finite
lemmas first. For a narrative explanation of the proof and its relation
to the manuscript, see COVERAGE.md in the modular project.

The theorem and its two formulations
------------------------------------

 11840  Palomar.Solution
        Expanded statement and proof
 11788  RankOne
        The unconditional construction
 11700  RankOne.Orbit
        Equivalence for any complex unitary
 11605  RankOne.UnitCircle
        Haar probability and the complex coordinate

Choosing offsets
----------------

  7001  RankOne.Data
        The two-variable bound and the loss for each column
  7049  RankOne.Trial
        Residuals with almost full coefficient energy
  7492  RankOne.Labels
        A single label for each frequency pair
  7666  RankOne.Round
        Replace each column by a monomial
  7869  RankOne.Modulate
        A perturbation common to all labels
  8037  RankOne.Spread
        Flatten the coefficients while keeping their labels
  8284  RankOne.Modes
        Uniformity in the variable carrying the offset
  8469  RankOne.Sample
        Control the maximum and the mean square
  8700  RankOne.Finite
        Choose the number of offsets before the tower height

From tower polynomials to a dense family on the circle
------------------------------------------------------

  8790  RankOne.Band
        Orthogonality on disjoint frequency intervals
  9001  RankOne.Recipe
        Spacers, positions, heights and exact norms
  9201  RankOne.Weighted
        An error bound for every earlier base
  9326  RankOne.Change
        Summable changes of absolute value
  9417  RankOne.Haar
        Character multipliers and cancellation of phase
  9534  RankOne.Target
        A common phase and a limit for each tower
  9657  RankOne.Cyclic
        Multiplication inside a closed cyclic space
  9789  RankOne.Dense
        Totality in Haar space

The probability space
---------------------

  9883  RankOne.Space
        The two-sided shift and the required cutting rules
 10024  RankOne.Periodic
        A periodic model of finitely many towers
 10122  RankOne.Average
        Uniform random origin and counting
 10221  RankOne.Limit
        An invariant limit satisfying all the rules
 10338  RankOne.Tower
        Tower widths and bounds on the remainder
 10482  RankOne.Windows
        Compact separation and approximation by levels
 10630  RankOne.Rank
        Rank one and nonatomicity

The Koopman operator and the unitary
------------------------------------

 10751  RankOne.Indicators
        The kernel of integration
 10867  RankOne.Koopman
        Pullback by the inverse, including negative powers
 10989  RankOne.Bases
        Normalized base differences and their translates
 11085  RankOne.Total
        Totality in the mean-zero space
 11192  RankOne.Ergodicity
        Fixed vectors and invariant sets
 11270  RankOne.Link
        Exact finite-stage inner products
 11380  RankOne.Gram
        Mixed inner products for arbitrary integer powers
 11463  RankOne.Extension
        Isometric extension from a total family
 11537  RankOne.Equivalence
        Surjectivity, intertwining and the orbit basis

Adapted finite packing lemmas
-----------------------------

    53  OAI.Analysis.Littlewood.ProductProbability
        Selection on a product probability space
   419  OAI.Analysis.Littlewood.Nibble
        An almost perfect matching by successive choices
  1509  OAI.Analysis.Littlewood.Matching
        Pruning exceptional vertices
  1593  OAI.Analysis.Littlewood.Averages
        Moments on finite probability spaces
  1809  OAI.Analysis.Littlewood.FiniteRank
        Independence of integer rows over large prime fields
  2055  OAI.Analysis.Littlewood.Chunks
        Subdivision and counting candidate placements
  2553  OAI.Analysis.Littlewood.DependentMoments
        Control of dependent row pairs
  3066  OAI.Analysis.Littlewood.SlotGraph
        Matching in the auxiliary hypergraph
  3377  OAI.Analysis.Littlewood.SlotParameters
        Simultaneous choice of packing parameters
  3663  OAI.Analysis.Littlewood.IntervalPacking
        Disjoint placement of the signed intervals

Adapted harmonic analysis lemmas
--------------------------------

  4166  OAI.Analysis.Littlewood.BinaryPacket
        Choice of primitive frequency representatives
  4513  OAI.Analysis.Littlewood.Curvature
        Curvature parameters
  4653  OAI.Analysis.Littlewood.Cutoff
        A smooth cutoff of large squared mass
  4725  OAI.Analysis.Littlewood.Gaussian
        Quadratic oscillatory integrals
  5078  OAI.Analysis.Littlewood.QuadraticTail
        Truncation and mass estimates
  5678  OAI.Analysis.Littlewood.Spreading
        Size and energy of the spread coefficients
  6048  OAI.Analysis.Littlewood.SamplingTail
        Uniform control of the sampled quadratic phase
  6311  OAI.Analysis.Littlewood.SamplingEnergy
        Mean-square computation for the samples
  6592  OAI.Analysis.Littlewood.ModeSampling
        Energy and separation of modes
  6781  OAI.Analysis.Littlewood.BlockSampling
        A unique stationary contribution
