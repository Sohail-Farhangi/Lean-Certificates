Interval exchanges with and without flips: spectral disjointness from strong mixing
Theorem A — standalone Lean certificate

All mathematical proofs are in IET.lean. The file imports external library
modules only. You do not need the modular project. The other three Lean
files print the statements, audit axioms and replay the kernel declarations;
they are not imported by the proof.

With Lean 4.36.0-rc1 and the manifest in this directory:

  lake exe cache get
  lake build IET
  lake env lean -DwarningAsError=true Index.lean
  lake env lean -DwarningAsError=true Audit.lean
  lake env lean -DwarningAsError=true --run Replay.lean
  lake env leanchecker -v IET

The only direct package dependency is mathlib, revision
3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6.

Where to read (line numbers for this version):

  10239  IET.Statement: the universal statement and its five conclusions
  10331  IET.PaperPartition: finite signed partitions and the induced map
  34854  IET.LocalConclusion: the pairing on the marked process
  39975  IET.TestPath: construction and transport of the measurable line
  40221  IET.TestReduction: from a hypothetical counterexample to expansion
  41132  IET.LocalLayer: action on the dual layers
  41198  IET.ExtractionModuloClock: finite-coefficient obstruction
  45556  IET.SplitFinal: the measurable section rule
  45639  IET.theoremA : IET.StatementA
  45666  IET.solve : IET.TheoremA
  45668  IET.solve_partition : IET.PartitionTheorem

The geometric target includes mutual singularity for individual spectral
measures. Only the strongly mixing vector is centered. Flips and nonergodic
interval exchanges are allowed; the mixing map need not be invertible.

Section headings preserve the modular source names for use with the modular
COVERAGE.md and ALGEBRA.md guides. Imports were combined, section scopes
closed, and ambiguous references to Path, Regular and mul_apply qualified.
This file includes the relevant parts of the author's earlier Mixing
development. License: Apache-2.0 (see LICENSE). AI-generated certificate.
