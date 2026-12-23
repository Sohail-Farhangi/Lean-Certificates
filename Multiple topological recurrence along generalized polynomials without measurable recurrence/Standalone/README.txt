Multiple topological recurrence along generalized polynomials without measurable recurrence

Theorem A and equation (1.4), manuscript of 23 December 2026
Sohail Farhangi (submitting contributor). Formalization by OpenAI Codex.

Witness.lean contains the whole proof. It has 102 imports, all from
mathlib. None of the other Lean files is needed to use the theorem.
The optional scripts inspect, audit and replay the result.

BUILD

Use elan in this directory, with the supplied lockfile. Lean is pinned
to v4.36.0-rc1. The mathlib commit is
3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6.

  lake exe cache get
  lake build Witness
  lake env lean -DwarningAsError=true Index.lean
  lake env lean -DwarningAsError=true Audit.lean
  lake env lean -DwarningAsError=true --run Replay.lean
  lake env leanchecker -v Witness

For a slower kernel replay that also rechecks the imported declarations:

  lake env leanchecker --fresh -v Witness

This is an alternative to the modular project. Use one edition at a time:
the public declaration names are deliberately the same.

TO USE THE RESULT IN ANOTHER LEAN FILE IN THIS PROJECT

  import Witness
  open Witness Witness.Submission
  #check theoremA_and_1_4
  #check for_infinite_limit
  #print Conclusion
  #print Limit14
  #print axioms solve
  #print axioms inverseLimit

READING MAP (line numbers in Witness.lean)

  13107  Palomar.Challenge. Start with Conclusion. It puts all requested
         properties under one existential quantifier for S. Read the
         four component predicates just above it.
  21277  Palomar.Solution. Theorem A in both coordinate and canonical
         inverse-limit form; for_infinite_limit uses the literal
         infinitude hypothesis.
  21005  Witness.Main. Select common periods and assemble all four
         witnesses. This is the existence proof behind the interface.

    124  Witness.Times. Generalized polynomials and admissibility.
   1906  Witness.Dynamics. Integer actions, products, exact avoidance.
   3758  Witness.Assembly. One set from a sequence of finite tiles.
   4120  Witness.InverseLimit. Natural reductions and normalized Haar.
   4915  Witness.Kronecker. Full eigenfunction factor.
   5035  Witness.Concepts. Two-sheet fibers, rank two, analytic lifts.
   5099  Witness.Arbitrary. Open returns from finite colorings.
  13025  Witness.Onto. Both inverse operator bounds.
  13350  Witness.EventTest. Singularity against strongly mixing systems.
  13429  Witness.Infinite. Infinite limit iff periods tend to infinity.
  16970  Witness.Positive. Tiles that work for all later dilations.
  17073  Witness.Odometer. Two-point extension of the supplied base.
  17398  Witness.FullFactor. The torus Kronecker factor.
  17426  Witness.UniqueSkew. Uniqueness via the two-sheet projection.
  17602  Witness.AnalyticWitness. The complete analytic witness.
  19785  Witness.Equation. Proof of the weak limit for the tower.
  19881  Witness.AllocateAll. Meeting the simultaneous size demands.
  20933  Witness.Mixing. Weak and mild mixing.
  21080  Witness.Limits. Equation (1.4) in positive powers.
  21185  Witness.Sheets. Exact quotient by the limiting involution.
  21234  Witness.RankTwo. The two explicit distal towers.

CONVENTIONS

A time is a natural number and 0 is excluded from S. The inner product
is linear in the second argument. The integer group ZZ uses multiplicative
notation. The generator step acts by pullback by the forward map.
The filter via S means n tends to infinity through S. Limit14 is the
weak operator statement for every pair of vectors. The flip is the
operator of an actual, commuting measure-preserving involution.

Avoids requires a strictly larger measure than 1/2 - eta and literal
empty intersections at all selected times. The witnesses are not
required to live on one probability space. The set S is common.

CREDITS

Apache-2.0; see LICENSE. The file combines the project modules in import
order, preserving their proof bodies and section scopes. The sections
named Katznelson and Mixing reuse earlier proofs in the Lean-Certificates
repository of Sohail Farhangi. The modular README details the source
commits and adaptations. No other certificate is a build dependency.
The formalization covers the requested assertions, not every statement
of the manuscript. No external review or registry acceptance is claimed.
