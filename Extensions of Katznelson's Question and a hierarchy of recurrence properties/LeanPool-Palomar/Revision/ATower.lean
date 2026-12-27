module
public import Revision.AFactor
public import Revision.AReturn

/-! Section 21.2, the rigidity argument for the second generator of a jointly ergodic tower. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

/-- Approximation on a tower limit in its Hilbert-space formulation. One may
even use a total collection of earlier subspaces rather than an increasing
cofinal sequence: annihilating them all is equivalent to vanishing. -/
def Total {P : Plane} {I : Type} {Z : I → Plane} (q : ∀ i, QuotientMap P (Z i)) :=
  ∀ x : P.H, (∀ i y, ⟪x,(q i).pull y⟫ = 0) → x = 0

/-- Countable-height compact towers for pairs of commuting transformations.
Ergodicity below a successor means joint ergodicity. The cover above it is
not required to be ergodic. -/
inductive Joint : Plane → Prop where
  | point (P : Plane) (h : Subsingleton P.X) : Joint P
  | step {Z P : Plane} (h : Joint Z) (he : Z.ergodic) {K : Type} [Group K]
      [MetricSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
      [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
      (p : Bundle Z P ν) : Joint P
  | limit {P : Plane} {I : Type} [Countable I] (Z : I → Plane)
      (h : ∀ i, Joint (Z i)) (q : ∀ i, QuotientMap P (Z i)) (ht : Total q) : Joint P

theorem joint_rigidity {V : Times} (hv : Windows V) {P : Plane} (h : Joint P) :
    Resolves V P := by
  induction h with
  | point P h =>
    intro x _
    exact Lp.ext ((P.u_ae _ _).trans (ae_of_all _ fun _ => congrArg x (h.elim _ _)))
  | step h he p ih => exact p.resolves hv.hits he ih
  | limit Z h q ht ih =>
    intro x hx
    apply sub_eq_zero.mp
    apply ht
    intro i y
    rw [← (q i).equation,map_sub,(q i).intertwine,ih i _ ((q i).descend hx),sub_self,
      inner_zero_left]

end Katznelson.Lifting.Averaging
end
