module
public import Revision.YRCopies
public import Revision.YRAffine
public import Revision.YRPeriodic

/-! For a linear label its conditional expectation at the origin is periodic, with period the leading coefficient. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.RationalPart
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Joining ZeroMean.Realized
variable {Z : Process} {J : Law Z}

theorem linear (h : Moments J) (hs : Stable J) {p : Poly} (hp : p.natDegree = 1)
    (f : Space Z) : J.cond (J.copy p f) ∈ per Z := by
  let d := p.leadingCoeff
  have hd : d ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hp)
  have ht : C (-d) + taylor 1 p = p := by
    have he : taylor 1 p - p = C d := by
      rw [eq_C_of_natDegree_eq_zero
        (Nat.eq_zero_of_le_zero (difference (k:=0) hp.le 1))]
      simp [coeff_sub,next_coeff (d:=0) hp,d]
    rw [map_neg,← he]; abel
  apply in_per hd
  apply ext_inner_left ℝ
  intro v
  have hh := ((power Z).A (-d)).inner_map_map v ((power Z).A d (J.cond (J.copy p f)))
  rw [← (power Z).add,neg_add_cancel,(power Z).zero] at hh
  have hv : J.copy 0 ((power Z).A (-d) v) = J.copy (C (-d)) v := by
    apply copies h
    intro i
    rw [eval_zero,(power Z).zero,eval_C]
  rw [← hh,← J.cond_eq,← J.cond_eq,hv]
  simpa only [ht,map_zero,add_zero] using shift hs (C (-d)) 0 p 1 v f


end Katznelson.Lifting.Averaging.RationalPart
end
