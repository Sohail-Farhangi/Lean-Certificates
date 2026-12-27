module
public import Revision.ZAPCover

/-! A genuinely moving label has at most one encounter with any fixed label. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
namespace Branch
variable {i d : ℕ} {Q W : Set Poly} {p q a : Poly}
def spin (q : Poly) (n : ℤ) (p : Poly) := q + taylor n (p-q)

theorem long_away (h : d+1 < (p-q).natDegree) (r : Poly) :
    ∀ᶠ n : ℤ in atTop, ¬ Near d (spin q n p) r := by
  let S := {n : ℤ | Near d (spin q n p) r}
  have hs : S.Subsingleton := by
    intro a ha b hb
    obtain ⟨j,hj⟩ : ∃ j : ℕ, (p-q).natDegree = j+1 := ⟨(p-q).natDegree-1,by omega⟩
    have hn : p-q ≠ 0 := by intro he; simp [he] at h
    have hu := (show Near d _ _ from ha).trans (show Near d _ _ from hb).symm
    have he := coeff_eq_zero_of_natDegree_lt
      (show (spin q a p - spin q b p).natDegree < j from lt_of_le_of_lt hu (by omega))
    rw [spin,spin,add_sub_add_left_eq_sub,coeff_sub,next_coeff hj,next_coeff hj,
      sub_eq_zero,add_left_inj] at he
    exact mul_left_cancel₀ (mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr hn)) he
  obtain ⟨k,hk⟩ := hs.finite.bddAbove
  exact (eventually_gt_atTop k).mono fun n hn he => hn.not_ge (hk he)
end Branch

end Katznelson.Lifting.Averaging.ZeroMean
end
