module
public import Revision.ZAPAway

/-! Shifts preserve relative distances and lower distances to the original label by at least one grade. -/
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
theorem pair_spin (n : ℤ) (p q r : Poly) :
    spin q n p - spin q n r = taylor n (p-r) := by
  rw [spin,spin,add_sub_add_left_eq_sub,← map_sub,sub_sub_sub_cancel_right]

theorem preserve_spin {n : ℤ} (h : Near d (spin q n p) (spin q n a)) :
    Near d p a := by
  unfold Near at h; rwa [pair_spin,natDegree_taylor] at h

theorem lower (n : ℤ) (h : Near (d+1) p q) : Near d (spin q n p) p := by
  unfold Near
  rw [spin,show q + taylor n (p-q) - p = taylor n (p-q) - (p-q) by abel]
  exact difference h n

theorem spin_within {n : ℤ} (hp : p.natDegree ≤ d+1) (hq : q.natDegree ≤ d+1) :
    (spin q n p).natDegree ≤ d+1 :=
  plus_degree hq (by rw [natDegree_taylor]; exact minus hp hq)

theorem avoid {p r q : Poly} (h : ¬ Near d p r) :
    ∀ᶠ n : ℤ in atTop, ¬ Near d (spin q n p) r := by
  rcases lt_or_ge (d+1) (p-q).natDegree with h'|h'
  · exact long_away h' r
  exact Eventually.of_forall fun n hn => h ((lower (p:=p) (q:=q) n h').symm.trans hn)
end Branch

end Katznelson.Lifting.Averaging.ZeroMean
end
