module

public import PCoeff.FlagEmbed
public import PCoeff.FlagLinear

/-! # The total height controls all coordinates of a signed vector in the cone -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


theorem up_le (hx : x ∈ cone p) (i : Fin k) : up p x i ≤ height p x i :=
  le_add_of_nonneg_right (hx.2 i)
theorem dn_le (hx : x ∈ cone p) (i : Fin k) : dn p x i ≤ height p x i :=
  le_add_of_nonneg_left (hx.1 i)

theorem height_le (hx : x ∈ cone p) (i : Fin k) : height p x i ≤ total p x := by
  rw [total_eq]
  exact single_le_sum (fun j _ ↦ height_nn hx j) (mem_univ i)

theorem total_nn (hx : x ∈ cone p) : 0 ≤ total p x := by
  rw [total_eq]
  exact sum_nonneg fun i _ ↦ height_nn hx i

theorem Standard.norm (h : Standard p) (hx : x ∈ cone p) : ‖x‖ ≤ total p x := by
  refine (pi_norm_le_iff_of_nonneg (total_nn hx)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  rcases h.recover i with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [hj x]
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (hx.1 i)).trans ((up_le hx j).trans (height_le hx j)),
       (sub_le_self _ (hx.1 j)).trans ((up_le hx i).trans (height_le hx i))⟩
  rw [hj x]
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_self _ (hx.2 j)).trans ((dn_le hx i).trans (height_le hx i)),
     (sub_le_self _ (hx.2 i)).trans ((dn_le hx j).trans (height_le hx j))⟩

end Suspend

end PMix.Fixed
