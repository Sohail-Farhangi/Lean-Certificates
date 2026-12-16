module
public import Katznelson.Region
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {M P n : ℕ}

def Small (z : Paint n M P) :=
  ∀ i l a, ∑ q : Fin P, ‖cell z i l q a‖ ^ 2 ≤ Real.log M ^ 2

theorem all_small (z : Paint n M P) (hm : Real.exp (4*P+1) ≤ M) :
    Small z ∧ 0 ≤ Real.log M := by
  have hM : 0 < (M:ℝ) := (Real.exp_pos _).trans_le hm
  have he := (Real.le_log_iff_exp_le hM).mpr hm
  refine ⟨?_,by linarith [(Nat.cast_nonneg (α := ℝ) P)]⟩
  intro i l a
  have hh : ∑ q : Fin P, ‖cell z i l q a‖ ^ 2 ≤ ∑ _q : Fin P, (4:ℝ)^2 :=
    sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (entry_bound ..) _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans (by nlinarith [sq_nonneg ((4:ℝ)*P-1),Nat.cast_nonneg (α := ℝ) P])

end Katznelson.FiniteRotation.Table
end
