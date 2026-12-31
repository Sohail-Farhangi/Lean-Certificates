module

public import PCoeff.InverseBounds

/-! # Inverse matrix entries and a lower bound for a product row -/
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


theorem inverse_entry (l : List (Arrow (Fin k))) {B : ℝ}
    (h : ∀ x, ‖(product ℝ l)⁻¹ *ᵥ x‖ ≤ B * ‖x‖) (hB : 0 ≤ B) (i j : Fin k) :
    |(product ℝ l)⁻¹ i j| ≤ B := by
  have he := (norm_le_pi_norm ((product ℝ l)⁻¹ *ᵥ (Pi.single j 1)) i).trans
    (h (Pi.single j 1))
  rw [mulVec_single_one,Real.norm_eq_abs] at he
  refine he.trans (mul_le_of_le_one_right hB ?_)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro s
  by_cases hs : s = j
  · subst s; simp
  simp [Pi.single_eq_of_ne hs]

theorem row_bound (H R : Matrix (Fin k) (Fin k) ℝ) {b c : ℝ}
    (hb : ∀ j, |H i j| ≤ b) (hc : ∀ a, |R a j| ≤ c) :
    |(H*R) i j| ≤ k * (b*c) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun a _ ↦
      (abs_mul (H i a) (R a j)).trans_le (mul_le_mul (hb a) (hc a)
        (abs_nonneg _) ((abs_nonneg _).trans (hb a)))

end Suspend

end PMix.Fixed
