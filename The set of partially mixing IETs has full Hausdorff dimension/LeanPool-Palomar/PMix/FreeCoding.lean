module

public import PMix.Family

/-! # Coding cost with all positions free -/
@[expose] public section
noncomputable section
open MeasureTheory PMix.Tree PMix.SectionMap
open scoped ENNReal
namespace PMix.Family

variable {n m : ℕ} (F : Family n m)

theorem prefix_free (ξ : ℝ) (w : List (Fin m)) :
    ENNReal.ofReal (Real.exp ξ ^ w.length * F.L.dictionary.mass (fun _ ↦ False) w) ≤
    ENNReal.ofReal (Real.exp ((ξ + Real.log (2*F.L.D))*w.length)) *
      coneNormal F.S.base (F.S.U w) := by
  have he := F.L.dictionary.mass_bound (fun _ ↦ False)
    (fun u ↦ (coneNormal F.S.base).real (F.S.U u)) (Real.log (2*F.L.D)) F.L.B
    F.L.root (F.L.step _) w
  simp [Dictionary.used] at he
  have hb := mul_le_mul_of_nonneg_left he (pow_nonneg (Real.exp_pos ξ).le w.length)
  rw [← mul_assoc,← Real.exp_nat_mul,← Real.exp_add,
    mul_comm (w.length:ℝ),← add_mul] at hb
  rw [← Real.exp_nat_mul,mul_comm (w.length:ℝ)]
  refine (ENNReal.ofReal_le_ofReal hb).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_right ENNReal.ofReal_toReal_le _

def freeCoding {ξ : ℝ} (hξ : 0 ≤ ξ) (bad : ℕ → List (Fin m) → Prop) :
    (F.L.dictionary.marked (fun _ ↦ False) bad).Coding (Real.exp ξ) ((n:ℝ)+1) (Fin (n+2) → ℝ) :=
  F.S.toCoding (coneNormal F.S.base) (coneNormalCost_pos F.hu) zero_lt_one F.hM F.ha
    (add_nonneg hξ F.L.log_nonneg) zero_lt_one F.H.compact F.diam (by
      have hdim : ((n+2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
      rw [← hdim]
      exact coneNormal_hvol F.hu (by omega)) fun w _ ↦ by
    rw [one_mul]
    exact F.prefix_free ξ w

end PMix.Family
