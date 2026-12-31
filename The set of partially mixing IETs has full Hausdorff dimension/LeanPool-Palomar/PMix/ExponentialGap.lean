module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# Exponential saving against the height (§3)

Choose the block ratio before the multiplicative constant in the
archimedean estimates is known. Only the point after which the strict
inequality holds depends on this constant. The argument also covers
`L = 1`, without division by its logarithm.
-/

@[expose] public section
noncomputable section

open Filter Real
namespace PMix.Rounding

variable {L B : ℝ}

/-- Any block ratio satisfying the strict logarithmic gap admits one
positive exponent valid for every fixed height constant. -/
theorem exponential_gap_of_log (hL : 1 ≤ L) (hB : 1 < B) {Q : ℕ}
    (hQ : 2 * log L < (Q : ℝ) * log B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, 1 ≤ C → ∀ᶠ m : ℕ in atTop,
      C * L ^ (2*m) * B⁻¹ ^ (Q*m) < (C * L ^ (Q*m)) ^ (-ε) := by
  have hl := zero_lt_one.trans_le hL
  have hb := zero_lt_one.trans hB
  have hd : 0 < (Q : ℝ) * log L + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg Q) (log_nonneg hL)) zero_lt_one
  let ε := ((Q : ℝ) * log B - 2 * log L) / ((Q : ℝ) * log L + 1)
  have hε : 0 < ε := div_pos (sub_pos.mpr hQ) hd
  have he : ε * ((Q : ℝ) * log L + 1) = (Q : ℝ) * log B - 2 * log L :=
    div_mul_cancel₀ _ hd.ne'
  refine ⟨ε, hε, fun C hC ↦ ?_⟩
  have hc := zero_lt_one.trans_le hC
  obtain ⟨M, hM⟩ := exists_nat_gt ((1 + ε) * log C / ε)
  filter_upwards [eventually_ge_atTop M] with m hm
  have hcut := (div_lt_iff₀ hε).mp (hM.trans_le (Nat.cast_le.mpr hm))
  have hpos := mul_pos hc (pow_pos hl (Q*m))
  apply (log_lt_log_iff
    (mul_pos (mul_pos hc (pow_pos hl _)) (pow_pos (inv_pos.mpr hb) _))
    (rpow_pos_of_pos hpos _)).mp
  rw [log_mul (mul_pos hc (pow_pos hl _)).ne' (pow_pos (inv_pos.mpr hb) _).ne',
    log_mul hc.ne' (pow_pos hl _).ne', log_rpow hpos, log_mul hc.ne' (pow_pos hl _).ne',
    log_pow, log_pow, log_pow, log_inv, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hcut, congrArg (fun z : ℝ ↦ (m : ℝ) * z) he]

/-- The choice of both Q and the saving exponent is independent of C. -/
theorem exponential_gap (hL : 1 ≤ L) (hB : 1 < B) :
    ∃ Q : ℕ, 3 < Q ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, 1 ≤ C → ∀ᶠ m : ℕ in atTop,
      C * L ^ (2*m) * B⁻¹ ^ (Q*m) < (C * L ^ (Q*m)) ^ (-ε) := by
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * log L / log B)
  refine ⟨q + 4, by omega, exponential_gap_of_log hL hB ?_⟩
  exact (div_lt_iff₀ (log_pos hB)).mp (hq.trans_le (Nat.cast_le.mpr (Nat.le_add_right _ _)))

end PMix.Rounding
