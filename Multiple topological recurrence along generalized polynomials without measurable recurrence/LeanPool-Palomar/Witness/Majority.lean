module
public import Witness.SmallBall
/-! One choice of thresholds works at all sufficiently large depths. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset Filter

theorem sound_count {ε a H : ℝ} {h : ℕ} (he : 0 < ε) (ha : 0 < a) (hA : 4*a ≤ ε/4)
    (hH : 0 < H) (hhuge : 4 ≤ ε/4 * H^4) (hh : 1 ≤ a*root h) :
    (1-ε) * mass (Cell h) < ((sound h a H).card : ℝ) := by
  have hm : 0 < mass (Cell h) := by unfold mass; positivity
  have h₁ : ((smallBall h (a*root h)).card : ℝ) ≤ ε/4 * mass (Cell h) :=
    (small_count h ha hh).trans (mul_le_mul_of_nonneg_right hA hm.le)
  have h₂ : ((badTree h H).card : ℝ) ≤ ε/4 * mass (Cell h) := by
    apply le_of_mul_le_mul_right _ (show 0 < H^4 by positivity)
    refine (tree_count h hH).trans ?_
    rw [mul_right_comm (ε/4)]
    exact mul_le_mul_of_nonneg_right hhuge hm.le
  let A := smallBall h (a*root h)
  let B := badTree h H
  have hn : (sound h a H).card + (A ∪ B).card = Fintype.card (Word h) := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  have hu : (A ∪ B).card ≤ A.card + B.card := card_union_le _ _
  have hc : mass (Cell h) ≤ ((sound h a H).card : ℝ) + (A.card : ℝ) + B.card := by
    have hle : Fintype.card (Word h) ≤ (sound h a H).card + A.card + B.card := by omega
    exact_mod_cast hle
  change (A.card : ℝ) ≤ _ at h₁
  change (B.card : ℝ) ≤ _ at h₂
  linarith [mul_pos he hm]

theorem majority {ε : ℝ} (he : 0 < ε) :
    ∃ a H : ℝ, 0 < a ∧ 0 < H ∧ ∀ᶠ h in atTop,
      (1-ε) * mass (Cell h) < ((sound h a H).card : ℝ) := by
  let a := ε/16
  have ha : 0 < a := by unfold a; positivity
  let H := max 1 (16/ε)
  have hH : 1 ≤ H := le_max_left _ _
  have hH' : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hbig : 4 ≤ ε/4 * H^4 := by
    have h₁ : 16 / ε ≤ H := le_max_right _ _
    have h₂ := (div_le_iff₀ he).mp h₁
    have h₃ : H ≤ H^4 := by simpa using pow_le_pow_right₀ hH (show 1 ≤ (4:ℕ) by decide)
    linarith [mul_le_mul_of_nonneg_left h₃ he.le]
  refine ⟨a,H,ha,hH',?_⟩
  filter_upwards [root_large (a := 1/a)] with h hh
  apply sound_count he ha (by unfold a; linarith) hH' hbig
  rw [mul_comm]
  exact ((div_lt_iff₀ ha).mp hh).le
end Witness
