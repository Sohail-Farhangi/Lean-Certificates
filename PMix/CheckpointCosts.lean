module

public import PMix.Charged

/-! # From local contraction on ordinary steps to exponential rarity -/
@[expose] public section
noncomputable section
open Finset Real
namespace PMix.Window

structure Costs (N : ℕ) (J F : Finset ℕ) (K q C : ℝ) (W : ℕ → ℝ) : Prop where
  start : 0 ∉ J
  terminal : N ∉ J
  initial : W 0 ≤ K
  free : ∀ i, i+1 ≤ N → i ∉ J → i+1 ∉ J → i ∉ F →
    W (i+1) ≤ W i * exp (-q)
  gap : ∀ i j, i < j → j ≤ N → i ∉ J → j ∉ J →
    (∀ m, i < m → m < j → m ∈ J) →
    (j ≠ i+1 ∨ i ∈ F) → W j ≤ W i * exp (C * (j-i : ℕ))

variable {N : ℕ} {J F : Finset ℕ} {K q C : ℝ} {W : ℕ → ℝ}

theorem Costs.accumulate (h : Costs N J F K q C W) (hK : 0 ≤ K)
    (hq : 0 < q) (hC : 0 ≤ C) (j : ℕ) (hj : j ≤ N) (hu : j ∉ J) :
    W j ≤ K * exp (-q*j+(C+q)*paid (charged J F) j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simpa [paid] using h.initial
    obtain ⟨i,hij,hi,hgap⟩ := previous h.start hpos
    have hprev := ih i hij (hij.le.trans hj) hi
    by_cases he : j ≠ i+1 ∨ i ∈ F
    · have ht := h.gap i j hij hj hi hu hgap he
      refine (ht.trans (mul_le_mul_of_nonneg_right hprev (exp_pos _).le)).trans_eq ?_
      rw [mul_assoc,← exp_add,paid_gap hij hgap he,Nat.cast_add,Nat.cast_sub hij.le]
      congr 2
      ring
    · push Not at he
      obtain ⟨rfl,hf⟩ := he
      have ht := h.free i hj hi hu hf
      refine (ht.trans (mul_le_mul_of_nonneg_right hprev (exp_pos _).le)).trans ?_
      rw [mul_assoc,← exp_add,Nat.cast_add,Nat.cast_one]
      apply mul_le_mul_of_nonneg_left _ hK
      apply exp_le_exp.mpr
      have hm : (paid (charged J F) i : ℝ) ≤ paid (charged J F) (i+1) :=
        Nat.cast_le.mpr (paid_mono _ (Nat.le_succ i))
      linarith only [mul_le_mul_of_nonneg_left hm (add_nonneg hC hq.le)]

theorem Costs.terminal_bound (h : Costs N J F K q C W) (hK : 0 ≤ K)
    (hq : 0 < q) (hC : 0 ≤ C) {c : ℝ}
    (hj : (J.card : ℝ) ≤ c*N) (hf : (F.card : ℝ) ≤ c*N) :
    W N ≤ K * exp ((-q + (3*(C+q))*c) * N) := by
  refine (h.accumulate hK hq hC N le_rfl h.terminal).trans ?_
  apply mul_le_mul_of_nonneg_left _ hK
  apply exp_le_exp.mpr
  have hm : paid (charged J F) N ≤ 2 * J.card + F.card :=
    (card_le_card (inter_subset_left : charged J F ∩ range N ⊆ _)).trans (charged_card J F)
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hm
  push_cast at hcast
  have hpaid : (paid (charged J F) N : ℝ) ≤ 3*c*N := by linarith
  linarith only [mul_le_mul_of_nonneg_left hpaid (add_nonneg hC hq.le)]

/-- The location of each forced edge is arbitrary. Even the list of
exceptional edges may vary from pattern to pattern. -/
theorem rare_terminal (hq : 0 < q) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ ∀ n : ℕ, ∀ P : Finset ℕ → ℝ, ∀ K : ℝ, 0 ≤ K →
      (∀ J ∈ patterns c n, ∃ F W, Costs n J F K q C W ∧
        (F.card : ℝ) ≤ c*n ∧ P J ≤ W n) →
      ∑ J ∈ patterns c n, P J ≤ K * exp (-(q/2)*n) := by
  obtain ⟨c,hc,ht,h⟩ := rare_patterns hq (show 0 ≤ 3*(C+q) by positivity)
  refine ⟨c,hc,ht,fun n P K hK hs ↦ h n P K hK ?_⟩
  intro J hj
  obtain ⟨F,W,hW,hF,hP⟩ := hs J hj
  exact hP.trans (hW.terminal_bound hK hq hC (mem_filter.mp hj).2 hF)

end PMix.Window
