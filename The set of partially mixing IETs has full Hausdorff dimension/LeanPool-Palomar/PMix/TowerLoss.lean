module

public import PMix.TowerRow
public import Mathlib.Order.Interval.Finset.Nat

/-! # Exponential loss for overlapping bad blocks

The greedy induction discards at most K indices per strict step and
one incomplete block at the end. It acts on *all rows at once*, so its
output can be used directly for a chosen entry or a maximum row norm.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace PMix.Tower

def violations (bad : ℕ → Prop) (s m : ℕ) := ((Ico s m).filter bad).card

theorem violations_le (bad : ℕ → Prop) (s m : ℕ) : violations bad s m ≤ m-s :=
  (card_filter_le _ _).trans_eq (Nat.card_Ico s m)

theorem violations_skip (bad : ℕ → Prop) (s m K : ℕ) :
    violations bad s m ≤ K + violations bad (s+K) m := by
  have h : (Ico s m).filter bad ⊆ Ico s (s+K) ∪ (Ico (s+K) m).filter bad := by
    intro x hx
    simp only [mem_filter,mem_Ico,mem_union] at hx ⊢
    rcases lt_or_ge x (s+K) with h | h
    · exact .inl ⟨hx.1.1,h⟩
    exact .inr ⟨⟨h,hx.1.2⟩,hx.2⟩
  simpa only [violations, Nat.card_Ico,Nat.add_sub_cancel_left] using
    (card_le_card h).trans (card_union_le _ _)

theorem violations_next {bad : ℕ → Prop} {s : ℕ} (h : ¬ bad s) (m : ℕ) :
    violations bad s m = violations bad (s+1) m := by
  unfold violations
  congr 1
  ext x
  simp only [mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨hs,hm⟩,hb⟩
    exact ⟨⟨Nat.succ_le_of_lt (hs.lt_of_ne (fun e ↦ h (e ▸ hb))),hm⟩,hb⟩
  rintro ⟨⟨hs,hm⟩,hb⟩
  exact ⟨⟨by omega,hm⟩,hb⟩

variable {A ι : Type*} [Fintype ι]
  {F : ℕ → A → ι → ℂ} {bad : ℕ → Prop} {p K : ℕ} {τ b ω : ℝ}

/-- Normalized rows split by intermediate stacks. Separated pairs are
needed only when jumping exactly K levels from a bad site. -/
structure Factors (F : ℕ → A → ι → ℂ) (bad : ℕ → Prop) (p K : ℕ) (ω τ b : ℝ) : Prop where
  K_pos : 0 < K
  τ_pos : 0 < τ
  weight : 0 < b
  decompose : ∀ i ≥ p, ∀ j ≥ i, ∀ a,
    ∃ W : Stack A, F j a = W.push ω (F i) ∧
      (j = i+K → bad i → W.Separated ω τ b)

def AllRows (F : ℕ → A → ι → ℂ) (i : ℕ) (R : ℝ) : Prop :=
  ∀ a, rowSize (F i a) ≤ R

namespace Factors

variable (H : Factors F bad p K ω τ b)
include H

theorem weak {s m : ℕ} (hs : p ≤ s) (hm : s ≤ m) {R : ℝ}
    (h : AllRows F s R) : AllRows F m R := by
  intro a
  obtain ⟨W,he,_⟩ := H.decompose s hs m hm a
  rw [he]
  exact W.push_le ω h

theorem strict {s : ℕ} (hs : p ≤ s) (hb : bad s) {R : ℝ} (hr : 0 ≤ R)
    (h : AllRows F s R) : AllRows F (s+K) (Real.exp (-(4*b*τ^2)) * R) := by
  intro a
  obtain ⟨W,he,hsep⟩ := H.decompose s hs (s+K) (Nat.le_add_right _ _) a
  rw [he]
  exact (W.push_loss hr H.τ_pos.le h (hsep rfl hb)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (-(4*b*τ^2))]) hr)

theorem loss {m s : ℕ} (hs : p ≤ s) (hm : s ≤ m) {R : ℝ} (hr : 0 ≤ R)
    (h : AllRows F s R) :
    AllRows F m (Real.exp (4*b*τ^2 - (4*b*τ^2 / K) * violations bad s m) * R) := by
  let q := 4*b*τ^2
  have hk := H.K_pos
  have hk' : (0:ℝ) < K := Nat.cast_pos.mpr hk
  have hq : 0 ≤ q / K := div_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    H.weight.le) (sq_nonneg _)) hk'.le
  have hcancel : q / K * K = q := div_mul_cancel₀ _ hk'.ne'
  by_cases htail : s+K ≤ m
  · by_cases hbad : bad s
    · have h' := H.strict hs hbad hr h
      have hi := loss (hs.trans (Nat.le_add_right _ K)) htail
        (mul_nonneg (Real.exp_pos _).le hr) h'
      have hc : (violations bad s m : ℝ) ≤ K + (violations bad (s+K) m : ℝ) := by
        exact_mod_cast violations_skip bad s m K
      intro a
      refine (hi a).trans ?_
      rw [← mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ hr
      apply Real.exp_le_exp.mpr
      change q - (q/K) * violations bad (s+K) m + -q ≤ q - (q/K) * violations bad s m
      linarith only [mul_le_mul_of_nonneg_left hc hq,hcancel]
    · rw [violations_next hbad]
      exact loss (s := s+1) (by omega) (by omega) hr
        (H.weak hs (Nat.le_add_right _ 1) h)
  have hc : (violations bad s m : ℝ) ≤ K := by
    exact_mod_cast (violations_le bad s m).trans (show m-s ≤ K by omega)
  intro a
  refine (H.weak hs hm h a).trans (le_mul_of_one_le_left hr ?_)
  apply Real.one_le_exp_iff.mpr
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hc hq).trans_eq hcancel)
termination_by m-s
decreasing_by all_goals omega

end Factors
end PMix.Tower
