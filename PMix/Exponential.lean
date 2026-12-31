module

public import PMix.Coding
public import Mathlib.Tactic.FieldSimp

/-! # An exponential bound suffices for simultaneous avoidance (§6.4) -/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Tree.Avoidance

def truncated (C ρ : ℝ) (L l : ℕ) : ℝ := if L ≤ l then C * ρ^(l+1) else 0

/-- We can delay all tests by a fixed number of steps, uniformly in the horizon.
The argument telescopes a finite geometric tail from max(L,l). -/
theorem exponential_cutoff {C ρ E : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (hE : 1 < E) (h : E * ρ < 1) :
    ∃ L : ℕ, ∀ N, ∑ l ∈ range (N+1), E^(l+1) * truncated C ρ L l ≤ E - 1 := by
  let q := E * ρ
  have hq : 0 < q := mul_pos (by linarith) hρ
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one
    (show 0 < (E-1) * (1-q) / (C*q) from
      div_pos (mul_pos (sub_pos.mpr hE) (sub_pos.mpr h)) (mul_pos hC hq)) h
  let R : ℕ → ℝ := fun l ↦ C * q^(max L l + 1) / (1-q)
  have hden : 0 < 1-q := sub_pos.mpr h
  have hR : R 0 ≤ E-1 := by
    unfold R
    rw [Nat.max_zero, div_le_iff₀ hden, pow_succ]
    change q ^ L < _ at hL
    linarith only [(lt_div_iff₀ (mul_pos hC hq)).mp hL]
  have step (l : ℕ) : E^(l+1) * truncated C ρ L l = R l - R (l+1) := by
    by_cases hl : L ≤ l
    · simp only [R, truncated, ite_eq_left hl, max_eq_right hl,
        max_eq_right (show L ≤ l+1 by omega)]
      have heq : E^(l+1) * (C * ρ^(l+1)) = C * q^(l+1) := by
        rw [show q = E * ρ from rfl, mul_pow]
        ring
      rw [heq, ← sub_div, eq_div_iff hden.ne', pow_succ q (l+1)]
      ring
    · simp [R, truncated, hl, max_eq_left (show l ≤ L by omega),
        max_eq_left (show l+1 ≤ L by omega)]
  refine ⟨L,fun N ↦ ?_⟩
  simp_rw [step]
  rw [sum_range_sub']
  exact (sub_le_self _ (div_nonneg (mul_nonneg hC.le (pow_nonneg hq.le _)) hden.le)).trans hR

theorem exists_windows {A : Type*} [Fintype A]
    (D : ℕ → Avoidance A) {C ρ E : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (hE : 1 < E) (h : E * ρ < 1)
    (hD : ∀ L w, (∑ a : A, (D L).W (w ++ [a])) = (D L).W w)
    (hcond : ∀ L (w : List A) l,
      (D L).future w.length w (l+1) ≤ truncated C ρ L l * (D L).W w) :
    ∃ L : ℕ, (D L).Windows E := by
  obtain ⟨L,hL⟩ := exponential_cutoff hC hρ hE h
  exact ⟨L,hD L,le_trans zero_le_one hE.le,_,hL,hcond L⟩

end PMix.Tree.Avoidance
