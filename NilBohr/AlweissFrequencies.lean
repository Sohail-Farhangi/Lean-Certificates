module

public import NilBohr.AlweissPrefix
public import Mathlib.Analysis.Real.Cardinality

/-!
# Extending a finite list by independent frequencies

Adjoin one frequency at a time. The old frequencies need not be independent.
For each choice of coefficients, a dependence involving the new coordinate
excludes at most one value. This still leaves choices in every small interval.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

open Finset

/-- In a relation modulo one, the coefficients in the new block must vanish. -/
def IndependentTail (s t : Prefix) : Prop :=
  ∀ w : ℕ → ℤ, ∀ z : ℤ, (∑ j ∈ range t.len, (w j : ℝ) * t.freq j) = (z : ℝ) →
    ∀ j, s.len ≤ j → j < t.len → w j = 0

/-- Choose a positive frequency as small as prescribed outside the rational
span of 1 and every previously chosen frequency. -/
theorem fresh_frequency (t : Prefix) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Set.Ioo 0 ε, ∀ (w : ℕ → ℤ) (z k : ℤ),
      (∑ j ∈ range t.len, (w j : ℝ) * t.freq j) + (k : ℝ) * x = (z : ℝ) → k = 0 := by
  let bad : (Fin t.len → ℤ) × ℤ × ℤ → ℝ := fun p =>
    ((p.2.1 : ℝ) - ∑ j : Fin t.len, (p.1 j : ℝ) * t.freq j) / (p.2.2 : ℝ)
  have hsub : ¬ Set.Ioo 0 ε ⊆ Set.range bad := by
    intro h
    exact hε.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_range bad).mono h))
  obtain ⟨x, hx, hgood⟩ := Set.not_subset.mp hsub
  refine ⟨x, hx, ?_⟩
  intro w z k he
  by_contra hk
  apply hgood
  refine ⟨(fun j : Fin t.len => w j, z, k), ?_⟩
  change ((z : ℝ) - ∑ j : Fin t.len, (w j : ℝ) * t.freq j) / (k : ℝ) = x
  rw [Fin.sum_univ_eq_sum_range (fun j => (w j : ℝ) * t.freq j)]
  exact (div_eq_iff (show (k : ℝ) ≠ 0 by exact_mod_cast hk)).mpr (by linarith)

theorem independent_step {s t : Prefix} (h : IndependentTail s t) :
    ∃ u : Prefix, t.Extends u ∧ IndependentTail s u := by
  let ε := (1 / 2 : ℝ) ^ t.len / 1000000 / ((t.cut : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨x, hx, hfresh⟩ := fresh_frequency t hε
  let u : Prefix := ⟨t.len + 1, t.cut, fun j => if j < t.len then t.freq j else x⟩
  have hagree (j : ℕ) (hj : j < t.len) : u.freq j = t.freq j := ite_eq_left hj
  have hlast : u.freq t.len = x := ite_eq_right (lt_irrefl _)
  have hlen : u.len = t.len + 1 := rfl
  refine ⟨u, ⟨Nat.lt_succ_self _, le_rfl, hagree, ?_⟩, ?_⟩
  · intro j hj hu
    have hje : j = t.len := by omega
    rw [hje, hlast, abs_of_pos hx.1, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (t.cut : ℝ) + 1)).mp hx.2.le
  · intro w z he j hj hu
    rw [hlen, sum_range_succ, hlast] at he
    have hsum : (∑ i ∈ range t.len, (w i : ℝ) * u.freq i) =
        ∑ i ∈ range t.len, (w i : ℝ) * t.freq i :=
      sum_congr rfl (fun i hi => by rw [hagree i (mem_range.mp hi)])
    rw [hsum] at he
    have hk := hfresh w z (w t.len) he
    by_cases hjt : j < t.len
    · rw [hk, Int.cast_zero, zero_mul, add_zero] at he
      exact h w z he j hj hjt
    · rwa [show j = t.len by omega]

/-- Arbitrarily many independent frequencies can be adjoined while observing
the same smallness bound used to preserve earlier phase witnesses. -/
theorem independent_extension (s : Prefix) (L : ℕ) :
    ∃ t : Prefix, s.Extends t ∧ s.len + L ≤ t.len ∧ IndependentTail s t := by
  induction L with
  | zero =>
    have h : IndependentTail s s := fun _ _ _ _ ha hb => (hb.not_ge ha).elim
    obtain ⟨t, hst, ht⟩ := independent_step h
    exact ⟨t, hst, hst.1.le, ht⟩
  | succ L ih =>
    obtain ⟨t, hst, hlen, ht⟩ := ih
    obtain ⟨u, htu, hu⟩ := independent_step ht
    exact ⟨u, hst.trans htu, Nat.succ_le_of_lt (hlen.trans_lt htu.1), hu⟩

end NilBohr.Alweiss
