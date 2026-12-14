module

public import NilBohr.Definitions
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# The bounded-step simultaneous pigeonhole lemma of Section 2

The `M^d+1` torus points are placed in exactly `M^d` half-open boxes.
There is no extra endpoint bin, so the factorial in the quantitative bound
is precisely `(M^d)!`.
-/

@[expose] public section
noncomputable section

namespace NilBohr.QuantitativeBohr

def fractionalBin (M : ℕ) (hM : 0 < M) (x : ℝ) : Fin M :=
  ⟨Nat.floor ((M : ℝ) * Int.fract x), by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg x))).mpr
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hMR⟩

theorem same_fractionalBin_close (M : ℕ) (hM : 0 < M) (x y : ℝ)
    (h : fractionalBin M hM x = fractionalBin M hM y) :
    |Int.fract x - Int.fract y| < 1 / (M : ℝ) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have heq := congrArg Fin.val h
  change Nat.floor ((M : ℝ) * Int.fract x) = Nat.floor ((M : ℝ) * Int.fract y) at heq
  have hxlo := Nat.floor_le (mul_nonneg hMR.le (Int.fract_nonneg x))
  have hxhi := Nat.lt_floor_add_one ((M : ℝ) * Int.fract x)
  have hylo := Nat.floor_le (mul_nonneg hMR.le (Int.fract_nonneg y))
  have hyhi := Nat.lt_floor_add_one ((M : ℝ) * Int.fract y)
  rw [heq] at hxlo hxhi
  rw [abs_lt]
  constructor
  · have hs : (M : ℝ) * (Int.fract y - Int.fract x) < 1 := by linarith
    have := (lt_div_iff₀ hMR).mpr (show (Int.fract y - Int.fract x) * (M : ℝ) < 1 by nlinarith)
    linarith
  · apply (lt_div_iff₀ hMR).mpr
    nlinarith

/-- Dirichlet's finite box argument, with an explicit positive step bound. -/
theorem bounded_step_simultaneous_approximation (d M : ℕ) (hM : 0 < M)
    (β : Fin d → ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ^ d ∧ ∃ z : Fin d → ℤ,
      ∀ i, |(q : ℝ) * β i - (z i : ℝ)| < 1 / (M : ℝ) := by
  classical
  let f : Fin (M ^ d + 1) → Fin d → Fin M :=
    fun j i => fractionalBin M hM ((j.val : ℝ) * β i)
  have hc : Fintype.card (Fin d → Fin M) < Fintype.card (Fin (M ^ d + 1)) := by
    simp
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hordered : ∃ x y : Fin (M ^ d + 1), x < y ∧ f x = f y := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x, y, hlt, heq⟩
    · exact ⟨y, x, hgt, heq.symm⟩
  obtain ⟨a, b, hab, heq⟩ := hordered
  have habv : a.val < b.val := hab
  refine ⟨b.val - a.val, by omega, by have := b.isLt; omega,
    (fun i => ⌊(b.val : ℝ) * β i⌋ - ⌊(a.val : ℝ) * β i⌋), ?_⟩
  intro i
  have hclose := same_fractionalBin_close M hM ((b.val : ℝ) * β i)
    ((a.val : ℝ) * β i) (congrFun heq.symm i)
  simpa only [Nat.cast_sub habv.le, Int.cast_sub, Int.fract, sub_mul, sub_sub_sub_comm]
    using hclose

theorem bounded_step_simultaneous_approximation_le (d M : ℕ) (hM : 0 < M)
    (β : Fin d → ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ^ d ∧ ∃ z : Fin d → ℤ,
      ∀ i, |(q : ℝ) * β i - (z i : ℝ)| ≤ 1 / (M : ℝ) := by
  obtain ⟨q, hq, hqb, z, hz⟩ := bounded_step_simultaneous_approximation d M hM β
  exact ⟨q, hq, hqb, z, fun i => (hz i).le⟩

end NilBohr.QuantitativeBohr
