module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Turning a geometric tail into a positive moment -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Speed
open Real Finset
open scoped Classical
variable {ι : Type*} {w s : ι → ℝ} {D ρ A K σ : ℝ}


structure Fast (w s : ι → ℝ) (D ρ A K : ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  pos : ∀ i, 0 < s i
  origin : 0 < A
  size : 0 ≤ K
  growth : 1 < D
  ratio : ρ ∈ Set.Ioo (0:ℝ) 1
  sum : ∀ E : Finset ι, ∑ i ∈ E, w i ≤ K
  tail : ∀ n : ℕ, ∀ E : Finset ι, (∀ i ∈ E, A*D^n < s i) →
    ∑ i ∈ E, w i ≤ ρ^n*K

theorem Fast.truncate (h : Fast w s D ρ A K) (hs : 0 ≤ σ)
    (n : ℕ) (E : Finset ι) (he : ∀ i ∈ E, s i ≤ A*D^n) :
    (∑ i ∈ E, w i * s i ^ σ) ≤
      K*A^σ + ∑ j ∈ range n, K*(A*D)^σ * (ρ*D^σ)^j := by
  have hd := zero_lt_one.trans h.growth
  have ha := h.origin
  induction n generalizing E with
  | zero =>
    simp only [pow_zero,mul_one] at he
    rw [range_zero,sum_empty,add_zero]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.sum E) (Real.rpow_nonneg ha.le σ))
    rw [Finset.sum_mul]
    exact sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h.pos i).le (he i hi) hs) (h.nn i)
  | succ n ih =>
    let P := fun i ↦ s i ≤ A*D^n
    rw [← sum_filter_add_sum_filter_not E P,sum_range_succ,← add_assoc]
    refine add_le_add (ih _ (fun _ hi ↦ (mem_filter.mp hi).2)) ?_
    have h' := h.tail n (E.filter (fun i ↦ ¬P i)) fun _ hi ↦
      lt_of_not_ge (mem_filter.mp hi).2
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right h'
      (Real.rpow_nonneg (by positivity : 0 ≤ A*D^(n+1)) σ)).trans_eq ?_)
    · rw [Finset.sum_mul]
      exact sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (h.pos i).le (he i (mem_filter.mp hi).1) hs) (h.nn i)
    rw [pow_succ',← mul_assoc A,mul_rpow (by positivity) (by positivity),
      Real.rpow_def_of_pos (pow_pos hd _),log_pow,mul_assoc (n:ℝ) (log D),exp_nat_mul,
      ← Real.rpow_def_of_pos hd,mul_pow]
    ring

end Speed

end PMix.Fixed
