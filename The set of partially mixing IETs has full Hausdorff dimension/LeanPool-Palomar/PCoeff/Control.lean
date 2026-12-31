module

public import PCoeff.Pairs

/-! # A finite bound at the exponential time scale -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

variable {E : ℕ → Set X} {C q κ δ : ℝ} {m : ℕ}

/-- Single and double hits, and the decorrelation needed only across one gap. -/
structure Control (μ : Measure X) (E : ℕ → Set X) (C q κ δ : ℝ) (m : ℕ) : Prop where
  measurable : ∀ i, MeasurableSet (E i)
  single : ∀ i, μ.real (E i) ≤ C*q
  pair : ∀ i j, i < j → μ.real (E i ∩ E j) ≤ C*q^2
  far : ∀ i, |μ.real (avoid E (i-m) ∩ E i) - μ.real (avoid E (i-m))*(κ*q)| ≤ δ*q

theorem real_one (μ : Measure X) [IsProbabilityMeasure μ] (U : Set X) :
    μ.real U ≤ 1 := by
  simp

theorem correct (h : Control μ E C q κ δ m) (hc : κ*q ∈ Icc (0:ℝ) 1) (i : ℕ) :
    |μ.real (avoid E (i-m) ∩ E i) -
      μ.real (avoid E (i-m)) * (1 - Real.exp (-(κ*q)))| ≤ δ*q + (κ*q)^2 := by
  have he := Real.abs_exp_sub_one_sub_id_le
    (x := -(κ*q)) (by rw [abs_neg,abs_of_nonneg hc.1]; exact hc.2)
  rw [neg_sq] at he
  let U := avoid E (i-m)
  have h₁ : |μ.real U * (Real.exp (-(κ*q)) - 1 - -(κ*q))| ≤ (κ*q)^2 := by
    rw [abs_mul,abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (real_one μ U)).trans he
  refine le_trans ?_ (add_le_add (h.far i) h₁)
  refine le_trans ?_ (abs_add_le _ _)
  dsimp [U]
  apply le_of_eq
  ring_nf

theorem Control.error (h : Control μ E C q κ δ m)
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hc : κ*q ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |μ.real (avoid E n) - Real.exp (-(κ * (n*q)))| ≤
      (n*q) * (δ + κ^2*q + (m*q)*C*(1+κ)) := by
  have hr : Real.exp (-(κ*q)) ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc.1)⟩
  rw [show -(κ * (n*q)) = (n:ℝ) * -(κ*q) by ring,Real.exp_nat_mul]
  refine (avoid_estimate h.measurable hr (mul_nonneg hC hq)
    (mul_nonneg hC (sq_nonneg q)) h.single h.pair m (correct h hc) n).trans ?_
  have hi : 1 - Real.exp (-(κ*q)) ≤ κ*q := by linarith [Real.one_sub_le_exp_neg (κ*q)]
  have hi' := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ (m:ℝ) * (C*q) by positivity)
  linarith only [mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg (α := ℝ) n)]

end Rare
end PMix.Fixed
