module

public import PCoeff.Kernel
public import PCoeff.Fraction

/-! # Forgetting the past on a compact suspension section -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}


variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

def kernel (k : ℕ) (p : ℤ → X → Y → ℝ) (l : ℤ) (x : X) (y : Y) := ((p l x y)^k)⁻¹

/-- p l x y pairs the normalized future width of x at l with a fresh
normalized height y. The conditional formula is the product-domain
disintegration, not a correlation limit. -/
structure SectionLaw (μ : Measure X) (ν : Measure Y) (W : Window ι X) (k : ℕ) where
  p : ℤ → X → Y → ℝ
  m : ℝ
  e : ℕ → ℝ
  pos : 0 < m
  compact : ∀ l x y, p l x y ∈ Icc m 1
  integrable : ∀ l x, Integrable (kernel k p l x) ν
  nonneg : ∀ n, 0 ≤ e n
  decay : Tendsto e atTop (𝓝 0)
  shrink : ∀ l n, ∀ w : Word ι n, ∀ x ∈ atom W l w, ∀ z ∈ atom W l w,
    ∀ y, |p l x y - p l z y| ≤ e n
  readable : Readable W
  past : ∀ {a b U}, Cylinder W.letters a b U → ∀ l : ℤ, b < l →
    ∃ A : Set Y, Conditional μ W U l (fun x ↦ fraction ν (kernel k p l x) A)

namespace SectionLaw
variable {k : ℕ} (P : SectionLaw μ ν W k)

def variation (n : ℕ) := 2*((k:ℝ)*P.e n/(P.m^k*P.m^k))/1

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem floor (l : ℤ) (x : X) (y : Y) : 1 ≤ kernel k P.p l x y :=
  one_le_inv₀ (pow_pos (P.pos.trans_le (P.compact l x y).1) k) |>.mpr
    (pow_le_one₀ (P.pos.le.trans (P.compact l x y).1) (P.compact l x y).2)

theorem local_estimate : Volumes.Local μ W (fun n ↦ 2*P.variation n) := by
  apply memory_of_conditionals P.readable
  · intro n
    have hp := P.pos
    have hh := P.nonneg n
    unfold variation
    positivity
  · have h := (((P.decay.const_mul (k:ℝ)).div_const (P.m^k*P.m^k)).const_mul 2).div_const 1
    rw [mul_zero,zero_div,mul_zero,zero_div] at h
    exact h
  intro a b U hU l hl
  obtain ⟨A,hA⟩ := P.past hU l hl
  refine ⟨_,hA,?_⟩
  intro n w x hx z hz
  have hp := P.pos
  have hh := P.nonneg n
  exact fraction_gap zero_lt_one (P.integrable l x) (P.integrable l z)
    (P.floor l x) (P.floor l z) (by positivity)
    (fun y ↦ kernel_gap P.pos (P.compact l x y) (P.compact l z y) k
      (P.shrink l n w x hx z hz y)) A

end SectionLaw

end Rare
end PMix.Fixed
