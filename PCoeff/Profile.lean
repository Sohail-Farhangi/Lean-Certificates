module

public import PCoeff.Fits

/-! # Exponential probability of reading a safe word -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : ℝ → Window ι X} {q : ℝ → ℝ} {κ B : ℝ} {n : ℝ → ℕ}

/-- Local data for a regularly varying component, with no assumptions about
long return words. The rates and stationary probabilities can come from
different coordinates of the invariant extension. -/
structure Profile (μ : Measure X) (W : ℝ → Window ι X) (q : ℝ → ℝ) (κ : ℝ) where
  C : ℝ
  K : ℝ
  j : ℝ → ℕ
  e : ℕ → ℝ
  δ : ℝ → ℝ
  s : ℝ → ℝ
  cp : 0 ≤ C
  kp : 0 ≤ κ
  mix : ∀ u, Mixing μ (W u).letters K e
  grow : Tendsto j (𝓝[>] 0) atTop
  gap : Tendsto (fun u ↦ (j u : ℝ)*q u) (𝓝[>] 0) (𝓝 0)
  tiny : Tendsto δ (𝓝[>] 0) (𝓝 0)
  decay : Tendsto s (𝓝[>] 0) (𝓝 0)
  hz : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, μ.real (mark (W u) 0 i) ≤ C*q u
  hr : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i : ℕ, |μ.real {x | (W u).hit x i} - κ*q u| ≤ δ u*q u
  ha : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, μ.real (ambig (W u) (j u) i) ≤ s u*q u

theorem Profile.safe (P : Profile μ W q κ) (hq : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < q u)
    (ht : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hn : Tendsto (fun u ↦ (n u : ℝ)*q u) (𝓝[>] 0) (𝓝 B)) :
    Tendsto (fun u ↦ μ.real (survive (W u) (n u))) (𝓝[>] 0)
      (𝓝 (Real.exp (-(κ*B)))) := by
  refine comparison_limit P.ha P.hz P.decay P.gap hn ?_
  have M := P.mix 0
  have hd := (((M.tends.comp P.grow).mul_const P.C).add (P.tiny.add P.decay))
  rw [zero_mul,zero_add,zero_add] at hd
  have hm : Tendsto (fun u ↦ ((3*P.j u : ℕ):ℝ) * q u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_zero] using P.gap.const_mul 3
  refine law ?_ (add_nonneg P.cp (mul_nonneg (zero_le_one.trans M.pos) (sq_nonneg P.C)))
    P.kp hq ht hd hm hn
  filter_upwards [P.hz,P.hr,P.ha,hq] with u hz hr ha hu
  exact (P.mix u).fits P.cp hu.le hz hr ha

end Rare
end PMix.Fixed
