module

public import PCoeff.Volumes
public import PCoeff.Radius

/-! # Local hypotheses for a regular component -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}

variable {G : Gauge ι} {L : ℝ → Window ι X} {q : ℝ → ℝ} {κ : ℝ}

structure Frequency (μ : Measure X) (L : ℝ → Window ι X) (q : ℝ → ℝ) (κ : ℝ) where
  C : ℝ
  K : ℝ
  e : ℕ → ℝ
  h : ℝ → ℝ
  cp : 0 ≤ C
  kp : 0 ≤ κ
  mix : ∀ u, Mixing μ (L u).letters K e
  hz : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i, μ.real (mark (L u) 0 i) ≤ C*q u
  stationary : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i : ℕ, μ.real {x | (L u).hit x i} = h u
  asymptotic : Tendsto (fun u ↦ h u / q u) (𝓝[>] 0) (𝓝 κ)

omit [IsProbabilityMeasure μ] in
theorem Frequency.error (F : Frequency μ L q κ)
    (hq : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < q u) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i : ℕ,
      |μ.real {x | (L u).hit x i} - κ*q u| ≤ |F.h u / q u - κ| * q u := by
  filter_upwards [F.stationary,hq] with u hu h i
  rw [hu i]
  exact le_of_eq (by
    conv_rhs => rhs; rw [← abs_of_pos h]
    rw [← abs_mul,sub_mul,div_mul_cancel₀ _ h.ne'])

omit [IsProbabilityMeasure μ] in
theorem Frequency.profile (F : Frequency μ L q κ) (D : Data G L)
    (V : Volumes μ G L)
    (hq : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < q u) (ht : Tendsto q (𝓝[>] 0) (𝓝 0)) :
    Nonempty (Profile μ L q κ) := by
  obtain ⟨j,s,hj,hg,hs,he⟩ := choose_radius hq ht D.decay_mem
  refine ⟨⟨F.C,F.K,j,F.e,(fun u ↦ |F.h u / q u - κ|),s,F.cp,F.kp,F.mix,
    hj,hg,?_,hs,F.hz,F.error hq,?_⟩⟩
  · simpa using (F.asymptotic.sub_const κ).abs
  filter_upwards [V.ambiguity D,he] with u hu hu' i using (hu _ i).trans hu'

end Rare
end PMix.Fixed
