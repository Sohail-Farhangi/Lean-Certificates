module

public import PCoeff.RayAction

/-! # Unimodular changes of rays preserve the ambient volume identity -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}

variable (Z : Space k →ₗ[ℝ] ℝ) {x : Space k}

variable (T : Space k →ₗ[ℝ] Space k)


theorem pull_shade (hS : ∀ x ∈ S, L x = 1) (hi : Function.Injective T)
    (hp : ∀ x ∈ S, 0 < L (T x)) :
    T ⁻¹' shade L (proj L T '' S) Z = shade L S (Z.comp T) := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,he⟩,hl,hz⟩
    have ht := pull_image L T hi hl (hS y hy) (hp y hy) he
    exact ⟨ht.2.symm ▸ hy,ht.1,hz⟩
  rintro ⟨h,hx,hz⟩
  obtain ⟨h₁,h₂⟩ := split_image L T hx (hp _ h)
  exact ⟨⟨_,h,h₂.symm⟩,h₁,hz⟩

theorem pull_volume (hS : ∀ x ∈ S, L x = 1) (hi : Function.Injective T)
    (hp : ∀ x ∈ S, 0 < L (T x)) (hm : MeasurableSet (proj L T '' S))
    (hv : MeasurePreserving T volume volume) :
    volume (shade L (proj L T '' S) Z) = volume (shade L S (Z.comp T)) := by
  rw [← pull_shade L Z T hS hi hp,hv.measure_preimage (shade_meas L Z hm).nullMeasurableSet]

end Sector
end PMix.Fixed
