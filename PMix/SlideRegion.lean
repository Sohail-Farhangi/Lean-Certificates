module

public import PMix.TileInvariant

/-! # Sliding a vertical window past a sampled point -/
@[expose] public section
noncomputable section
namespace PMix.Slicing
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {A : Set X} {I : Set ℝ}

def region (A : Set X) (h : X × ℝ → ℝ) (I : Set ℝ) :=
  {p : X × ℝ | p.1 ∈ A ∧ h p ∈ I}

theorem region_meas {h : X × ℝ → ℝ} (ha : MeasurableSet A)
    (hh : Measurable h) (hi : MeasurableSet I) : MeasurableSet (region A h I) :=
  (ha.preimage measurable_fst).inter (hi.preimage hh)

theorem region_mass (ν : Measure X) {h : X × ℝ → ℝ} (ha : MeasurableSet A)
    (hh : Measurable h) (hi : MeasurableSet I)
    (hp : ∀ x, volume ((fun t ↦ h (x,t)) ⁻¹' I) = volume I) :
    ν.prod volume (region A h I) = volume I * ν A := by
  rw [Measure.prod_apply (region_meas ha hh hi),← lintegral_indicator_const ha]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    simpa [region,preimage,hx] using hp x
  rw [indicator_of_notMem hx]
  simp [region,preimage,hx]

end PMix.Slicing
