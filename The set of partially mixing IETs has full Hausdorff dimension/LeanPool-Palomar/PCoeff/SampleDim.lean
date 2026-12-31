module

public import PCoeff.Sample

/-! # The dimension bound from a sequence of finite stopping layers -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real
variable {C H U K p δ : ℝ}

open Correlation
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {X : Ω → Space d} {s : Set (Space d)} {M n : ℕ}


theorem sample_dimension (hX : Measurable X) (hs : 0 < (ν.map X) s)
    (hd : 1 ≤ d) (hC : 0 < C) (hU : 0 ≤ U) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (h : ∀ᶠ n : ℕ in atTop, Nonempty (Sample ν X M n C H U K p δ)) :
    ENNReal.ofReal (floorDim d p δ) ≤ dimH s := by
  have : IsProbabilityMeasure (ν.map X) := ⟨by
    rw [Measure.map_apply hX MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  refine poly_dimension hs _ (prefactor_nn (H:=H) d M hC hU hK) ?_
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn'
  exact hn.some.estimate hX hd hC hK hδ hn'

theorem full_mass (hX : Measurable X) (h : ∀ x, X x ∈ s) :
    0 < (ν.map X) s := by
  have h₁ : X ⁻¹' s = Set.univ := Set.eq_univ_of_forall h
  have h₂ := Measure.le_map_apply (μ := ν) hX.aemeasurable s
  rw [h₁,measure_univ] at h₂
  exact zero_lt_one.trans_le h₂

end Radial

end PMix.Fixed
