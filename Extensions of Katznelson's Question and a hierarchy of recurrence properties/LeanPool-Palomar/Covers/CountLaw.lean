module
public import Katznelson.SwitchShare
public import Covers.Preserving

/-! A uniform orbit count bounds the mass under every invariant law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion

open scoped ENNReal
open Finset

variable {X I : Type} [MeasurableSpace X] [Fintype I] [Nonempty I]

theorem orbit_count (μ : Measure X) [IsProbabilityMeasure μ] (g : I → X → X)
    (hp : ∀ i, MeasurePreserving (g i) μ μ) {A : Set X} (ha : MeasurableSet A)
    {δ : ℝ} (hc : ∀ x, Switches.Less δ (fun i => g i x ∈ A)) : μ A ≤ ENNReal.ofReal δ := by
  classical
  let f (i : I) := (g i ⁻¹' A).indicator (fun _ => (1:ℝ))
  have hi (i : I) : Integrable (f i) μ := (integrable_const _).indicator
    (ha.preimage (hp i).measurable)
  have he (i : I) : (∫ x, f i x ∂μ) = μ.real A := by
    unfold f
    rw [integral_indicator_const _ (ha.preimage (hp i).measurable),
      measureReal_def,(hp i).measure_preimage ha.nullMeasurableSet,smul_eq_mul,mul_one]
    rfl
  have hh (x : X) : (∑ i, f i x) ≤ δ*Fintype.card I := by
    let C := univ.filter (fun i => g i x ∈ A)
    have hb := (hc x C (fun i h => (mem_filter.mp h).2)).le
    convert hb using 1
    simp [C,f,Set.indicator]

  have h := integral_mono (integrable_finsetSum _ fun i _ => hi i)
    (integrable_const _) hh
  rw [integral_finsetSum _ (fun i _ => hi i),integral_const,probReal_univ,one_smul] at h
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [mul_comm δ] at h
  have hb : μ.real A ≤ δ := le_of_mul_le_mul_left h (by positivity)
  exact (ENNReal.ofReal_toReal (measure_ne_top μ A)).symm.le.trans (ENNReal.ofReal_le_ofReal hb)

end Katznelson.Eleven
end
