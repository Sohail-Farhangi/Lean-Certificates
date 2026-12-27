module
public import Revision.WPeak

/-! Integrating the running peak inequality and passing to the increasing union. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] (T : System X) (f : X → ℝ)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ : ProbabilityMeasure X}

omit [CompactSpace X] in
theorem high_meas (hf : Continuous f) (n : ℕ) : MeasurableSet (high T f n) :=
  (isOpen_lt continuous_const (peak_cont T f hf n)).measurableSet

theorem maximal (hf : Continuous f) (h : T.InvariantLaw μ) :
    0 ≤ ∫ x in ⋃ n, high T f n, f x ∂(μ : Measure X) := by
  have hi : Integrable f (μ : Measure X) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : Monotone (high T f) := fun _ _ he x hx => lt_of_lt_of_le hx (peak_mono T f x he)
  apply ge_of_tendsto (tendsto_setIntegral_of_monotone (high_meas T f hf) hm hi.integrableOn)
  apply Eventually.of_forall
  intro n
  have hp : Integrable (peak T f n) (μ : Measure X) :=
    (peak_cont T f hf n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hx := ((h 1).integrable_comp hp.aestronglyMeasurable).mpr hp
  have hh := integral_mono (hp.sub hx) (hi.indicator (high_meas T f hf n)) (peak_cut T f n)
  simp only [Pi.sub_apply] at hh
  rw [integral_indicator (high_meas T f hf n),integral_sub hp hx] at hh
  have he : ∫ x, (peak T f n ∘ T 1) x ∂(μ : Measure X) = ∫ x, peak T f n x ∂(μ : Measure X) :=
    (h 1).integral_comp (T.homeo 1).measurableEmbedding _
  rwa [he,sub_self] at hh

end Generic

end Katznelson.Lifting
end
