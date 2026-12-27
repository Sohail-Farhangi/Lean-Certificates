module
public import Szemeredi.GraphCorrect

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Simultaneous approximation with vanishing correction costs -/
variable {B Y I : Type*} [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    [MeasurableSpace Y] [StandardBorelSpace Y] {L : Filter I}

theorem correct_eventually (τ : ProbabilityMeasure Y) {t : I → Y → B} {n : Y → B}
    (ht : ∀ i, Measurable (t i)) (hn : Measurable n) (hs : ∀ i, Spare (τ : Measure Y) (t i))
    (h : ∀ b, Tendsto (fun i => (τ : Measure Y).real (t i ⁻¹' {b})) L
      (𝓝 ((τ : Measure Y).real (n ⁻¹' {b})))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in L, ∃ a : Endo τ, (τ : Measure Y).real {y | t i y ≠ n (a y)} ≤ ε := by
  let β (i : I) := (τ : Measure Y).map (t i)
  let α := (τ : Measure Y).map n
  have : IsProbabilityMeasure α := ⟨by simp [α,Measure.map_apply hn]⟩
  have : ∀ i, IsProbabilityMeasure (β i) := fun i => ⟨by simp [β,Measure.map_apply (ht i)]⟩
  have h' (b : B) : Tendsto (fun i => (β i).real {b}) L (𝓝 (α.real {b})) := by
    simpa only [α,β,Measure.real,Measure.map_apply hn (measurableSet_singleton b),
      Measure.map_apply (ht _) (measurableSet_singleton b)] using h b
  let c := ENNReal.ofReal (1 - ε)
  have hc : c < 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (sub_lt_self _ hε)
  filter_upwards [dominated h' hc] with i hi
  obtain ⟨a,ha⟩ := correct τ (ht i) hn (hs i) hc hi
  refine ⟨a,(ENNReal.toReal_mono (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne ha).trans ?_⟩
  rw [ENNReal.toReal_sub_of_le hc.le ENNReal.one_ne_top,ENNReal.toReal_one]
  rw [sub_le_comm]
  unfold c
  rw [ENNReal.toReal_ofReal']
  exact le_max_left _ _

end Szemeredi.Graph
