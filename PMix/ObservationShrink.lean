module

public import PMix.ObservationRational
public import PMix.ObservationArray

/-! # Recovering invariance under a contracting recoding -/
@[expose] public section
noncomputable section
namespace PMix.Observation
open Set Filter MeasureTheory MeasurableSpace
open scoped Topology

variable {Y : Type*} [mY : MeasurableSpace Y] [CountablyGenerated Y]

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
open PMix.Sectors PMix.Variation

def discrepancy (ν : Measure X) (H : Motion X) (j : X → Y) (c : ℝ) : Values :=
  fun q I ↦ ν.real (H.move (c*q) ⁻¹' (j ⁻¹' test Y I)) - ν.real (j ⁻¹' test Y I)

variable {H : Motion X} {j : ℕ → X → Y} {c : ℕ → ℝ}

theorem shrink (hs : Stable ν (fun t ↦ H.move t))
    (hm : ∀ i, Measurable (j i)) (hc : Tendsto c atTop (𝓝 0)) (q : ℚ) (I : Finset ℕ) :
    Tendsto (fun i ↦ discrepancy ν H (j i) (c i) q I) atTop (𝓝 0) := by
  have ht : Tendsto (fun i ↦ c i * (q:ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hc.mul_const (q:ℝ)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [ht.eventually (hs ε hε)] with i hi
  rw [Real.dist_eq,sub_zero]
  exact hi _ ((test_meas I).preimage (hm i))

theorem discrepancy_zero [IsFiniteMeasure ν] (hm : ∀ t, Measurable (H.move t))
    {u : X → Y} (hu : MeasurableEmbedding u) {q : ℚ}
    (hz : ∀ I, discrepancy ν H u 1 q I = 0) : MeasurePreserving (H.move q) ν ν := by
  have he : (ν.map (H.move q)).map u = ν.map u := by
    apply test_ext
    intro I
    have hh := hz I
    rw [discrepancy,one_mul,sub_eq_zero] at hh
    rw [measureReal_def,measureReal_def,Measure.map_apply hu.measurable (test_meas _),
      Measure.map_apply hu.measurable (test_meas _),
      Measure.map_apply (hm q) ((test_meas _).preimage hu.measurable)]
    exact hh
  refine ⟨hm q,?_⟩
  ext s hs
  have h := congrArg (fun m : Measure Y ↦ m (u '' s)) he
  have hs' := hu.measurableSet_image.mpr hs
  simpa only [Measure.map_apply hu.measurable hs',hu.injective.preimage_image] using h

end PMix.Observation
