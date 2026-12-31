module

public import PMix.ObservationShrink

/-! # Recovering invariance under a contracting recoding -/
@[expose] public section
noncomputable section
namespace PMix.Observation
open Set Filter MeasureTheory MeasurableSpace
open scoped Topology

variable {Y : Type*} [mY : MeasurableSpace Y] [CountablyGenerated Y]

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
open PMix.Sectors PMix.Variation

theorem invariant [IsFiniteMeasure ν] {H : Motion X} (hm : ∀ t, Measurable (H.move t))
    (hs : Stable ν (fun t ↦ H.move t))
    {j : ℕ → X → Y} (hj : ∀ i, Measurable (j i)) (h₀ : MeasurableEmbedding (j 0))
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) (ht : c 0 = 1)
    (hr : Returns (fun n ↦ discrepancy ν H (j n) (c n))) (t : ℝ) :
    MeasurePreserving (H.move t) ν ν := by
  refine H.of_rat hm hs (fun q ↦ discrepancy_zero hm h₀ (fun I ↦ ?_)) t
  rw [← ht]
  exact hr q I (shrink hs hj hc q I)

end PMix.Observation
