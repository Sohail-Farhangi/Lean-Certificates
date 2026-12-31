module

public import PMix.WeakCap

/-! # Weak convergence under a varying sequence of measurable maps -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Weak

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : ℕ → X → Y} {g : X → Y}

variable [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed X]
    {M : ℕ → ProbabilityMeasure X} {N : ℕ → ProbabilityMeasure Y}
    {m : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}

theorem push (ht : Tendsto M atTop (𝓝 m))
    (hf : ∀ j, MeasurePreserving (f j) (M j) (N j)) (hg : MeasurePreserving g m ν)
    (h : ∀ᵐ x ∂(m : Measure X), Approaches f g x) : Tendsto N atTop (𝓝 ν) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro S hS
  have hc (j : ℕ) : IsClosed (cap f S j) := isClosed_closure
  have hi := tendsto_measure_iInter_atTop (μ := (m : Measure X))
    (fun j ↦ (hc j).measurableSet.nullMeasurableSet) (decreasing (f := f) S)
    ⟨0,measure_ne_top _ _⟩
  refine le_trans (le_of_tendsto_of_tendsto tendsto_const_nhds hi ?_) ?_
  · refine .of_forall fun n ↦ le_trans ?_
      (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht (hc n))
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop n] with j hj
    rw [← (hf j).measure_preimage hS.measurableSet.nullMeasurableSet]
    exact measure_mono fun x hx ↦ subset_closure ⟨j,hj,hx⟩
  rw [← hg.measure_preimage hS.measurableSet.nullMeasurableSet]
  apply measure_mono_ae
  filter_upwards [h] with x hx using fun hx' ↦ caps hS hx hx'

end PMix.Weak
