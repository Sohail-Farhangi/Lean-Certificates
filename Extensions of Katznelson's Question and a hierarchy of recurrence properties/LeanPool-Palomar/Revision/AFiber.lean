module
public import Revision.JResults
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Norm and distance formulas for square-integrable observables in the compact fibers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {K : Type} [MeasurableSpace K] {ν : Measure K}

theorem sq (f : Lp ℝ 2 ν) : ‖f‖ ^ 2 = ∫ k, f k ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp [pow_two]

theorem formula {f g : K → ℝ} {u v : Lp ℝ 2 ν} (hf : u =ᵐ[ν] f) (hg : v =ᵐ[ν] g) :
    dist u v ^ 2 = ∫ k, (f k - g k) ^ 2 ∂ν := by
  rw [dist_eq_norm,sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v,hf,hg] with k hk h h'
  rw [hk,Pi.sub_apply,h,h']

variable {Z W : Type} [MeasurableSpace Z] [MetricSpace W] [MeasurableSpace W]
  [BorelSpace W] [SecondCountableTopology W]

theorem measurable_dists {f : Z → W} (h : ∀ w, Measurable (fun z => dist (f z) w)) :
    Measurable f := by
  apply measurable_of_isOpen
  intro U hu
  choose ε he hs using fun x : U => Metric.isOpen_iff.mp hu x.val x.property
  obtain ⟨s,hc,hh⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U => Metric.ball x.val (ε x)) (fun _ => Metric.isOpen_ball)
  have ht : U = ⋃ x ∈ s, Metric.ball x.val (ε x) := by
    rw [hh]
    exact Set.Subset.antisymm
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (he _)⟩)
      (Set.iUnion_subset hs)
  rw [ht,Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion hc fun x _ => measurableSet_lt (h x.val) measurable_const

end Katznelson.Lifting.Averaging
end
