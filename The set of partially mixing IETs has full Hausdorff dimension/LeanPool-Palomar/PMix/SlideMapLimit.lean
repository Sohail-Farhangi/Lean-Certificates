module

public import PMix.SlideLayer

/-! # Pointwise limits determine push-forwards of finite laws -/
@[expose] public section
noncomputable section
namespace PMix.Slicing
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction
variable {X : Type*} [MeasurableSpace X] {Y : Type*} [MeasurableSpace Y]
  [MetricSpace Y] [BorelSpace Y] {W : ℕ → X → Y} {g : X → Y}
  {ν σ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure σ]

theorem read_limit (hm : ∀ i, Measurable (W i)) (hg : Measurable g)
    (ht : ∀ x, Tendsto (fun n ↦ W n x) atTop (𝓝 (g x))) (f : Y →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, f x ∂(ν.map (W i))) atTop (𝓝 (∫ x, f x ∂(ν.map g))) := by
  have h i : (∫ x, f x ∂(ν.map (W i))) = ∫ x, f (W i x) ∂ν :=
    integral_map (hm i).aemeasurable f.continuous.measurable.aestronglyMeasurable
  simp only [h,integral_map hg.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (μ := ν) (F := fun i x ↦ f (W i x))
    (f := fun x ↦ f (g x)) (fun _ ↦ ‖f‖)
    (fun i ↦ (f.continuous.measurable.comp (hm i)).aestronglyMeasurable)
    (integrable_const _) (fun i ↦ .of_forall fun x ↦ f.norm_coe_le_norm _)
    (.of_forall fun x ↦ f.continuous.continuousAt.tendsto.comp (ht x))

theorem map_limit (hm : ∀ i, Measurable (W i)) (hg : Measurable g)
    (ht : ∀ x, Tendsto (fun n ↦ W n x) atTop (𝓝 (g x)))
    (he : ∀ i, ν.map (W i) = σ.map (W i)) : ν.map g = σ.map g := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have h := read_limit (ν := ν) hm hg ht f
  simp only [he] at h
  exact tendsto_nhds_unique h (read_limit hm hg ht f)

end PMix.Slicing
