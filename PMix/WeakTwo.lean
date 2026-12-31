module

public import PMix.WeakAverage

/-! # Two successive varying integrations for independent samples -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Weak

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] {M : ℕ → ProbabilityMeasure X} {m : ProbabilityMeasure X}


variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [HasOuterApproxClosed Y] {N : ℕ → ProbabilityMeasure Y} {l : ProbabilityMeasure Y}

theorem double [FirstCountableTopology X] [FirstCountableTopology Y]
    {f : ℕ → Y × X → ℝ} {g : Y × X → ℝ}
    (ht : Tendsto M atTop (𝓝 m)) (hs : Tendsto N atTop (𝓝 l))
    (hf : ∀ j, Measurable (f j)) (hg : Measurable g)
    (bf : ∀ j x, ∀ᵐ y ∂(N j : Measure Y), |f j (y,x)| ≤ 1)
    (bg : ∀ x, ∀ᵐ y ∂(l : Measure Y), |g (y,x)| ≤ 1)
    (h : ∀ᵐ x ∂(m : Measure X), ∀ᵐ y ∂(l : Measure Y), Approaches f g (y,x)) :
    Tendsto (fun j ↦ ∫ x, ∫ y, f j (y,x) ∂(N j : Measure Y) ∂(M j : Measure X)) atTop
      (𝓝 (∫ x, ∫ y, g (y,x) ∂(l : Measure Y) ∂(m : Measure X))) := by
  refine integral ht (fun j ↦ ((hf j).stronglyMeasurable.integral_prod_left').measurable)
    (hg.stronglyMeasurable.integral_prod_left').measurable ?_ ?_ ?_
  · exact fun j ↦ .of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
        norm_integral_le_of_norm_le_const (f := fun y ↦ f j (y,x)) (μ := (N j : Measure Y))
          (C := 1) (by simpa only [Real.norm_eq_abs] using bf j x)
  · exact .of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
        norm_integral_le_of_norm_le_const (f := fun y ↦ g (y,x)) (μ := (l : Measure Y))
          (C := 1) (by simpa only [Real.norm_eq_abs] using bg x)
  filter_upwards [h] with x hx
  apply by_seq
  intro a ha v hv
  refine integral (f := fun j y ↦ f (a j) (y,v j)) (g := fun y ↦ g (y,x)) (hs.comp ha)
    (fun j ↦ (hf _).comp (measurable_id.prodMk measurable_const))
    (hg.comp (measurable_id.prodMk measurable_const)) (fun j ↦ bf _ _) (bg x) ?_
  filter_upwards [hx] with y hy
  apply by_seq
  intro b hb w hw
  exact hy.comp ((ha.comp hb).prodMk (hw.prodMk_nhds (hv.comp hb)))

end PMix.Weak
