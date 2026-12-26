module

public import IET.LocalPaired
public import Mathlib.Probability.Kernel.Disintegration.Unique

/-! # Invariance of a skew product with a varying conditional measure -/

@[expose] public section
noncomputable section
namespace IET.Chart

open Filter MeasureTheory Set ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [SFinite μ]
  {R : X → X} {S : X × Y → X × Y} {K : Kernel X Y} [IsMarkovKernel K]

theorem skew_preserving (hR : MeasurePreserving R μ μ) (hm : Measurable S)
    (h : ∀ p, (S p).1 = R p.1)
    (hf : ∀ᵐ x ∂μ, MeasurePreserving (fun y => (S (x,y)).2) (K x) (K (R x))) :
    MeasurePreserving S (μ ⊗ₘ K) (μ ⊗ₘ K) := by
  refine ⟨hm,?_⟩
  ext A hA
  rw [Measure.map_apply hm hA, Measure.compProd_apply (hm hA), Measure.compProd_apply hA]
  let f (x : X) := K x (Prod.mk x ⁻¹' A)
  have hfm : Measurable f := Kernel.measurable_kernel_prodMk_left hA
  have he : (∫⁻ x, f (R x) ∂μ) = ∫⁻ x, f x ∂μ := by
    rw [← lintegral_map hfm hR.measurable,hR.map_eq]
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [hf] with x hx
  change K x (Prod.mk x ⁻¹' (S ⁻¹' A)) = K (R x) (Prod.mk (R x) ⁻¹' A)
  rw [← hx.map_eq, Measure.map_apply hx.measurable (measurable_prodMk_left hA)]
  congr 1
  ext y
  simp only [mem_preimage]
  rw [show (R x,(S (x,y)).2) = S (x,y) from Prod.ext (h (x,y)).symm rfl]

theorem skew_product_preserving {ν : Measure Y} [IsProbabilityMeasure ν]
    (hR : MeasurePreserving R μ μ) (hm : Measurable S)
    (h : ∀ p, (S p).1 = R p.1)
    (hf : ∀ x, MeasurePreserving (fun y => (S (x,y)).2) ν ν) :
    MeasurePreserving S (μ.prod ν) (μ.prod ν) := by
  rw [← Measure.compProd_const]
  exact skew_preserving hR hm h (.of_forall hf)

end IET.Chart
end
