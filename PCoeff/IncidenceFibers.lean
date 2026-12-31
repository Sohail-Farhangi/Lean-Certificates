module

public import PCoeff.IncidenceRadial

/-! # Integrating the real masses of product fibers -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}


section
variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V] {α : Measure U} {β : Measure V}
  [IsFiniteMeasure α] [IsFiniteMeasure β]

theorem fibers {E : Set (U × V)} (he : MeasurableSet E) :
    Integrable (fun x ↦ β.real (Prod.mk x ⁻¹' E)) α ∧
      (α.prod β).real E = ∫ x, β.real (Prod.mk x ⁻¹' E) ∂α := by
  let F := E.indicator (fun _ ↦ (1:ℝ))
  have hi : Integrable F (α.prod β) := (integrable_const _).indicator he
  have hh (x : U) : (∫ y, F (x,y) ∂β) = β.real (Prod.mk x ⁻¹' E) := by
    have hx : (fun y ↦ F (x,y)) = (Prod.mk x ⁻¹' E).indicator (fun _ ↦ (1:ℝ)) := by
      ext y
      simp [F,indicator]
    rw [hx,integral_indicator_const _ (show MeasurableSet (Prod.mk x ⁻¹' E) from he.preimage (measurable_const.prodMk measurable_id)),
      smul_eq_mul,mul_one]
  refine ⟨by simpa only [hh] using hi.integral_prod_left,?_⟩
  have ht := integral_prod F hi
  simp only [hh] at ht
  rw [← ht,integral_indicator_const 1 he,smul_eq_mul,mul_one]

end

end Incidence

end PMix.Fixed
