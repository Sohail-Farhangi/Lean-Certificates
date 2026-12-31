module

public import PCoeff.IncidenceSupply

/-! # Incidence cost of an independent bad band on one fiber -/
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

variable {P G H : Kernel k} {δ : ℝ}


theorem fiber [IsFiniteMeasure ν] (h : Density ν D r)
    (hb : ∀ᵐ y ∂ν, y ∈ closedBall 0 R ∧ y ∈ band g t)
    (hr : r ∈ Ioc (0:ℝ) 1) (ht : r ≤ t) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hc : Cross f g M) :
    (∫ y, tent r (f y) ∂ν) ≤ D * doubleCost k R M * t := by
  obtain ⟨v,hv,h₁⟩ := hc.main
  obtain ⟨w,hw,hz,h₂⟩ := hc.other
  have hu := h.two hD hr le_rfl ht hR hc.left hc.right hv h₁ hw hz h₂
  let E := box R f r ∩ band g t
  have he : MeasurableSet E := (box_meas _ _ _).inter (meas_band _ _)
  have hi : Integrable (fun y ↦ tent r (f y)) ν :=
    Integrable.of_bound ((continuous_tent r).comp f.continuous).aestronglyMeasurable (1/r)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (tent_nn _ _)]
        exact tent_bound hr.1 _)
  have hr' := hr.1
  refine (integral_mono_ae hi ((integrable_const (μ:=ν) (1/r)).indicator he) ?_).trans ?_
  · filter_upwards [hb] with y hy
    by_cases hmem : y ∈ E
    · rw [indicator_of_mem hmem]
      exact tent_bound hr' _
    have hl : r ≤ |f y| := le_of_not_gt fun he ↦ hmem ⟨⟨hy.1,he.le⟩,hy.2⟩
    rw [indicator_of_notMem hmem,tent_zero hl]
  rw [integral_indicator he,setIntegral_const,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1/r)).trans_eq (by
    field_simp)

end Incidence

end PMix.Fixed
