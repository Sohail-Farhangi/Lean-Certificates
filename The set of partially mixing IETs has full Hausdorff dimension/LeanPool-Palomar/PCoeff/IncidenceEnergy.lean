module

public import PCoeff.IncidenceAverage

/-! # Fubini identity for the square of the difference transform -/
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


def signal (B : Kernel k) (μ : Measure (Space k)) (r : ℝ) (y : Space k) :=
  ∫ x, fluct r (B x y) ∂μ

def energy (B : Kernel k) (μ : Measure (Space k)) (R r : ℝ) (y : Space k) :=
  hood R y * (signal B μ r y)^2

def coupled (B : Kernel k) (R r : ℝ) (z : Space k × Space k × Space k) :=
  hood R z.1 * (fluct r (B z.2.1 z.1) * fluct r (B z.2.2 z.1))

theorem coupled_int [IsFiniteMeasure μ] (B : Kernel k) (R : ℝ) (hr : 0 < r) :
    Integrable (coupled B R r) (volume.prod (μ.prod μ)) := by
  have hi := hood_integrable (G := fun _ : Space k ↦ 2/r*(2/r)) continuous_const R
  have hc : Continuous (coupled B R r) :=
    ((continuous_hood R).comp continuous_fst).mul
      (((continuous_fluct r).comp ((B.continuous.comp continuous_snd.fst).clm_apply
        continuous_fst)).mul
        ((continuous_fluct r).comp ((B.continuous.comp continuous_snd.snd).clm_apply
          continuous_fst)))
  apply (hi.comp_fst (μ.prod μ)).mono' hc.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,coupled,abs_mul,abs_of_nonneg (hood_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (product_bound hr _ _) (hood_nonneg _ _)

theorem coupled_inner [IsFiniteMeasure μ] (B : Kernel k) (R r : ℝ) (y : Space k) :
    (∫ z, coupled B R r (y,z) ∂μ.prod μ) = energy B μ R r y := by
  simp only [coupled,energy,signal]
  rw [integral_const_mul,sq,integral_prod_mul (fun x ↦ fluct r (B x y)) (fun x ↦ fluct r (B x y))]

theorem energy_int [IsFiniteMeasure μ] (B : Kernel k) (R : ℝ) (hr : 0 < r) :
    Integrable (energy B μ R r) := by
  have hi := (coupled_int (μ := μ) B R hr).integral_prod_left
  simpa only [coupled_inner] using hi

end Incidence

end PMix.Fixed
