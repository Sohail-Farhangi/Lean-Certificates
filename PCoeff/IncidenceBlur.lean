module

public import PCoeff.IncidenceVolume
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Smoothing against a measure of small ball mass -/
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


theorem blur [IsFiniteMeasure μ] (hr : 0 < r)
    (hμ : ∀ y, μ.real (closedBall y r) ≤ D * (2*r)^k)
    {F G : Space k → ℝ} (hf : Integrable F μ) (hg : Integrable G)
    (hn : ∀ y, 0 ≤ G y)
    (he : ∀ᵐ x ∂μ, ∀ y ∈ closedBall x r, F x ≤ G y) :
    ∫ x, F x ∂μ ≤ D * ∫ y, G y := by
  let P : Set (Space k × Space k) := {z | dist z.1 z.2 ≤ r}
  have hp : MeasurableSet P :=
    measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
  let H := P.indicator (fun z ↦ G z.2)
  have hi : Integrable H (μ.prod volume) := (hg.comp_snd (μ := μ)).indicator hp
  have hu (x : Space k) : (fun y ↦ H (x,y)) = (closedBall x r).indicator G := by
    ext y
    simp [H,P,indicator,mem_closedBall,dist_comm x y]
  have hv (y : Space k) : (fun x ↦ H (x,y)) = (closedBall y r).indicator (fun _ ↦ G y) := by
    ext x
    simp [H,P,indicator,mem_closedBall]
  have hb : (2*r)^k * (∫ x, F x ∂μ) ≤ ∫ x, ∫ y, H (x,y) ∂volume ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hf.const_mul _) hi.integral_prod_left ?_
    filter_upwards [he] with x hx
    simp only [hu,integral_indicator measurableSet_closedBall]
    have h : IntegrableOn (fun _ : Space k ↦ F x) (closedBall x r) volume :=
      integrableOn_const (ball_fin _ _)
    have ht := setIntegral_mono_on h hg.integrableOn measurableSet_closedBall hx
    rwa [setIntegral_const,smul_eq_mul,Upper.point_volume _ hr.le] at ht
  rw [integral_integral_swap (f := fun x y ↦ H (x,y)) hi] at hb
  rw [← mul_le_mul_iff_right₀ (show 0 < (2*r)^k by positivity),← mul_assoc,mul_comm _ D,
    ← integral_const_mul _ G]
  refine hb.trans (integral_mono hi.integral_prod_right (hg.const_mul _) (fun y ↦ ?_))
  simp only [hv,integral_indicator_const _ measurableSet_closedBall,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hμ _) (hn _)

end Incidence

end PMix.Fixed
