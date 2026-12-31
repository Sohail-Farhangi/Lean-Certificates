module

public import PMix.CutLevels
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrating disagreements over the threshold -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


theorem cross_sum [IsFiniteMeasure ν] {f : X → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) :
    Integrable (fun t ↦ ν.real (crossBelow f t)) axis ∧
    (∫ t, ν.real (crossBelow f t) ∂axis) = ∫ p, |f p.1 - f p.2| ∂ν := by
  let s := {p : (X × X) × ℝ | p.1 ∈ crossBelow f p.2}
  let g := s.indicator (fun _ ↦ (1:ℝ))
  have hg : Integrable g (ν.prod axis) := (integrable_const _).indicator (cross_meas hf)
  have ha : (fun t ↦ ν.real (crossBelow f t)) = fun t ↦ ∫ p, g (p,t) ∂ν := by
    funext t
    have he : (fun p ↦ g (p,t)) = (crossBelow f t).indicator (fun _ ↦ (1:ℝ)) := rfl
    have hm : MeasurableSet (crossBelow f t) :=
      (cross_meas hf).preimage (measurable_id.prodMk (measurable_const (a:=t)))
    rw [he,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  have hc (p : X × X) : (∫ t, g (p,t) ∂axis) = |f p.1 - f p.2| := by
    have he : (fun t ↦ g (p,t)) = {t | p ∈ crossBelow f t}.indicator
        (fun _ ↦ (1:ℝ)) := rfl
    have hm : MeasurableSet {t | p ∈ crossBelow f t} :=
      (cross_meas hf).preimage ((measurable_const (a:=p)).prodMk measurable_id)
    rw [he,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,cross_area hb]
  rw [ha,← integral_prod_symm g hg,integral_prod g hg]
  simp_rw [hc]
  exact ⟨hg.integral_prod_right,trivial⟩

end PMix.Twist
