module
public import Covers.Preserving

/-! Averaging a real-valued test over four measure-preserving changes of variables. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Filter Set MeasureTheory TopologicalSpace

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {m : Measure X} [IsFiniteMeasure m]

theorem intg {f : X → ℝ} (h : Continuous f) : Integrable f m :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem square_mean {f : X → ℝ} (hf : Continuous f) (hm : m.real univ ≤ 1) :
    (∫ x, f x ∂m)^2 ≤ ∫ x, (f x)^2 ∂m := by
  let a := ∫ x, f x ∂m
  have hh := integral_mono (((intg hf).const_mul (2*a)).sub (integrable_const (a^2)))
    (intg (hf.pow 2)) (μ:=m) (fun x => by change 2*a*f x-a^2 ≤ f x^2; nlinarith [sq_nonneg (f x - a)])
  simp only [Pi.sub_apply,Pi.pow_apply] at hh
  rw [integral_sub ((intg hf).const_mul _) (integrable_const _),integral_const_mul,
    integral_const,smul_eq_mul] at hh
  refine le_trans ?_ hh
  change a^2 ≤ 2*a*a - m.real univ*a^2
  nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg a)]

theorem mean_gap {f g z : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hz : Continuous z) {a b c : X → X} (ha : MeasurePreserving a m m)
    (hb : MeasurePreserving b m m) (hc : MeasurePreserving c m m)
    (ea : MeasurableEmbedding a) (eb : MeasurableEmbedding b) (ec : MeasurableEmbedding c)
    (he : ∀ᵐ x ∂m, f x + f (a x) + f (b x) + f (c x) = 4*g x - 2*z x^2) :
    (∫ x, z x^2 ∂m) = 2*((∫ x, g x ∂m) - (∫ x, f x ∂m)) := by
  have h0 : Integrable f m := intg hf
  have h1 : Integrable (fun x => f (a x)) m := ha.integrable_comp_of_integrable h0
  have h2 : Integrable (fun x => f (b x)) m := hb.integrable_comp_of_integrable h0
  have h3 : Integrable (fun x => f (c x)) m := hc.integrable_comp_of_integrable h0
  have h4 : Integrable (fun x => f x + f (a x)) m := h0.add h1
  have h5 : Integrable (fun x => f x + f (a x) + f (b x)) m := h4.add h2
  have h6 : Integrable (fun x => z x^2) m := intg (hz.pow 2)
  have h := integral_congr_ae he
  rw [integral_add h5 h3,integral_add h4 h2,integral_add h0 h1,ha.integral_comp ea f,
    hb.integral_comp eb f,hc.integral_comp ec f,
    integral_sub ((intg hg).const_mul _) (h6.const_mul _),
    integral_const_mul,integral_const_mul] at h
  linarith

end Katznelson.Eleven
end
