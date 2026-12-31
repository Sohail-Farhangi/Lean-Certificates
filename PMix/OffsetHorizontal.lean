module

public import PMix.OffsetPieces
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Horizontal averaging and the two endpoint errors -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
namespace PMix.Offset

/-- Arguments of a chart function are (vertical, horizontal). -/
def horizontal (w : ℝ) (g : ℝ × ℝ → ℝ) (z : ℝ) :=
  w⁻¹ * ∫ ξ in Ioo 0 w, g (z,ξ)

variable {w h z D c : ℝ} {g : ℝ × ℝ → ℝ}

theorem horizontal_measurable (hg : Measurable g) (w : ℝ) : Measurable (horizontal w g) :=
  measurable_const.mul (hg.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioo 0 w))).measurable

theorem horizontal_le (hw : 0 < w) (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc 0 D) (hc : ∀ᵐ ξ ∂volume.restrict (Ioo 0 w), g (z,ξ) ≤ c) :
    horizontal w g z ≤ c := by
  have hi : IntegrableOn (fun ξ ↦ g (z,ξ)) (Ioo 0 w) := by
    refine Integrable.of_bound (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      D (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]
    exact (hb _).2
  have hcmp := integral_mono_ae (show Integrable _ _ from hi) (integrable_const c) hc
  change (∫ ξ in Ioo 0 w, g (z,ξ)) ≤ ∫ _ in Ioo 0 w, c at hcmp
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioo_of_le hw.le,sub_zero] at hcmp
  exact (inv_mul_le_iff₀ hw).mpr hcmp

theorem horizontal_bound (hw : 0 < w) (hg : Measurable g) (hb : ∀ x, g x ∈ Icc 0 D)
    (z : ℝ) : horizontal w g z ∈ Icc 0 D :=
  ⟨mul_nonneg (inv_pos.mpr hw).le (integral_nonneg fun _ ↦ (hb _).1),
    horizontal_le hw hg hb (.of_forall fun _ ↦ (hb _).2)⟩

theorem horizontal_integral (hw : 0 < w) (g : ℝ × ℝ → ℝ) (h : ℝ) :
    w * (∫ z in Ioo 0 h, horizontal w g z) = ∫ z in Ioo 0 h, ∫ ξ in Ioo 0 w, g (z,ξ) := by
  unfold horizontal
  rw [integral_const_mul,← mul_assoc,mul_inv_cancel₀ hw.ne',one_mul]

theorem two_errors {Y : Type*} [PseudoMetricSpace Y] {x y u v : Y} {U : ℝ}
    (hx : dist u x ≤ 1/U) (hy : dist v y ≤ 1/U) :
    dist u v ≤ dist x y + 2/U := by
  have h := dist_triangle u x v
  have h' := dist_triangle x y v
  rw [dist_comm y v] at h'
  simp only [div_eq_mul_inv] at hx hy ⊢
  linarith only [h,h',hx,hy]

end PMix.Offset
