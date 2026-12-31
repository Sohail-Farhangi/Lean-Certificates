module

public import PMix.ConeVolume
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Comparing pyramids under a projective map (§4.4)

On the unit truncated positive cone, the image of a radial segment in
direction x has length parameter mass A x. Squeezing between scaled
linear images gives distortion without a projective Jacobian formula.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Matrix
open scoped Matrix ENNReal
namespace PMix.SectionMap

variable {k : ℕ} {x : Fin k → ℝ} {s : Set (Fin k → ℝ)}
    {A : Matrix (Fin k) (Fin k) ℝ} {r : ℝ}

def pyramid (s : Set (Fin k → ℝ)) := normalize ⁻¹' s ∩ cone k

theorem rep_cone (hx : x ∈ cone k) : (∑ i, x i) • normalize x = x :=
  smul_inv_smul₀ hx.2.1.ne' _


theorem pyramid_ray (hs : s ⊆ simplex k) (hx : x ∈ s) (hr : 0 < r) (hr' : r ≤ 1) :
    r • x ∈ pyramid s := by
  have hv := hs hx
  have he : ∑ i, (r • x) i = r := by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hv.2,mul_one]
  constructor
  · change normalize (r • x) ∈ s
    rw [normalize, he, inv_smul_smul₀ hr.ne']
    exact hx
  · exact ⟨fun i ↦ mul_nonneg hr.le (hv.1 i), he.symm ▸ hr, he.symm ▸ hr'⟩

def rescale (A : Matrix (Fin k) (Fin k) ℝ) (r : ℝ) := r⁻¹ • Matrix.toLin' A

theorem rescale_eq (A : Matrix (Fin k) (Fin k) ℝ) {x : Fin k → ℝ}
    (hx : 0 < mass A x) (r t : ℝ) :
    rescale A r (t • x) = ((t * mass A x) / r) • project A x := by
  rw [project, smul_smul, show t * mass A x / r * (mass A x)⁻¹ = r⁻¹ * t by
    field_simp]
  simp only [rescale, LinearMap.smul_apply, Matrix.toLin'_apply, mulVec_smul, smul_smul]


theorem pyramid_lower (hs : s ⊆ simplex k) (ha : ∀ i j, 0 ≤ A i j)
    (hc : ∀ j, 0 < ∑ i, A i j) (hr : 0 < r) (hu : ∀ x ∈ s, mass A x ≤ r) :
    rescale A r '' pyramid s ⊆ pyramid (project A '' s) := by
  rintro _ ⟨y, hy, rfl⟩
  have hx : normalize y ∈ s := hy.1
  have hm := mass_pos hc (hs hx)
  have ht := hy.2.2.1
  have hz : project A '' s ⊆ simplex k :=
    image_subset_iff.mpr (fun _ h ↦ mapsTo_project ha hc (hs h))
  rw [← rep_cone hy.2, rescale_eq A hm]
  exact pyramid_ray hz (mem_image_of_mem _ hx) (div_pos (mul_pos ht hm) hr)
    ((div_le_one hr).mpr ((mul_le_of_le_one_left hm.le hy.2.2.2).trans (hu _ hx)))

theorem pyramid_upper (hs : s ⊆ simplex k) (hr : 0 < r) (hl : ∀ x ∈ s, r ≤ mass A x) :
    pyramid (project A '' s) ⊆ rescale A r '' pyramid s := by
  intro y hy
  obtain ⟨x,hx,he⟩ := (show normalize y ∈ project A '' s from hy.1)
  have hm := hr.trans_le (hl x hx)
  let t := (∑ i, y i) * r / mass A x
  have ht := hy.2.2.1
  have ht' : t ≤ 1 := (div_le_one hm).mpr
    ((mul_le_of_le_one_left hr.le hy.2.2.2).trans (hl x hx))
  refine ⟨_,pyramid_ray hs hx (div_pos (mul_pos ht hr) hm) ht',?_⟩
  rw [rescale_eq A hm, div_mul_cancel₀ _ hm.ne', mul_div_cancel_right₀ _ hr.ne', he, rep_cone hy.2]


theorem volume_rescale {A : Matrix (Fin k) (Fin k) ℝ} (ha : |A.det| = 1)
    (hr : 0 < r) (s : Set (Fin k → ℝ)) :
    volume (rescale A r '' s) = ENNReal.ofReal (r⁻¹ ^ k) * volume s := by
  rw [Measure.addHaar_image_linearMap, rescale, LinearMap.det_smul, LinearMap.det_toLin',
    abs_mul, ha, mul_one, Module.finrank_pi, Fintype.card_fin,
    abs_of_pos (pow_pos (inv_pos.mpr hr) _)]


theorem lower_real (hs : s ⊆ simplex k) (hs' : MeasurableSet s)
    (ht : MeasurableSet (project A '' s)) (ha : ∀ i j, 0 ≤ A i j)
    (hc : ∀ j, 0 < ∑ i, A i j) (hd : |A.det| = 1)
    (hr : 0 < r) (hu : ∀ x ∈ s, mass A x ≤ r) :
    r⁻¹ ^ k * (coneVolume k).real s ≤ (coneVolume k).real (project A '' s) := by
  have h : ENNReal.ofReal (r⁻¹ ^ k) * coneVolume k s ≤ coneVolume k (project A '' s) := by
    rw [coneVolume_apply hs', coneVolume_apply ht, ← volume_rescale hd hr]
    exact measure_mono (pyramid_lower hs ha hc hr hu)
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hh
  exact hh

theorem upper_real (hs : s ⊆ simplex k) (hs' : MeasurableSet s)
    (ht : MeasurableSet (project A '' s)) (hd : |A.det| = 1)
    (hr : 0 < r) (hl : ∀ x ∈ s, r ≤ mass A x) :
    (coneVolume k).real (project A '' s) ≤ r⁻¹ ^ k * (coneVolume k).real s := by
  have h : coneVolume k (project A '' s) ≤ ENNReal.ofReal (r⁻¹ ^ k) * coneVolume k s := by
    rw [coneVolume_apply hs', coneVolume_apply ht, ← volume_rescale hd hr]
    exact measure_mono (pyramid_upper hs hr hl)
  have hh := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hh
  exact hh

end PMix.SectionMap
