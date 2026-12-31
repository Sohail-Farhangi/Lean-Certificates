module

public import PMix.Gain
public import Mathlib.MeasureTheory.Measure.Real
public import PMix.Pyramid
public import PMix.RauzyWidths

/-! # Width cones cut by the height hyperplane

We work with unnormalized widths, in full dimension. The density factor
is the product of the heights; after this correction the total volume
does not depend on the heights. No limit of the normalized Rauzy map
or invariant probability for it is used.
-/
@[expose] public section
noncomputable section
open Matrix Finset MeasureTheory Set
open scoped Matrix ENNReal
namespace PMix.Rauzy

variable {k : ℕ} {x y : Fin k → ℝ} {s t : Set (Fin k → ℝ)}

def cap (x : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {y | (∀ i, 0 < y i) ∧ x ⬝ᵥ y ≤ 1}

def weight (x : Fin k → ℝ) (s : Set (Fin k → ℝ)) : ℝ :=
  (∏ i, x i) * volume.real (cap x ∩ s)

theorem cap_one (y : Fin k → ℝ) :
    y ∈ cap 1 ↔ (∀ i, 0 < y i) ∧ (∑ i, y i) ≤ 1 := by
  simp [cap,dotProduct]

theorem Tall.cap_box (hx : Tall x) : cap x ⊆ Set.Icc (0 : Fin k → ℝ) 1 := by
  intro z hz
  refine ⟨fun i ↦ (hz.1 i).le,fun i ↦ ?_⟩
  exact (le_mul_of_one_le_left (hz.1 i).le (hx i)).trans
    ((Finset.single_le_sum (f := fun j ↦ x j * z j)
      (fun j _ ↦ (mul_pos (hx.pos j) (hz.1 j)).le) (mem_univ i)).trans hz.2)

theorem Tall.cap_finite (hx : Tall x) : volume (cap x) ≠ ∞ :=
  (measure_lt_top_mono hx.cap_box (isCompact_Icc.measure_lt_top)).ne

theorem Tall.cut_finite (hx : Tall x) (s : Set (Fin k → ℝ)) :
    volume (cap x ∩ s) ≠ ∞ :=
  (lt_of_le_of_lt (measure_mono inter_subset_left) (lt_top_iff_ne_top.mpr hx.cap_finite)).ne

theorem Tall.prod_pos (hx : Tall x) : 0 < ∏ i, x i :=
  Finset.prod_pos fun i _ ↦ hx.pos i

theorem Tall.weight_nonneg (hx : Tall x) (s : Set (Fin k → ℝ)) :
    0 ≤ weight x s := mul_nonneg hx.prod_pos.le measureReal_nonneg

theorem Tall.weight_mono (hx : Tall x) (hs : s ⊆ t) :
    weight x s ≤ weight x t :=
  mul_le_mul_of_nonneg_left
    (measureReal_mono (inter_subset_inter (Set.Subset.refl _) hs) (hx.cut_finite t)) hx.prod_pos.le

theorem Tall.cap_diagonal (hx : Tall x) :
    (Matrix.toLin' (diagonal x)) '' cap x = cap 1 := by
  ext z
  rw [cap_one]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simp only [toLin'_apply,mulVec_diagonal]
    exact ⟨fun i ↦ mul_pos (hx.pos _) (hy.1 i),hy.2⟩
  · rintro ⟨hz,hb⟩
    have h (i) : x i * (z i / x i) = z i := mul_div_cancel₀ _ (hx.pos i).ne'
    refine ⟨fun i ↦ z i / x i,⟨fun i ↦ div_pos (hz _) (hx.pos _),?_⟩,?_⟩
    · simp only [dotProduct,h]; exact hb
    · funext i
      simp only [toLin'_apply,mulVec_diagonal,h]

theorem Tall.weight_total (hx : Tall x) :
    weight x Set.univ = volume.real (cap (1 : Fin k → ℝ)) := by
  rw [weight,inter_univ,measureReal_def,measureReal_def,← hx.cap_diagonal,
      Measure.addHaar_image_linearMap,LinearMap.det_toLin',det_diagonal,
      abs_of_pos hx.prod_pos,ENNReal.toReal_mul,ENNReal.toReal_ofReal hx.prod_pos.le]

theorem Tall.weight_le (hx : Tall x) (s : Set (Fin k → ℝ)) :
    weight x s ≤ volume.real (cap (1 : Fin k → ℝ)) :=
  (hx.weight_mono (subset_univ s)).trans_eq hx.weight_total

end PMix.Rauzy
