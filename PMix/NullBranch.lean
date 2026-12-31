module

public import PMix.Truncate
public import PMix.GeometricLaw
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Null sets under inverse branches and full-volume dictionaries

We only need the upper pyramid estimate on measurable subsets of the
section. Their images are Borel by injectivity and continuity. An arbitrary
null subset of the section can be enlarged to a measurable null subset
before applying the estimate. This permits iteration of the one-step
almost-everywhere cover at every finite depth.
-/

@[expose] public section
noncomputable section

open PMix.SectionMap MeasureTheory Set
open scoped ENNReal

namespace PMix.Tree.Branches.LinearBranches

variable {I : Type*} {k : ℕ} {S : Branches I (Fin k → ℝ)}
    {A : I → Matrix (Fin k) (Fin k) ℝ} {δ : ℝ}

/-- Upper volume control for a measurable subset, before normalization. -/
theorem volume_image_le (H : S.LinearBranches A δ) (w : List I)
    {t : Set (Fin k → ℝ)} (ht : t ⊆ S.base) (hm : MeasurableSet t) :
    (coneVolume k).real (S.act w '' t) ≤
      (δ * entries (wordMatrix A w))⁻¹ ^ k * (coneVolume k).real t := by
  have he : S.act w '' t = project (wordMatrix A w) '' t :=
    image_congr fun _ hx ↦ H.act_eq w (ht hx)
  have hmeas : MeasurableSet (S.act w '' t) :=
    hm.image_of_continuousOn_injOn ((S.act_cont w).mono (ht.trans subset_closure))
      ((S.act_inj w).mono ht)
  have hc := H.cols_word w
  obtain ⟨x, hx⟩ := S.nonempty
  have hpos := (mass_pos hc.col (H.simple hx)).trans_le (mass_le_entries hc.col (H.simple hx))
  rw [he] at hmeas ⊢
  exact upper_real (ht.trans H.simple) hm hmeas hc.det (mul_pos H.positive hpos)
    (fun y hy ↦ mass_ge_entries hc.col (H.inside y (ht hy)))

theorem null_images (H : S.LinearBranches A δ) (hu : 0 < coneVolume k S.base) :
    ∀ i, ∀ t ⊆ S.base, coneNormal S.base t = 0 →
      coneNormal S.base (S.branch i '' t) = 0 := by
  let : IsFiniteMeasure (coneNormal S.base) := coneNormal_finite hu
  have hs : MeasurableSet S.base := by
    rw [← S.U_nil]
    exact S.U_measurable H.compact []
  apply S.null_images_of_measurable (coneNormal S.base) hs
  intro i t ht hm hz
  have hzero : (coneVolume k).real t = 0 := by
    have h := (measureReal_eq_zero_iff (measure_ne_top (coneNormal S.base) t)).mpr hz
    rw [coneNormal_real] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_pos.mpr (coneVolume_real_pos hu)).ne'
  have he : (coneVolume k).real (S.branch i '' t) = 0 := by
    apply le_antisymm _ measureReal_nonneg
    exact (H.volume_image_le [i] ht hm).trans_eq (by rw [hzero, mul_zero])
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [coneNormal_real, he, mul_zero]

/-- Truncate the entire family of `N`-letter blocks, keeping any prescribed
finite subset. Every prescribed block automatically has positive volume. -/
theorem exists_block_selection [Countable I] (H : S.LinearBranches A δ)
    (hu : 0 < coneVolume k S.base)
    (hcover : S.base ≤ᵐ[coneNormal S.base] ⋃ i, S.U [i])
    {N : ℕ} (hN : 0 < N) (F : Finset {w : List I // w.length = N}) :
    Nonempty ((S.blocks N hN).Selection (coneNormal S.base) F) :=
  S.exists_block_selection _ (coneNormal_base hu) hcover (H.null_images hu) hN F
    (fun w _ ↦ H.pos hu w.val)

end PMix.Tree.Branches.LinearBranches
