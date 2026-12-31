module

public import PMix.SectionMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cone volume on the normalized simplex

Project Lebesgue measure radially from the positive truncated cone onto
the simplex. All sets are taken in the ambient coordinate space, so neither
a choice of affine chart nor an induced surface measure is required.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace PMix.SectionMap

variable {k : ℕ}

/-- Normalization by total coordinate mass, with the field convention at zero. -/
def normalize (x : Fin k → ℝ) : Fin k → ℝ := (∑ i, x i)⁻¹ • x

/-- Positive cone truncated at unit mass, omitting the origin. -/
def cone (k : ℕ) : Set (Fin k → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ 0 < (∑ i, x i) ∧ (∑ i, x i) ≤ 1}

def coneVolume (k : ℕ) : Measure (Fin k → ℝ) :=
  (volume.restrict (cone k)).map normalize

theorem measurable_normalize (k : ℕ) : Measurable (normalize (k := k)) := by
  have hsum : Continuous (fun x : Fin k → ℝ ↦ ∑ i, x i) := by fun_prop
  exact Measurable.of_eval fun i ↦ hsum.measurable.inv.mul (measurable_pi_apply i)

theorem measurableSet_cone (k : ℕ) : MeasurableSet (cone k) := by
  have hsum : Continuous (fun x : Fin k → ℝ ↦ ∑ i, x i) := by fun_prop
  have h : cone k = Ici (0 : Fin k → ℝ) ∩
      (fun x : Fin k → ℝ ↦ ∑ i, x i) ⁻¹' Ioc 0 1 := rfl
  rw [h]
  exact measurableSet_Ici.inter (measurableSet_Ioc.preimage hsum.measurable)

theorem coneVolume_apply {s : Set (Fin k → ℝ)} (hs : MeasurableSet s) :
    coneVolume k s = volume (normalize ⁻¹' s ∩ cone k) := by
  rw [coneVolume, Measure.map_apply (measurable_normalize k) hs,
    Measure.restrict_apply (hs.preimage (measurable_normalize k))]

theorem normalize_mem_simplex {x : Fin k → ℝ} (hx : x ∈ cone k) :
    normalize x ∈ simplex k := by
  refine ⟨fun i ↦ mul_nonneg (inv_pos.mpr hx.2.1).le (hx.1 i), ?_⟩
  simp only [normalize, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hx.2.1.ne'

theorem cone_subset_Icc (k : ℕ) : cone k ⊆ Icc (0 : Fin k → ℝ) 1 := by
  intro x hx
  exact ⟨hx.1, fun i ↦ (Finset.single_le_sum (f := x) (fun j _ ↦ hx.1 j)
    (Finset.mem_univ i)).trans hx.2.2⟩

theorem cone_volume_le_one (k : ℕ) : volume (cone k) ≤ 1 := by
  refine (measure_mono (cone_subset_Icc k)).trans_eq ?_
  simp [Real.volume_Icc_pi]

instance (k : ℕ) : IsFiniteMeasure (coneVolume k) := by
  constructor
  rw [coneVolume_apply MeasurableSet.univ, preimage_univ, univ_inter]
  exact (cone_volume_le_one k).trans_lt ENNReal.one_lt_top

theorem ae_coneVolume_simplex (k : ℕ) : ∀ᵐ x ∂coneVolume k, x ∈ simplex k := by
  have hs : MeasurableSet (simplex k) := by
    have hc : Continuous (fun x : Fin k → ℝ ↦ ∑ i, x i) := by fun_prop
    exact measurableSet_Ici.inter ((measurableSet_singleton (1 : ℝ)).preimage hc.measurable)
  rw [coneVolume, ae_map_iff (p := fun y ↦ y ∈ simplex k) (measurable_normalize k).aemeasurable hs]
  exact (ae_restrict_mem (measurableSet_cone k)).mono fun _ hx ↦ normalize_mem_simplex hx

end PMix.SectionMap
