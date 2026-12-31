module

public import PCoeff.ShiftMass

/-! # Replacing a union of shrinking tubes by one correlation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shift
open Finset
variable {T : ℝ → ℝ} {q : ℕ → ℕ} {δ : ℕ → ℝ} {α : ℝ} {A B : Set ℝ} {N : ℕ}


theorem mass_le_corr (hT : MeasurePreserving T μ μ) (q : ℕ → ℕ) (N : ℕ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hA : MeasurableSet A) {e : ℝ} (he : 0 < e) :
    ∀ᶠ j in atTop, mass N T q δ A j < corr T A (target T N A) (q j) + e := by
  let d := e / ((N:ℝ)+2)
  have hd : 0 < d := by unfold d; positivity
  have he' := (ENNReal.ofReal_pos.mpr hd).ne'
  obtain ⟨K, hKA, hK, hsmall⟩ := hA.exists_isCompact_sdiff_lt (measure_ne_top μ _) he'
  obtain ⟨U, hAU, hU, _, htiny⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top μ _) he'
  obtain ⟨r, hr, hrU⟩ := hK.exists_thickening_subset_open hU (hKA.trans hAU)
  have err {D : Set ℝ} (h : μ D < ENNReal.ofReal d) : μ.real D < d := by
    have h' := (ENNReal.toReal_lt_toReal (measure_ne_top μ D) ENNReal.ofReal_ne_top).mpr h
    rwa [ENNReal.toReal_ofReal hd.le] at h'
  filter_upwards [hδ.eventually (gt_mem_nhds hr)] with j hj
  have hi : A ∩ tube T N (q j) (δ j) ⊆
      (A ∩ T^[q j] ⁻¹' target T N A) ∪ ((A \ K) ∪ T^[q j] ⁻¹' target T N (U \ A)) := by
    rintro x ⟨hx, hnear⟩
    obtain ⟨b,hb,hy⟩ := Set.mem_iUnion₂.mp hnear
    have hd' : dist (T^[q j+b] x) x < r := lt_of_le_of_lt hy hj
    rw [add_comm,Function.iterate_add_apply] at hd'
    by_cases hz : T^[b] (T^[q j] x) ∈ A
    · exact .inl ⟨hx, Set.mem_iUnion₂.mpr ⟨b,hb,hz⟩⟩
    by_cases hKx : x ∈ K
    · exact .inr (.inr (Set.mem_iUnion₂.mpr
        ⟨b,hb,hrU (Metric.mem_thickening_iff.mpr ⟨x,hKx,hd'⟩),hz⟩))
    exact .inr (.inl ⟨hx, hKx⟩)
  have hb := (measureReal_mono (μ := μ) hi).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [(hT.iterate (q j)).measureReal_preimage
    (target_meas hT.measurable N (hU.measurableSet.diff hA)).nullMeasurableSet] at hb
  have hb' := (target_bound hT N (hU.measurableSet.diff hA)).trans
    (mul_le_mul_of_nonneg_left (err htiny).le (Nat.cast_nonneg _))
  have heq : d * ((N:ℝ)+2) = e := div_mul_cancel₀ e (by positivity)
  exact hb.trans_lt (add_lt_add_right (by linarith only [err hsmall,hb',hd,heq]) _)

end Shift

end PMix.Fixed
