module

public import PMix.OffsetTerminal

/-! # Vertical overlap and the omitted-height error -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
namespace PMix.Offset

def window (h B : ℝ) := Ioo 0 h ∩ Ioo (-B) (h-B)

variable {h B D q : ℝ} {f : ℝ → ℝ}

theorem window_mem {z : ℝ} :
    z ∈ window h B ↔ z ∈ Ioo 0 h ∧ z + B ∈ Ioo 0 h := by
  simp only [window, mem_inter_iff, mem_Ioo]
  constructor <;> rintro ⟨ha,hb,hc⟩ <;> exact ⟨ha, by linarith only [hb], by linarith only [hc]⟩

theorem window_measurable (h B : ℝ) : MeasurableSet (window h B) :=
  measurableSet_Ioo.inter measurableSet_Ioo

theorem window_subset (h B : ℝ) : window h B ⊆ Ioo 0 h := inter_subset_left

theorem window_length (hb : |B| ≤ h) :
    volume.real (window h B) = h - |B| := by
  by_cases hpos : 0 ≤ B
  · have he : window h B = Ioo 0 (h-B) := by
      ext z
      simp only [window_mem,mem_Ioo]
      constructor
      · rintro ⟨⟨h₁,_⟩,_,h₂⟩
        exact ⟨h₁,by linarith⟩
      rintro ⟨h₁,h₂⟩
      exact ⟨⟨h₁,by linarith⟩,by linarith,by linarith⟩
    rw [he,Real.volume_real_Ioo_of_le (by linarith [le_abs_self B]),sub_zero,abs_of_nonneg hpos]
  have he : window h B = Ioo (-B) h := by
    ext z
    simp only [window_mem,mem_Ioo]
    constructor
    · rintro ⟨⟨_,h₁⟩,h₂,_⟩
      exact ⟨by linarith,h₁⟩
    rintro ⟨h₁,h₂⟩
    exact ⟨⟨by linarith,h₂⟩,by linarith,by linarith⟩
  rw [he,Real.volume_real_Ioo_of_le ((neg_le_abs B).trans hb), abs_of_neg (lt_of_not_ge hpos)]

theorem window_loss (hb : |B| ≤ h)
    (hf : IntegrableOn f (Ioo 0 h)) (hD : ∀ z ∈ Ioo 0 h, f z ≤ D) :
    ∫ z in Ioo 0 h, f z ≤ (∫ z in window h B, f z) + D * |B| := by
  let R := Ioo 0 h \ window h B
  have hr : MeasurableSet R := measurableSet_Ioo.diff (window_measurable h B)
  have htop : volume (Ioo (0:ℝ) h) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hfin : volume R ≠ ⊤ := measure_ne_top_of_subset
    (show R ⊆ Ioo 0 h from sdiff_subset) htop
  have hl : volume.real R = |B| := by
    unfold R
    rw [measureReal_sdiff (window_subset h B) (window_measurable h B) htop,window_length hb,
      Real.volume_real_Ioo_of_le ((abs_nonneg B).trans hb)]
    ring
  have hu := setIntegral_mono_on (hf.mono_set (show R ⊆ Ioo 0 h from sdiff_subset))
    (integrableOn_const (C := D) hfin) hr (fun z hz ↦ hD z hz.1)
  rw [setIntegral_const, smul_eq_mul, hl] at hu
  unfold R at hu
  rw [setIntegral_sdiff (window_measurable h B) hf (window_subset h B)] at hu
  linarith only [hu]

end PMix.Offset
