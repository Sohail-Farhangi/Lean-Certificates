module

public import PMix.OffsetPieces

/-! # The Jacobian of a single retained occurrence -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace PMix.Offset

variable {S a r h b w : ℝ}

/-- Local vertical coordinate in the occurrence starting at prefix a. -/
def localHeight (S a u : ℝ) := S * u - a

theorem measurable_localHeight (S a : ℝ) : Measurable (localHeight S a) :=
  (measurable_const.mul measurable_id).sub measurable_const

theorem localHeight_interval (hs : 0 < S) (ha : 0 ≤ a) (he : a + h ≤ S * r)
    {u : ℝ} (hz : localHeight S a u ∈ Ioo 0 h) : u ∈ Ioo 0 r := by
  obtain ⟨hl,hu⟩ := hz
  unfold localHeight at hl hu
  constructor
  · apply (mul_lt_mul_iff_right₀ hs).mp
    linarith only [hl,ha]
  · apply (mul_lt_mul_iff_right₀ hs).mp
    linarith only [hu,he]

theorem localHeight_window (hs : 0 < S) (ha : 0 ≤ a) (he : a + h ≤ S * r) :
    localHeight S a ⁻¹' window h (S*b) ⊆ window r b := by
  intro u hu
  obtain ⟨h₁,h₂⟩ := window_mem.mp hu
  rw [window_mem]
  refine ⟨localHeight_interval hs ha he h₁, localHeight_interval hs ha he ?_⟩
  rwa [show localHeight S a (u+b) = localHeight S a u + S*b by unfold localHeight; ring]

theorem localHeight_preimage (hs : 0 < S) (a : ℝ) (Z : Set ℝ) :
    volume (localHeight S a ⁻¹' Z) = ENNReal.ofReal S⁻¹ * volume Z := by
  have he : localHeight S a = (· + (-a)) ∘ (S * ·) := funext fun _ ↦ sub_eq_add_neg _ _
  rw [he, preimage_comp, Real.volume_preimage_mul_left hs.ne', abs_of_pos (inv_pos.mpr hs),
    measure_preimage_add_right]

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {u : X → ℝ}

theorem localHeight_push (hs : 0 < S) (ha : 0 ≤ a) (he : a + h ≤ S * r)
    (hu : Measurable u) (hw : 0 ≤ w)
    (hmap : ν.map u = ENNReal.ofReal w • volume.restrict (window r b)) :
    (ν.restrict ((localHeight S a ∘ u) ⁻¹' window h (S*b))).map (localHeight S a ∘ u) =
      ENNReal.ofReal (w/S) • volume.restrict (window h (S*b)) := by
  have hf := measurable_localHeight S a
  have ht := window_measurable h (S*b)
  rw [← Measure.restrict_map (hf.comp hu) ht, ← Measure.map_map hf hu, hmap]
  ext Z hZ
  rw [Measure.restrict_apply hZ,Measure.map_apply hf (hZ.inter ht),Measure.smul_apply,
    smul_eq_mul,Measure.restrict_apply ((hZ.inter ht).preimage hf),
    inter_eq_self_of_subset_left ((preimage_mono inter_subset_right).trans
      (localHeight_window hs ha he)),localHeight_preimage hs,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hZ,← mul_assoc,← ENNReal.ofReal_mul hw,div_eq_mul_inv]

end PMix.Offset
