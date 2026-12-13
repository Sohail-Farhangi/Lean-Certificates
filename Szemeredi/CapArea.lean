module

public import Szemeredi.CapCone

/-! # The normalized area of an open cap and of its closure -/
@[expose] public section
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace Szemeredi.Cap

theorem belt_formula {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    volume.real (belt c) = c * volume.real upper := by
  rcases hc.eq_or_lt with h|h
  · have hz : belt 0 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro p hp
      have hle := hp.2
      rw [zero_mul] at hle
      exact hp.1.1.not_ge hle
    rw [← h,hz,measureReal_empty,zero_mul]
  exact belt_volume h hc'

theorem area_nonneg {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    sigma.real (cap c) = (1-c)/2 := by
  have he : dir ⁻¹' cap c ∩ solid =ᵐ[volume] upper \ belt c := by
    filter_upwards [rad_positive] with p hp
    apply propext
    change (c < height (dir p) ∧ sqN p < 1) ↔
      ((0 < p.1 ∧ sqN p < 1) ∧ ¬ (p ∈ upper ∧ p.1 ≤ c * rad p))
    rw [dir_height hp,lt_div_iff₀ hp]
    exact ⟨fun h => ⟨⟨(mul_nonneg hc hp.le).trans_lt h.1,h.2⟩,fun hd => h.1.not_ge hd.2⟩,
      fun h => ⟨lt_of_not_ge (fun hd => h.2 ⟨h.1,hd⟩),h.1.2⟩⟩
  have hme := (cap_open c).measurableSet
  rw [sigma,measureReal_def,Measure.map_apply dir_meas hme,← measureReal_def,
    ballLaw,measureReal_ennreal_smul_apply,measureReal_restrict_apply (hme.preimage dir_meas),
    measureReal_congr he,measureReal_sdiff (belt_sub _) (belt_meas _) (finite_sub upper_sub),
    belt_formula hc hc',ENNReal.toReal_inv,← measureReal_def]
  have hn : volume.real solid ≠ 0 :=
    (measureReal_ne_zero_iff solid_finite).mpr solid_pos.ne'
  field_simp
  rw [upper_half]
  ring

theorem area_closed_pos {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    sigma.real {p | c ≤ height p} = (1-c)/2 := by
  apply le_antisymm
  · by_contra! h
    have hs : max 0 (1-2*sigma.real {p | c ≤ height p}) < c :=
      max_lt hc (by linarith)
    obtain ⟨b,hb,hb'⟩ := exists_between hs
    have hm : {p | c ≤ height p} ⊆ cap b := fun _ hp => hb'.trans_le hp
    have hu := measureReal_mono (μ := sigma) hm
    rw [area_nonneg (max_lt_iff.mp hb).1.le (hb'.le.trans hc')] at hu
    linarith [(max_lt_iff.mp hb).2]
  · rw [← area_nonneg hc.le hc']
    exact measureReal_mono (μ := sigma) (show cap c ⊆ {p | c ≤ height p} from
      fun p h => le_of_lt (show c < height p from h))

theorem cap_area {c : ℝ} (hc : -1 < c) (hc' : c < 1) :
    sigma.real (cap c) = (1-c)/2 := by
  rcases le_or_gt 0 c with h|h
  · exact area_nonneg h hc'.le
  have he : turn 0 Real.pi ⁻¹' (cap c)ᶜ = {p | -c ≤ height p} := by
    ext p
    change (¬ c < (spin 0 Real.pi p.val).1) ↔ -c ≤ p.val.1
    simp [spin]
    constructor <;> intro h <;> linarith
  have hm := (turn_preserved 0 Real.pi).measureReal_preimage
    (cap_open c).measurableSet.compl.nullMeasurableSet
  rw [he,area_closed_pos (neg_pos.mpr h) (by linarith),
    probReal_compl_eq_one_sub (cap_open c).measurableSet] at hm
  linarith

end Szemeredi.Cap
