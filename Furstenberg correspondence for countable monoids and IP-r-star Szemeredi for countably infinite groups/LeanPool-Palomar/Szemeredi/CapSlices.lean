module

public import Szemeredi.CapBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Szemeredi.Correspondence

/-! # Area of a spherical belt by horizontal sections of a solid cone

At height z the cone for normalized heights in (0,c] cuts out an annulus.
Its planar area is the area of the upper half-ball section at height z/c.
This computes the probability without requiring a formula for the area
of a disk or the volume of a ball.
-/
@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped Pointwise ENNReal
namespace Szemeredi.Cap

theorem planeHaar : IsAddHaarMeasure (volume : Measure Plane) := by
  rw [volume_eq_prod]
  infer_instance

attribute [local instance] planeHaar

theorem vecHaar : IsAddHaarMeasure (volume : Measure Vec) := by
  rw [volume_eq_prod]
  infer_instance

attribute [local instance] vecHaar

def solid : Set Vec := {p | sqN p < 1}
def upper : Set Vec := {p | 0 < p.1 ∧ sqN p < 1}
def belt (c : ℝ) : Set Vec := {p | p ∈ upper ∧ p.1 ≤ c * rad p}

theorem solid_open : IsOpen solid := isOpen_lt sqN_cont continuous_const

theorem solid_pos : 0 < volume solid :=
  solid_open.measure_pos volume ⟨0,by norm_num [solid,sqN]⟩

theorem solid_finite : volume solid ≠ ∞ := by
  have h : solid ⊆ Set.Icc ((-1,-1,-1) : Vec) (1,1,1) := fun _ hp => box (le_of_lt hp)
  exact (measure_mono h).trans_lt isCompact_Icc.measure_lt_top |>.ne

theorem upper_meas : MeasurableSet upper :=
  (isOpen_lt continuous_const continuous_fst).measurableSet.inter solid_open.measurableSet

theorem upper_sub : upper ⊆ solid := fun _ h => h.2

theorem belt_meas (c : ℝ) : MeasurableSet (belt c) :=
  upper_meas.inter (isClosed_le continuous_fst (continuous_const.mul rad_cont)).measurableSet

theorem belt_sub (c : ℝ) : belt c ⊆ upper := fun _ h => h.1

theorem finite_sub {U : Set Vec} (h : U ⊆ solid) : volume U ≠ ∞ :=
  ne_top_of_le_ne_top solid_finite (measure_mono h)

/-- Disk indexed by squared radius. -/
def disk (r : ℝ) : Set Plane := {p | p.1^2 + p.2^2 < r}

theorem disk_meas (r : ℝ) : MeasurableSet (disk r) :=
  (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet

theorem disk_mono {r s : ℝ} (h : r ≤ s) : disk r ⊆ disk s := fun _ hr => lt_of_lt_of_le hr h

theorem disk_empty {r : ℝ} (h : r ≤ 0) : disk r = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  change p.1^2 + p.2^2 < r at hp
  nlinarith [sq_nonneg p.1,sq_nonneg p.2]

theorem disk_finite {r : ℝ} (h : r ≤ 1) : volume (disk r) ≠ ∞ := by
  have hs : disk r ⊆ Icc ((-1,-1) : Plane) (1,1) := by
    intro p hp
    change p.1^2 + p.2^2 < r at hp
    have hu := bounds (z := p.1) (by nlinarith [sq_nonneg p.2])
    have hv := bounds (z := p.2) (by nlinarith [sq_nonneg p.1])
    exact ⟨⟨hu.1,hv.1⟩,⟨hu.2,hv.2⟩⟩
  exact ((measure_mono hs).trans_lt isCompact_Icc.measure_lt_top).ne

theorem disk_volume {r : ℝ} (hr : 0 ≤ r) :
    volume.real (disk r) = r * volume.real (disk 1) := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,disk_empty le_rfl,measureReal_empty,zero_mul]
  have hs : Real.sqrt r • disk 1 = disk r := by
    ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (Real.sqrt_pos.mpr h).ne']
    change ((Real.sqrt r)⁻¹ * p.1)^2 + ((Real.sqrt r)⁻¹ * p.2)^2 < 1 ↔
      p.1^2 + p.2^2 < r
    rw [mul_pow,mul_pow,← mul_add,inv_pow,Real.sq_sqrt hr,inv_mul_lt_iff₀ h,mul_one]
  rw [← hs,measureReal_def,addHaar_smul_of_nonneg _ (Real.sqrt_nonneg _)]
  rw [show Module.finrank ℝ Plane = 2 by
    rw [Module.finrank_prod,Module.finrank_self],Real.sq_sqrt hr,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hr]
  rfl

def sectionAt (A : Set Vec) (z : ℝ) : Set Plane := Prod.mk z ⁻¹' A

theorem upper_section {z : ℝ} (hz : 0 < z) :
    sectionAt upper z = disk (1-z^2) := by
  ext p
  change (0 < z ∧ p.1^2 + p.2^2 + z^2 < 1) ↔ p.1^2 + p.2^2 < 1-z^2
  rw [lt_sub_iff_add_lt,and_iff_right hz]

theorem upper_empty {z : ℝ} (hz : z ≤ 0) : sectionAt upper z = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => (not_lt.mpr hz) h.1

theorem belt_section {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    sectionAt (belt c) z = disk (1-z^2) \ disk ((z/c)^2-z^2) := by
  ext p
  change ((0 < z ∧ p.1^2 + p.2^2 + z^2 < 1) ∧ z ≤ c*rad (z,p)) ↔
    (p.1^2+p.2^2 < 1-z^2 ∧ ¬ p.1^2+p.2^2 < (z/c)^2-z^2)
  rw [and_iff_right hz, ← div_le_iff₀' hc,
    ← sq_le_sq₀ (div_nonneg hz.le hc.le) (show 0 ≤ rad (z,p) from Real.sqrt_nonneg _),
    rad_sq,lt_sub_iff_add_lt,lt_sub_iff_add_lt,not_lt]
  rfl

theorem belt_slice_volume {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (z : ℝ) :
    volume (sectionAt (belt c) z) = volume (sectionAt upper (c⁻¹ • z)) := by
  rw [smul_eq_mul,← div_eq_inv_mul]
  rcases le_or_gt z 0 with hz|hz
  · have he : sectionAt (belt c) z = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => not_lt.mpr hz h.1.1
    rw [he,upper_empty (div_nonpos_of_nonpos_of_nonneg hz hc.le)]
  have hq : 0 < z / c := div_pos hz hc
  rw [belt_section hc hz,upper_section hq]
  have hle : z ≤ z/c := (le_div_iff₀ hc).mpr (mul_le_of_le_one_right hz.le hc')
  have hs : 0 ≤ (z/c)^2 - z^2 := sub_nonneg.mpr (pow_le_pow_left₀ hz.le hle _)
  rcases le_or_gt ((z/c)^2) 1 with h|h
  · have ha : 0 ≤ 1-z^2 := by linarith
    have hb : (z/c)^2-z^2 ≤ 1-z^2 := by linarith
    have ht : 1-z^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
    have htf := ne_top_of_le_ne_top (disk_finite ht) (measure_mono
      (sdiff_subset : disk (1-z^2) \ disk ((z/c)^2-z^2) ⊆ _))
    apply (ENNReal.toReal_eq_toReal_iff' htf (disk_finite (sub_le_self _ (sq_nonneg _)))).mp
    rw [← measureReal_def,← measureReal_def,measureReal_sdiff (disk_mono hb)
      (disk_meas _) (disk_finite ht),disk_volume ha,disk_volume hs,
      disk_volume (sub_nonneg.mpr h)]
    ring
  · rw [disk_empty (show 1 - (z/c)^2 ≤ 0 by linarith)]
    apply congrArg (fun A : Set Plane => volume A)
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    exact hp.2 (disk_mono (by linarith) hp.1)

theorem belt_volume {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    volume.real (belt c) = c * volume.real upper := by
  have hm : Measurable (fun z : ℝ => volume (sectionAt upper z)) :=
    measurable_measure_prodMk_left upper_meas
  have hs : Measurable (fun z : ℝ => c⁻¹ • z) := by fun_prop
  have he : volume (belt c) = ENNReal.ofReal c * volume upper := by
    rw [volume_eq_prod ℝ Plane,Measure.prod_apply (belt_meas c),Measure.prod_apply upper_meas]
    change (∫⁻ z, volume (sectionAt (belt c) z)) =
      ENNReal.ofReal c * ∫⁻ z, volume (sectionAt upper z)
    simp_rw [belt_slice_volume hc hc']
    rw [← lintegral_map hm hs,Measure.map_addHaar_smul _ (inv_ne_zero hc.ne'),
      Module.finrank_self,pow_one,inv_inv,abs_of_pos hc,lintegral_smul_measure]
    rfl
  rw [measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]
  rfl

end Szemeredi.Cap
