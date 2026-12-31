module

public import PMix.ConeBall
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Positive sections and normalization of cone volume

A point with positive coordinates in a relatively open section has a
representative halfway along its radial segment. The representative is an
interior point of the cone and the radial map is continuous there. This
gives positive ambient volume without putting Lebesgue measure on a
hyperplane. We then rescale the *ambient* measure to give the section
mass one; there is no restriction to the section in this normalization.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Metric
open scoped Topology ENNReal
namespace PMix.SectionMap

variable {k : ℕ} {x : Fin k → ℝ} {U O s t v : Set (Fin k → ℝ)}

theorem normalize_continuousAt (hx : (∑ i, x i) ≠ 0) :
    ContinuousAt (normalize (k := k)) x := by
  have h : Continuous (fun y : Fin k → ℝ ↦ ∑ i, y i) := by fun_prop
  exact (h.continuousAt.inv₀ hx).smul continuousAt_id

private theorem cone_mem_nhds (hx : ∀ i, 0 < x i)
    (h₀ : 0 < ∑ i, x i) (h₁ : ∑ i, x i < 1) : cone k ∈ 𝓝 x := by
  have hi : ∀ᶠ y in 𝓝 x, ∀ i, 0 < y i := eventually_all.mpr fun i ↦
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hx i))
  have h : Continuous (fun y : Fin k → ℝ ↦ ∑ i, y i) := by fun_prop
  have ht : ∀ᶠ y in 𝓝 x, (∑ i, y i) ∈ Ioo 0 1 :=
    h.continuousAt.eventually (Ioo_mem_nhds h₀ h₁)
  exact (hi.and ht).mono fun y hy ↦ ⟨fun i ↦ (hy.1 i).le, hy.2.1, hy.2.2.le⟩

/-- Only one strictly positive relative interior point is needed. -/
theorem coneVolume_pos_of_mem (ho : IsOpen O) (hU : O ∩ simplex k ⊆ U)
    (hx : x ∈ O ∩ simplex k) (hp : ∀ i, 0 < x i) : 0 < coneVolume k U := by
  let y := (1/2 : ℝ) • x
  have hy : ∑ i, y i = 1/2 := by
    simp only [y, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.2.2, mul_one]
  have h₀ : 0 < ∑ i, y i := hy.symm ▸ (by norm_num : (0:ℝ) < 1/2)
  have h₁ : ∑ i, y i < 1 := hy.symm ▸ (by norm_num : (1/2:ℝ) < 1)
  have hnorm : normalize y = x := by
    rw [normalize,hy]
    exact inv_smul_smul₀ (by norm_num : (1/2:ℝ) ≠ 0) x
  have hcone : cone k ∈ 𝓝 y :=
    cone_mem_nhds (fun i ↦ mul_pos (by norm_num : (0:ℝ) < 1/2) (hp i)) h₀ h₁
  have hopen : normalize ⁻¹' O ∈ 𝓝 y :=
    (normalize_continuousAt h₀.ne').preimage_mem_nhds (ho.mem_nhds (hnorm.symm ▸ hx.1))
  have hs : MeasurableSet (simplex k) := by
    have hc : Continuous (fun z : Fin k → ℝ ↦ ∑ i, z i) := by fun_prop
    exact measurableSet_Ici.inter ((measurableSet_singleton (1 : ℝ)).preimage hc.measurable)
  apply lt_of_lt_of_le _ (measure_mono hU)
  rw [coneVolume_apply (ho.measurableSet.inter hs)]
  exact Measure.measure_pos_of_mem_nhds volume (mem_of_superset (inter_mem hopen hcone)
    fun z hz ↦ ⟨⟨hz.1, normalize_mem_simplex hz.2⟩,hz.2⟩)

theorem coneVolume_pos (ho : IsOpen O) (hu : U = O ∩ simplex k)
    (hne : U.Nonempty) (hp : ∀ x ∈ U, ∀ i, 0 < x i) : 0 < coneVolume k U := by
  obtain ⟨x,hx⟩ := hne
  exact coneVolume_pos_of_mem ho hu.ge (hu ▸ hx) (hp x hx)

def coneNormal (U : Set (Fin k → ℝ)) : Measure (Fin k → ℝ) :=
  (coneVolume k U)⁻¹ • coneVolume k

theorem coneNormal_finite (hU : 0 < coneVolume k U) : IsFiniteMeasure (coneNormal U) := by
  constructor
  rw [coneNormal, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hU.ne').lt_top (measure_lt_top _ _)

theorem coneNormal_real (U s : Set (Fin k → ℝ)) :
    (coneNormal U).real s = ((coneVolume k).real U)⁻¹ * (coneVolume k).real s := by
  rw [coneNormal,measureReal_def,Measure.smul_apply,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  rfl

theorem coneVolume_real_pos (hU : 0 < coneVolume k U) :
    0 < (coneVolume k).real U :=
  ENNReal.toReal_pos hU.ne' (measure_ne_top _ _)

theorem coneNormal_base (hU : 0 < coneVolume k U) : (coneNormal U).real U = 1 := by
  rw [coneNormal_real,inv_mul_cancel₀ (coneVolume_real_pos hU).ne']

theorem coneNormal_pos (hU : 0 < coneVolume k U) (hs : 0 < (coneVolume k).real s) :
    0 < (coneNormal U).real s := by
  rw [coneNormal_real]
  exact mul_pos (inv_pos.mpr (coneVolume_real_pos hU)) hs

theorem coneNormal_lower (hU : 0 < coneVolume k U) {a : ℝ}
    (h : a * (coneVolume k).real U ≤ (coneVolume k).real s) :
    a ≤ (coneNormal U).real s := by
  rw [coneNormal_real, le_inv_mul_iff₀ (coneVolume_real_pos hU),mul_comm]
  exact h

theorem coneNormal_sum_lower (hU : 0 < coneVolume k U) {a : ℝ}
    {ι : Type*} [Fintype ι] {S : ι → Set (Fin k → ℝ)}
    (h : a * (coneVolume k).real U ≤ ∑ i, (coneVolume k).real (S i)) :
    a ≤ ∑ i, (coneNormal U).real (S i) := by
  simp only [coneNormal_real, ← Finset.mul_sum]
  rw [le_inv_mul_iff₀ (coneVolume_real_pos hU),mul_comm]
  exact h

theorem coneNormal_distortion (hU : 0 < coneVolume k U) {D : ℝ}
    (h : (coneVolume k).real t * (coneVolume k).real s ≤
      D * (coneVolume k).real U * (coneVolume k).real v) :
    (coneNormal U).real t * (coneNormal U).real s ≤ D * (coneNormal U).real v := by
  calc
    _ ≤ D * (coneNormal U).real U * (coneNormal U).real v := by
      simp only [coneNormal_real]
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ((coneVolume k).real U)⁻¹)]
    _ = _ := by rw [coneNormal_base hU,mul_one]

def coneNormalCost (U : Set (Fin k → ℝ)) : ℝ :=
  ((coneVolume k).real U)⁻¹ * (2 * 4 ^ k)

theorem coneNormalCost_pos (hU : 0 < coneVolume k U) : 0 < coneNormalCost U :=
  mul_pos (inv_pos.mpr (coneVolume_real_pos hU)) (by positivity)

theorem coneNormal_hvol (hU : 0 < coneVolume k U) (hk : 1 ≤ k)
    (x : Fin k → ℝ) (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) :
    coneNormal U (ball x r) ≤ ENNReal.ofReal (coneNormalCost U * r ^ ((k : ℝ) - 1)) := by
  rw [coneNormal,Measure.smul_apply,smul_eq_mul]
  refine (mul_le_mul_right (coneVolume_hvol hk x r hr hr₁) _).trans_eq ?_
  rw [coneNormalCost,mul_assoc ((coneVolume k).real U)⁻¹,
    ENNReal.ofReal_mul (inv_pos.mpr (coneVolume_real_pos hU)).le,
    measureReal_def,← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hU.ne')]

end PMix.SectionMap
