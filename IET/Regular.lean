module
public import IET.Cover

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal Interval

namespace IET
variable {μ : Measure ℝ} {T : ℝ → ℝ} {a b x y : ℝ}

def Regular (a b : ℝ) (T : ℝ → ℝ) (x : ℝ) : Prop :=
  x ∈ Ioo a b ∧ ∃ d : ℝ, ∀ᶠ y in 𝓝 x, T y = y + d

theorem IntervalModel.ae_volume (h : IntervalModel a b μ T) {p : ℝ → Prop}
    (hp : ∀ᵐ z ∂μ, p z) : ∀ᵐ z ∂volume, z ∈ Ioo a b → p z := by
  obtain ⟨c, he⟩ := h.length
  have hc : c ≠ 0 := by
    have := h.prob
    intro hz
    rw [hz, zero_smul] at he
    exact (NeZero.ne μ) he
  apply (ae_restrict_iff' measurableSet_Ioo).mp
  rw [he, ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hp
  exact ae_iff.mpr (hp.resolve_left hc)

theorem IntervalModel.injective_regular (h : IntervalModel a b μ T) :
    InjOn T {z | Regular a b T z} := by
  rintro x ⟨hx, dx, hdx⟩ y ⟨hy, dy, hdy⟩ he
  obtain ⟨R, _, hr⟩ := h.inverse
  have hr' : ∀ᵐ z ∂volume, z ∈ Ioo a b → R (T z) = z := h.ae_volume hr
  have hs := (measurePreserving_add_right volume (y-x)).quasiMeasurePreserving.ae hr'
  have hl : ∀ᶠ z in 𝓝 x, z ∈ Ioo a b ∧ z+(y-x) ∈ Ioo a b ∧ T z = T (z+(y-x)) := by
    have hh : Tendsto (fun z => z+(y-x)) (𝓝 x) (𝓝 y) := by
      simpa using (continuousAt_id (x := x)).add_const (y-x) |>.tendsto
    have he' := hdx.self_of_nhds
    have he'' := hdy.self_of_nhds
    filter_upwards [Ioo_mem_nhds hx.1 hx.2, hh (Ioo_mem_nhds hy.1 hy.2),
      hdx, hh.eventually hdy] with z hz hw h₁ h₂
    exact ⟨hz, hw, by linarith⟩
  have hn := (volume.measure_pos_of_mem_nhds hl).ne'
  contrapose! hn
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hr', hs] with z h₁ h₂
  rintro ⟨hz, hw, eq⟩
  have hz' := h₁ hz
  have hw' : R (T (z+(y-x))) = z+(y-x) := h₂ hw
  rw [eq, hw'] at hz'
  exact hn (by linarith)

theorem Regular.const {s : Set ℝ} (hs : IsPreconnected s)
    (h : ∀ z ∈ s, Regular a b T z) (hx : x ∈ s) (hy : y ∈ s) :
    T x - x = T y - y := by
  apply hs.induction₂ (fun u v => T u - u = T v - v) _
    (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm) hx hy
  intro u hu
  obtain ⟨d, hd⟩ := (h u hu).2
  have he := hd.self_of_nhds
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds] with v hv using by linarith

theorem Ordinary.regular_ae (h : Ordinary a b T) {ν : Measure ℝ} [NullSingletonClass ν]
    (hν : ∀ᵐ z ∂ν, z ∈ Ioo a b) : ∀ᵐ z ∂ν, Regular a b T z := by
  obtain ⟨F, hf, ht⟩ := h
  filter_upwards [hν, measure_eq_zero_iff_ae_notMem.mp (hf.measure_zero ν)] with z hz he
    using ⟨hz, ht z hz he⟩

theorem IntervalModel.diff_mass (h : IntervalModel a b μ T)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (ht : MeasurePreserving T ν ν) (hr : ∀ᵐ z ∂ν, Regular a b T z)
    (hxy : x ≤ y) (hs : ∀ z ∈ Icc x y, Regular a b T z) :
    ν.real (Iic (T y)) - ν.real (Iic (T x)) = ν.real (Iic y) - ν.real (Iic x) := by
  have hshift (z : ℝ) (hz : z ∈ Icc x y) :=
    Regular.const isPreconnected_Icc hs hz (left_mem_Icc.mpr hxy)
  have hy := hshift y (right_mem_Icc.mpr hxy)
  have hle : T x ≤ T y := by linarith
  have hi : T ⁻¹' Ioc (T x) (T y) =ᵐ[ν] Ioc x y := by
    filter_upwards [hr] with z hz
    apply propext
    constructor
    · rintro ⟨hxz, hzy⟩
      let w := T z - T x + x
      have hw : w ∈ Ioc x y := by unfold w; constructor <;> linarith
      have he := hshift w (Ioc_subset_Icc_self hw)
      have ew : z = w := h.injective_regular hz (hs w (Ioc_subset_Icc_self hw)) (by
        unfold w at *; linarith)
      exact ew.symm ▸ hw
    · intro hu
      have he := hshift z (Ioc_subset_Icc_self hu)
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr hle) measurableSet_Iic,
    ← measureReal_sdiff (Iic_subset_Iic.mpr hxy) measurableSet_Iic,
    Iic_sdiff_Iic, Iic_sdiff_Iic, measureReal_def, measureReal_def,
    ← ht.measure_preimage measurableSet_Ioc.nullMeasurableSet, measure_congr hi]

end IET
