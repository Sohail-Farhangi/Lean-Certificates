module
public import IET.Cdf
public import IET.Regular

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal Interval
namespace IET.Compress
noncomputable section

variable {μ ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {T : ℝ → ℝ} {a b : ℝ}

def exchange (a b : ℝ) (ν : Measure ℝ) (T : ℝ → ℝ) := mass ν ∘ T ∘ quant a b ν

variable (h : IntervalModel a b μ T) (hν : ∀ᵐ z ∂ν, z ∈ Ioo a b)
    (ht : MeasurePreserving T ν ν)
include h hν ht

theorem exchange_pres : MeasurePreserving (exchange a b ν T) uniform uniform :=
  (mass_pres h.lt hν).comp (ht.comp (quant_pres h.lt hν))

theorem quant_factor :
    quant a b ν ∘ exchange a b ν T =ᵐ[uniform] T ∘ quant a b ν :=
  (ht.comp (quant_pres h.lt hν)).quasiMeasurePreserving.ae_eq_comp (quant_mass h.lt hν)

theorem exchange_model (hac : ν ≪ μ) : IntervalModel 0 1 uniform (exchange a b ν T) := by
  refine ⟨zero_lt_one, ⟨1, by rw [one_smul]⟩, uniform_prob, exchange_pres h hν ht, ?_⟩
  obtain ⟨R, hr, he⟩ := h.inverse
  have hc := quant_pres h.lt hν
  refine ⟨exchange a b ν R, mass_cont.measurable.comp (hr.comp hc.measurable), ?_⟩
  filter_upwards [quant_factor h hν ht, hc.quasiMeasurePreserving.ae
    (hac.ae_le he), uniform_mem] with x hx he' hu
  change mass ν (R (quant a b ν (exchange a b ν T x))) = x
  change R (T (quant a b ν x)) = quant a b ν x at he'
  rw [show quant a b ν (exchange a b ν T x) = T (quant a b ν x) from hx, he',
    mass_quant h.lt hν (Ioo_subset_Icc_self hu)]

theorem exchange_ordinary (ho : Ordinary a b T) : Ordinary 0 1 (exchange a b ν T) := by
  have hr := ho.regular_ae hν
  obtain ⟨F, hF, hcut⟩ := ho
  refine ⟨mass ν '' F, hF.image _, ?_⟩
  intro x hx hxe
  refine ⟨exchange a b ν T x - x, ?_⟩
  have hn : ∀ᶠ y in 𝓝 x, ∀ c ∈ F, (x < mass ν c ∧ y < mass ν c) ∨
      (mass ν c < x ∧ mass ν c < y) := by
    apply (eventually_all_finite hF).mpr
    intro c hc
    rcases lt_or_gt_of_ne (show x ≠ mass ν c from fun e => hxe ⟨c, hc, e.symm⟩) with h₁|h₂
    · filter_upwards [gt_mem_nhds h₁] with y hy using Or.inl ⟨h₁, hy⟩
    · filter_upwards [lt_mem_nhds h₂] with y hy using Or.inr ⟨h₂, hy⟩
  filter_upwards [Ioo_mem_nhds hx.1 hx.2, hn] with y hy he
  let q := quant a b ν
  have eqx : mass ν (q x) = x := mass_quant h.lt hν (Ioo_subset_Icc_self hx)
  have eqy : mass ν (q y) = y := mass_quant h.lt hν (Ioo_subset_Icc_self hy)
  have hs : ∀ z ∈ [[q x, q y]], Regular a b T z := by
    intro z hz
    have hp : min x y ≤ mass ν z ∧ mass ν z ≤ max x y := by
      rw [← eqx, ← eqy, ← mass_mono.map_min, ← mass_mono.map_max]
      exact ⟨mass_mono hz.1, mass_mono hz.2⟩
    have hm : z ∈ Ioo a b := by
      have hd := ends hν
      exact ⟨mass_mono.reflect_lt (by rw [hd.1]; exact (lt_min hx.1 hy.1).trans_le hp.1),
        mass_mono.reflect_lt (by rw [hd.2]; exact hp.2.trans_lt (max_lt hx.2 hy.2))⟩
    refine ⟨hm, hcut z hm fun hz' => ?_⟩
    rcases he z hz' with he'|he'
    · exact (max_lt he'.1 he'.2).not_ge hp.2
    · exact (lt_min he'.1 he'.2).not_ge hp.1
  change mass ν (T (q y)) = y + (mass ν (T (q x)) - x)
  rcases le_total (q x) (q y) with hxy | hyx
  · rw [uIcc_of_le hxy] at hs
    have he' := h.diff_mass ht hr hxy hs
    unfold mass at *
    linarith
  · rw [uIcc_of_ge hyx] at hs
    have he' := h.diff_mass ht hr hyx hs
    unfold mass at *
    linarith

end
end IET.Compress
