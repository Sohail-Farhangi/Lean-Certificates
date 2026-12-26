module
public import IET.OneLetterMeasure
public import IET.Koopman

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace
namespace IET
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- The forward orbit of almost every point sees a nonzero value. -/
def Seen (T : X → X) (f : Lp ℂ 2 μ) := ∀ᵐ x ∂μ, ∃ i : ℕ, f (T^[i] x) ≠ 0

structure Live (hT : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ) : Prop where
  decay : Tendsto (fun n : ℕ => ⟪f, (pull hT ^ n) f⟫_ℂ) atTop (𝓝 0)
  seen : Seen T f

theorem Live.lift {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {S : Y → Y}
    {π : Y → X} {hT : MeasurePreserving T μ μ} {f : Lp ℂ 2 μ}
    (h : Live hT f) (hS : MeasurePreserving S ν ν)
    (hπ : MeasurePreserving π ν μ) (hc : π ∘ S =ᵐ[ν] T ∘ π) : Live hS (pull hπ f) := by
  constructor
  · simpa only [factor_correlations hT hS hπ hc] using h.decay
  have he (i : ℕ) : ((pull hπ f : Lp ℂ 2 ν) : Y → ℂ) ∘ S^[i] =ᵐ[ν] (f ∘ T^[i]) ∘ π := by
    refine (OneLetter.iterates_ae hS i (pull hπ f)).symm.trans ?_
    rw [show Lp.compMeasurePreservingₗᵢ ℂ S hS = pull hS from rfl, pull_pow hT hS hπ hc]
    exact (Lp.coeFn_compMeasurePreserving _ hπ).trans
      (hπ.quasiMeasurePreserving.ae_eq_comp (OneLetter.iterates_ae hT i f))
  filter_upwards [hπ.quasiMeasurePreserving.ae h.seen, ae_all_iff.mpr he] with y hy he'
  obtain ⟨i, hi⟩ := hy
  exact ⟨i, (he' i).trans_ne hi⟩

theorem live_restrict [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (f : Lp ℂ 2 μ) (hne : f ≠ 0)
    (hd : Tendsto (fun n : ℕ => ⟪f, (pull hT ^ n) f⟫_ℂ) atTop (𝓝 0)) :
    ∃ ν : Measure X, ν ≪ μ ∧ IsProbabilityMeasure ν ∧
      ∃ (ht : MeasurePreserving T ν ν) (g : Lp ℂ 2 ν), Live ht g := by
  let E := ⋃ i : ℕ, Function.support (f ∘ T^[i])
  have hm : MeasurableSet E := MeasurableSet.iUnion fun i => measurableSet_support
    ((Lp.stronglyMeasurable f).measurable.comp (hT.measurable.iterate i))
  have hz (x : X) (hx : x ∉ E) : f x = 0 := by
    by_contra h
    exact hx (mem_iUnion.mpr ⟨0, h⟩)
  have hp : μ E ≠ 0 := by
    intro h
    apply hne
    apply Lp.ext
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h, Lp.coeFn_zero ℂ 2 μ] with x hx he
    rw [hz x hx, he, Pi.zero_apply]
  have he : T ⁻¹' E =ᵐ[μ] E := by
    refine ae_eq_of_subset_of_measure_ge ?_ (hT.measure_preimage hm.nullMeasurableSet).ge
      (hm.preimage hT.measurable).nullMeasurableSet (measure_ne_top μ _)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show T x ∈ E from hx)
    exact mem_iUnion.mpr ⟨i+1, hi⟩
  let c := (μ E)⁻¹
  let ν := c • μ.restrict E
  have hac : ν ≪ μ := by
    intro s hs
    have he' : μ.restrict E s = 0 := (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hs
    simp [ν, Measure.smul_apply, he']
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = c • μ.restrict E from rfl, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel hp (measure_ne_top _ _)
  have ht : MeasurePreserving T ν ν := by
    have he' := hT.restrict_preimage hm
    rw [Measure.restrict_congr_set he] at he'
    exact he'.smul_measure c
  have hg : MemLp f 2 ν := ((Lp.memLp f).restrict E).smul_measure (ENNReal.inv_ne_top.mpr hp)
  let g := hg.toLp f
  have hf : g =ᵐ[ν] f := hg.coeFn_toLp
  refine ⟨ν, hac, hprob, ht, g, ?_, ?_⟩
  · have hh (n : ℕ) : ⟪g, (pull ht ^ n) g⟫_ℂ = c.toReal • ⟪f, (pull hT ^ n) f⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      calc
        _ = ∫ x, ⟪f x, ((pull hT ^ n) f) x⟫_ℂ ∂ν := by
          apply integral_congr_ae
          have he'' : (pull ht ^ n) g =ᵐ[ν] (pull hT ^ n) f :=
            (OneLetter.iterates_ae ht n g).trans
              (((ht.iterate n).quasiMeasurePreserving.ae_eq_comp hf).trans
                (hac.ae_le (OneLetter.iterates_ae hT n f).symm))
          filter_upwards [hf, he''] with x hx hy using by rw [hx, hy]
        _ = _ := by
          rw [show ν = c • μ.restrict E from rfl, integral_smul_measure,
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hz x hx])]
    simpa only [hh, smul_zero] using (tendsto_const_nhds (x := c.toReal)).smul hd
  · have hm' : ∀ᵐ x ∂ν, x ∈ E := Measure.ae_smul_measure (ae_restrict_mem hm) c
    have he' (i : ℕ) := (ht.iterate i).quasiMeasurePreserving.ae_eq_comp hf
    filter_upwards [hm', ae_all_iff.mpr he'] with x hx he''
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact ⟨i, (he'' i).trans_ne hi⟩

end
end IET
