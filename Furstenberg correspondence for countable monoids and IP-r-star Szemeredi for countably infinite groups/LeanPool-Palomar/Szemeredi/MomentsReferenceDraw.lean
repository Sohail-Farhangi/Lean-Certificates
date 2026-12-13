module

public import Szemeredi.MomentsDuplicate

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments


open Set ProbabilityTheory MeasurableSpace
open Szemeredi.Graph (testing testing_gen)

variable {Ω X P T : Type*} {L Y : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  [MeasurableSpace P] [MeasurableSpace T] {μ : Measure Ω} {ν : Measure X} {τ : Measure T}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
  {x : Ω → X} {parent : X → P} {sample : P × T → X}


variable {W : Type*} [mw : MeasurableSpace W] {w : Ω → W}
  {G : W × X → ℝ} (hm : m ≤ mx) (hC : C ≤ mx)
  (hk : Sampler (m := C) ν τ parent sample) (hp : Measurable parent)
  (hs : Measurable sample) (hx : MeasurePreserving x μ ν)


/-! ## The reference identity under an actual conditional draw -/

omit [IsProbabilityMeasure μ] mw in
theorem agreement_real {u v : Ω → W} {g : W → ℝ} {M : MeasurableSpace W}
    (h : M ≤ agreement μ u v) (hg : Measurable[M] g) : g ∘ u =ᵐ[μ] g ∘ v := by
  have hcut (r : ℚ) : ∀ᵐ z ∂μ, g (u z) < (r : ℝ) ↔ g (v z) < (r : ℝ) :=
    h _ (hg (measurableSet_Iio (a := (r : ℝ))))
  filter_upwards [ae_all_iff.mpr hcut] with z hz
  by_contra he
  rcases lt_or_gt_of_ne he with h₁ | h₂
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h₁
    exact hr'.not_gt ((hz r).mp hr)
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h₂
    exact hr'.not_gt ((hz r).mpr hr)

omit [IsProbabilityMeasure μ] mx in
theorem factor_function (hd : AEStronglyMeasurable[mw.comap w ⊔ C.comap x]
    (fun z => G (w z, x z)) μ) :
    ∃ g : W × X → ℝ, Measurable[mw.prod C] g ∧
      ∀ᵐ z ∂μ, G (w z, x z) = g (w z, x z) := by
  have hd' : AEStronglyMeasurable[(mw.prod C).comap (fun z => (w z, x z))]
      (fun z => G (w z, x z)) μ := by
    rw [MeasurableSpace.comap_prodMk]
    exact hd
  let _ : MeasurableSpace (W × X) := mw.prod C
  obtain ⟨g, hg, he⟩ := hd'.stronglyMeasurable_mk.exists_eq_measurable_comp
  have hi := hd'.ae_eq_mk
  rw [he] at hi
  exact ⟨g, hg.measurable, hi⟩

include hC hk hp hs in
theorem Sampler.redraw {hY : Y ≤ mo} (hf : Fresh hx hm hY) (hmc : m ≤ C)
    (hw : Measurable[Y] w) (hw' : Y ≤ mw.comap w)
    (hG : Measurable G)
    (hd : AEStronglyMeasurable[Y ⊔ C.comap x] (fun z => G (w z,x z)) μ) :
    ∀ᵐ z ∂μ.prod τ, G (w z.1,x z.1) = G (w z.1,resample x parent sample z) := by
  obtain ⟨g, hg, he⟩ := factor_function (hd.mono (sup_le_sup_right hw' _))
  let u (z : Ω × T) := (w z.1, x z.1)
  let v (z : Ω × T) := (w z.1, resample x parent sample z)
  have hagr : mw.prod C ≤ agreement (μ.prod τ) u v := by
    apply sup_le
    · rintro _ ⟨A, ha, rfl⟩
      exact Eventually.of_forall fun _ => Iff.rfl
    · rintro _ ⟨A, ha, rfl⟩
      exact hk.agree hC hp hs hx _ ha
  have heq : g ∘ u =ᵐ[μ.prod τ] g ∘ v := agreement_real hagr hg
  have hmeas : MeasurableSet {z | G z = g z} :=
    measurableSet_eq_fun hG (hg.mono (sup_le_sup_left
      (MeasurableSpace.comap_mono hC) _) le_rfl)
  have hu : Measurable u := ((hw.mono hY le_rfl).prodMk hx.measurable).comp measurable_fst
  have hv : Measurable v :=
    ((hw.mono hY le_rfl).comp measurable_fst).prodMk (resample_meas hx.measurable hp hs)
  have hu' : G ∘ u =ᵐ[μ.prod τ] g ∘ u := measurePreserving_fst.quasiMeasurePreserving.ae he
  have hlaw : (μ.prod τ).map u = (μ.prod τ).map v :=
    hk.duplicate hY hm hC hp hs hx hf hmc hw
  have hv' : G ∘ v =ᵐ[μ.prod τ] g ∘ v :=
    (ae_map_iff hv.aemeasurable hmeas).mp (hlaw ▸ (ae_map_iff hu.aemeasurable hmeas).mpr hu')
  exact hu'.trans (heq.trans hv'.symm)

end Szemeredi.Moments
