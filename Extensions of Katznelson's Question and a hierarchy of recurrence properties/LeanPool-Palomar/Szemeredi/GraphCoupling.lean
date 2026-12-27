module
public import Szemeredi.GraphFull
public import Mathlib.MeasureTheory.Measure.Sub

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Correcting finite face names by coupling the residual measures -/
variable {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]

theorem residual_pair (μ : Measure B) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (he : μ univ = ν univ) (hp : μ univ ≠ 0) :
    ∃ ρ : Measure (B × Y), ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = ν ∧ ρ univ = μ univ := by
  let ρ := (μ univ)⁻¹ • μ.prod ν
  have hf : ρ.map Prod.fst = μ := by
    unfold ρ
    rw [Measure.map_smul,Measure.map_fst_prod,← he,smul_smul,
      ENNReal.inv_mul_cancel hp (measure_ne_top _ _),one_smul]
    exact measurable_fst.aemeasurable
  have hs : ρ.map Prod.snd = ν := by
    unfold ρ
    rw [Measure.map_smul,Measure.map_snd_prod,smul_smul,
      ENNReal.inv_mul_cancel hp (measure_ne_top _ _),one_smul]
    exact measurable_snd.aemeasurable
  exact ⟨ρ,hf,hs,by simpa [Measure.map_apply measurable_fst] using congrArg (fun m : Measure B => m univ) hf⟩

theorem coupling [MeasurableEq B] (β : Measure B) (τ : Measure Y)
    [IsProbabilityMeasure β] [IsProbabilityMeasure τ] {n : Y → B} (hn : Measurable n)
    {c : ℝ≥0∞} (hc : c < 1) (hd : c • τ.map n ≤ β) :
    ∃ ρ : Measure (B × Y), ρ.map Prod.fst = β ∧ ρ.map Prod.snd = τ ∧
      ρ {z | z.1 ≠ n z.2} ≤ 1 - c := by
  let σ := c • τ
  have hs : σ ≤ τ := by
    intro A
    change c * τ A ≤ τ A
    exact mul_le_of_le_one_left' hc.le
  have hl : σ.map n ≤ β := by
    unfold σ
    rw [Measure.map_smul]
    · exact hd
    · exact hn.aemeasurable
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le _ hs
  have hl' : (β - σ.map n) univ = 1 - c := by
    rw [Measure.sub_apply .univ hl,Measure.map_apply hn .univ,preimage_univ]
    simp [σ]
  have hr' : (τ - σ) univ = 1 - c := by
    rw [Measure.sub_apply .univ hs]
    simp [σ]
  obtain ⟨π,hπ,hπ',hπu⟩ := residual_pair (β-σ.map n) (τ-σ) (hl'.trans hr'.symm)
    (by rw [hl']; exact (tsub_pos_of_lt hc).ne')
  let f (y : Y) := (n y,y)
  have hf : Measurable f := hn.prodMk measurable_id
  refine ⟨π + σ.map f,?_,?_,?_⟩
  · rw [Measure.map_add _ _ measurable_fst,hπ,Measure.map_map measurable_fst hf]
    exact Measure.sub_add_cancel_of_le hl
  · rw [Measure.map_add _ _ measurable_snd,hπ',Measure.map_map measurable_snd hf]
    change τ - σ + σ.map id = τ
    rw [Measure.map_id,Measure.sub_add_cancel_of_le hs]
  · have hm : MeasurableSet {z : B × Y | z.1 ≠ n z.2} :=
      (measurableSet_eq_fun measurable_fst (hn.comp measurable_snd)).compl
    rw [Measure.add_apply,Measure.map_apply hf hm]
    have hi : f ⁻¹' {z | z.1 ≠ n z.2} = ∅ := by ext y; simp [f]
    rw [hi,measure_empty,add_zero,← hl',← hπu]
    exact measure_mono (subset_univ _)

end Szemeredi.Graph
