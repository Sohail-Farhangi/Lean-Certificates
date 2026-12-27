module
public import Revision.MCover

/-! Unique invariance identifies the law with the product of the base law and Haar. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness



variable {Z : Process} {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : System Y} {μ : ProbabilityMeasure Y}
    {K : Type} [Group K] [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K]

theorem skew_measure (hu : ∃! η, S.InvariantLaw η) (hi : S.InvariantLaw μ)
    (e : Y ≃ᵐ Z.Y × K) (c : ℤ → Z.Y → K)
    (hc : ∀ t, Measurable (c t))
    (hd : ∀ t y, e (S t y) = skew Z c t (e y)) :
    MeasurePreserving e (μ : Measure Y) (Z.μ.prod CompactGrid.law) := by
  let ν : Measure K := CompactGrid.law
  let ρ := Z.μ.prod ν
  let η : ProbabilityMeasure Y :=
    ⟨ρ.map e.symm,(Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance⟩
  have hh : S.InvariantLaw η := by
    intro j
    have hf : Measurable (Function.uncurry (fun z k => c j z * k)) :=
      ((hc _).comp measurable_fst).mul measurable_snd
    have ht : MeasurePreserving (skew Z c j) ρ ρ := (Z.mp j).skew_product hf
      (Eventually.of_forall fun z => (measurePreserving_mul_left ν (c j z)).map_eq)
    have hs : S j ∘ e.symm = e.symm ∘ skew Z c j := by
      ext z
      apply e.injective
      simp only [Function.comp_apply,hd,e.apply_symm_apply]
    refine ⟨(S.cont j).measurable,?_⟩
    change (ρ.map e.symm).map (S j) = ρ.map e.symm
    rw [Measure.map_map (S.cont j).measurable e.symm.measurable,hs,
      ← Measure.map_map e.symm.measurable ht.measurable,ht.map_eq]
  rw [hu.unique hi hh]
  exact MeasurePreserving.symm e.symm ⟨e.symm.measurable,rfl⟩

end Katznelson.Lifting
end
