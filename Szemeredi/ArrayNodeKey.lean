module
public import Szemeredi.ArrayState
public import Szemeredi.GraphHierarchy

/-! # Local decoders and randomized inverse maps for finite hierarchies -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph.Hierarchy

open Seeds ProbabilityTheory

variable {Ω P Y : Type*} [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace Y]

/-- The original observation determines its parents almost surely. Hence
the randomized inverse can take just that observation as data. -/
theorem decoder [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : Ω → P} {y : Ω → Y} {r : Y → P}
    (hp : Measurable p) (hy : Measurable y) (hr : Measurable r) (he : ∀ᵐ x ∂μ, p x = r (y x)) :
    ∃ (g : Y × unitInterval → unitInterval) (f : P × unitInterval → Y),
      Measurable g ∧ Measurable f ∧
      MeasurePreserving (fun z => (p z.1,g (y z.1,z.2))) (μ.prod volume) ((μ.map p).prod volume) ∧
      ∀ᵐ z ∂(μ.prod (volume : Measure unitInterval)), f (p z.1,g (y z.1,z.2)) = y z.1 := by
  obtain ⟨f,hf,hk⟩ := sample_kernel (condDistrib y p μ)
  have hl : μ.map (fun x => (p x,y x)) =
      ((μ.map p).prod volume).map (fun z => (z.1,f z)) := by
    exact (compProd_map_condDistrib hp.aemeasurable hy.aemeasurable).symm.trans
      (law_sample_full measurable_id hf hk).symm
  obtain ⟨a,ha,_,hu,hy'⟩ := sample_posterior μ ((μ.map p).prod volume) hp hy hf hl
  let g := fun z : Y × unitInterval => a ((r z.1,z.1),z.2)
  have hg : Measurable g :=
    ha.comp (((hr.comp measurable_fst).prodMk measurable_fst).prodMk measurable_snd)
  have he' : ∀ᵐ z ∂(μ.prod (volume : Measure unitInterval)), p z.1 = r (y z.1) :=
    measurePreserving_fst.quasiMeasurePreserving.ae he
  refine ⟨g,f,hg,hf,⟨(hp.comp measurable_fst).prodMk
    (hg.comp (hy.prodMap measurable_id)),?_⟩,?_⟩
  · refine (Measure.map_congr ?_).trans hu.map_eq
    filter_upwards [he'] with z hz
    simp only [posteriorDraw,g,hz]
  · filter_upwards [he',hy'] with z hz h
    simp only [posteriorDraw,hz] at h
    simp only [g,hz,h]

end Szemeredi.Graph.Hierarchy
