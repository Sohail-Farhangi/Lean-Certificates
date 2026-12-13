module
public import Szemeredi.ArrayScene

/-! # Retaining an extra mark drawn at the distinguished cell -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy)
open Graph.Hierarchy (Keys)

abbrev V := (volume : Measure unitInterval)

variable {d : ℕ} {X M Z : Type} [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace Z]
  {ρ ω : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)
  {v : M → X} {ξ : ProbabilityMeasure (Cell (Face d) M)}

theorem switch_mp {L U T : Type} [MeasurableSpace L] [MeasurableSpace U] [MeasurableSpace T]
    {μ : Measure L} {η : Measure U} {τ : Measure T}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure τ] :
    MeasurePreserving (fun z => ((z.1.1,z.2),z.1.2)) ((μ.prod η).prod τ) ((μ.prod τ).prod η) :=
  (measurePreserving_prodAssoc μ τ η).symm.comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ η τ))

theorem mark_scene {A : Cell (Face d) M × unitInterval → Z} (hv : Measurable v)
    (hA : Measurable A) {τ : Measure (Cell (Face d) X × Z)} [IsProbabilityMeasure τ]
    (h : MeasurePreserving (fun z => (each v z.1,A z)) ((ξ : Measure (Cell (Face d) M)).prod V) τ) :
    MeasurePreserving (fun z => (z.1.1,A (z.1.2,z.2))) ((visibleLaw K v ξ).prod V)
      ((τ.prod (noise _)).map (fun t => (refresh K (t.1.1,t.2),t.1.2))) := by
  have h₁ := (scene_mp K ξ hv).prod (MeasurePreserving.id V)
  have h₂ := (h.prod (MeasurePreserving.id (noise (Node d)))).comp switch_mp
  have hm : Measurable (fun t : (Cell (Face d) X × Z) × Noise d =>
      (refresh K (t.1.1,t.2),t.1.2)) :=
    ((refresh_local K).meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  apply push_mp h₁ ((measurable_fst.comp measurable_fst).prodMk (hA.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact (show MeasurePreserving _ _ _ from ⟨hm,rfl⟩).comp h₂

theorem scene_lift [MeasurableEq X] (h : Hierarchy ρ ω)
    {A : Cell (Face d) M × unitInterval → Z} {B : Cell (Face d) X × unitInterval → Z}
    (hv : Measurable v) (hA : Measurable A) (hB : Measurable B)
    (ha : MeasurePreserving (fun z => (each v z.1,A z)) ((ξ : Measure (Cell (Face d) M)).prod V)
      (((ρ : Measure (Cell (Face d) X)).prod V).map (fun z => (z.1,B z)))) :
    MeasurePreserving (fun z => (z.1.1,A (z.1.2,z.2))) ((visibleLaw K v ξ).prod V)
      (((gridRef K : Measure (Full d X)).prod V).map (fun z => (z.1,B (z.1 ∘ cell 0,z.2)))) := by
  have hh : Hierarchy ρ ρ := by
    refine ⟨h.relative,?_,fun _ => rfl⟩
    intro i j hj
    obtain ⟨f,hf,he,_⟩ := h.restrict i j hj
    exact ⟨f,hf,he,he⟩
  have hr := refresh_mp K hh
  rw [gridRef_eq K h] at hr
  let τ := ((ρ : Measure (Cell (Face d) X)).prod V).map (fun z => (z.1,B z))
  have hp : IsProbabilityMeasure τ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk hB).aemeasurable).mpr inferInstance
  have hb : MeasurePreserving (fun z => (z.1,B z)) ((ρ : Measure (Cell (Face d) X)).prod V) τ :=
    ⟨measurable_fst.prodMk hB,rfl⟩
  have hs := hb.prod (MeasurePreserving.id (noise (Node d)))
  have ht := (hr.prod (MeasurePreserving.id V)).comp switch_mp
  let f := fun t : (Cell (Face d) X × Z) × Noise d => (refresh K (t.1.1,t.2),t.1.2)
  let g := fun t : Full d X × unitInterval => (t.1,B (t.1 ∘ cell 0,t.2))
  have hf : Measurable f :=
    ((refresh_local K).meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have hg : Measurable g := measurable_fst.prodMk
    (hB.comp ((Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
      measurable_snd))
  have ha' := mark_scene K hv hA (τ := τ) ha
  refine ⟨ha'.measurable,ha'.map_eq.trans ?_⟩
  change ((τ.prod (noise (Node d))).map f) = (((gridRef K : Measure (Full d X)).prod V).map g)
  rw [← hs.map_eq,← ht.map_eq,Measure.map_map hf hs.measurable,Measure.map_map hg ht.measurable]
  exact congrArg (Measure.map · _) (funext fun z => by
    simp only [f,g,Prod.map,Function.comp_apply,refresh_origin,id_eq])

end Szemeredi.Seeds.Grid
