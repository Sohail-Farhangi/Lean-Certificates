module
public import Szemeredi.ArrayVisible

/-! # The visible rule preserves marks and recovers all off-origin labels -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Keys)
open Graph.Lift

variable {d : ℕ} {X M Z : Type} [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace Z]
  {ρ ω : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)
  {o v : M → X} {ℓ : Cell (Face d) X → Z}
  {ξ : ProbabilityMeasure (Cell (Face d) M)} {W : Trial d M → Full d X}

abbrev Sample (d : ℕ) (M : Type) := Pack d M × Extra d
abbrev sampleLaw (ξ : ProbabilityMeasure (Cell (Face d) M)) :=
  (dataLaw d (ξ : Measure (Cell (Face d) M))).prod (total d)

theorem scene_extra (ξ : ProbabilityMeasure (Cell (Face d) M)) (ho : Measurable o) :
    MeasurePreserving (Prod.map (scene K o) id) (sampleLaw ξ) (scenario K o ξ) :=
  (scene_mp K ξ ho).prod (MeasurePreserving.id _)

def hidden (o : M → X) (z : Sample d M) : Trial d M :=
  (z.1.1,updated K (each o) (z.1,z.2.1),z.2.2)

variable [StandardBorelSpace X] (h : Hierarchy ρ ω)
    (ha : MeasurePreserving (each o) (ξ : Measure (Cell (Face d) M)) (ω : Measure (Cell (Face d) X)))
include h ha

theorem hidden_mp :
    MeasurePreserving (hidden K o) (sampleLaw ξ) (trialLaw d (ξ : Measure _)) :=
  (measurePreserving_prodAssoc _ _ _).comp (((refreshKeys_mp K h ha).prod
    (MeasurePreserving.id (draws (Face d)))).comp (measurePreserving_prodAssoc _ _ _).symm)

theorem hidden_recovery :
    ∀ᵐ z ∂sampleLaw ξ, fresh K (each o) (onTrial (hidden K o z)) = (scene K o z.1).1 :=
  repeat_mp.quasiMeasurePreserving.ae (recover_grid K h ha)

variable (ho : Measurable o) (hv : Measurable v) (hu : uses W) (hs : Solution K ξ ℓ o v W)
include ho hv hu hs

omit [MeasurableSpace Z] in
theorem visible_output :
    MeasurePreserving (fun z => (visibleRule K W z,z.1.2)) (scenario K o ξ) (visibleLaw K v ξ) := by
  apply push_mp (scene_extra K ξ ho) ((hu.visible_meas K).prodMk (measurable_snd.comp measurable_fst))
  have hm : MeasurePreserving (fun t => (W t,t.1)) (trialLaw d (ξ : Measure _)) (visibleLaw K v ξ) := by
    refine ⟨hu.grid.meas.prodMk measurable_fst,?_⟩
    have ht := congrArg (fun ν => Measure.map Prod.swap ν) hs.fresh_law
    unfold marked at ht
    rw [Measure.map_map measurable_swap (measurable_fst.prodMk hu.grid.meas),Measure.map_map
      measurable_swap (measurable_fst.prodMk (fresh_meas K (each_meas hv)))] at ht
    exact ht
  exact hm.comp (hidden_mp K h ha)

omit [MeasurableSpace Z] in
theorem visible_origin :
    ∀ᵐ z ∂scenario K o ξ, visibleRule K W z ∘ cell 0 = each v z.1.2 := by
  have ht := scene_extra K ξ ho
  rw [← ht.map_eq]
  apply (ae_map_iff ht.measurable.aemeasurable (measurableSet_eq_fun
    (Measurable.of_eval fun _ => (measurable_pi_apply _).comp (hu.visible_meas K))
    ((each_meas hv).comp (measurable_snd.comp measurable_fst)))).mpr
  exact (hidden_mp K h ha).quasiMeasurePreserving.ae (hs.at_origin K hv hu)

theorem Solution.success [MeasurableEq Z] (hℓ : Measurable ℓ) :
    Success K ξ ℓ o v (visibleRule K W) := by
  refine ⟨visible_output K h ha ho hv hu hs,visible_origin K h ha ho hv hu hs,?_⟩
  intro s hne
  have ht := scene_extra K ξ ho
  rw [← ht.map_eq]
  apply (ae_map_iff ht.measurable.aemeasurable (measurableSet_eq_fun
    (hℓ.comp (Measurable.of_eval fun _ => (measurable_pi_apply _).comp (hu.visible_meas K)))
    (hℓ.comp (Measurable.of_eval fun _ => (measurable_pi_apply _).comp
      (measurable_fst.comp measurable_fst))))).mpr
  filter_upwards [(hidden_mp K h ha).quasiMeasurePreserving.ae (hs.agreements s hne),
    hidden_recovery K h ha] with z hz he
  exact hz.trans (congrArg (fun y => ℓ (y ∘ cell s)) he)

end Szemeredi.Seeds.Grid
