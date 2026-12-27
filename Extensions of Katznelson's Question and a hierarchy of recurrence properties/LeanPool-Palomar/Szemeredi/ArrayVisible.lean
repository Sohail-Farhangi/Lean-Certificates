module
public import Szemeredi.ArraySolution

/-! # Replacing the hidden uniforms by a rule on the actually visible grid -/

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
  {ξ η : ProbabilityMeasure (Cell (Face d) M)}
  {W : Trial d M → Full d X}

abbrev Extra (d : ℕ) := Noise d × Residual d
abbrev Scene (d : ℕ) (X M : Type) := Full d X × Cell (Face d) M
abbrev sceneInfo (X M : Type) [MeasurableSpace X] [MeasurableSpace M] (j : Face d) :=
  (field X (segment j)).prod (field M (Iic j))

def visibleRule (W : Trial d M → Full d X) (z : Scene d X M × Extra d) : Full d X :=
  W (z.1.2,rekey K (z.1.1,z.2.1),z.2.2)

theorem rekey_local (S : Set (Node d)) :
    Measurable[(field X S).prod inferInstance,field unitInterval S] (rekey K) := by
  apply measurable_iff_comap_le.mpr
  conv_lhs => simp only [field,localField,MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  rw [coordinate,MeasurableSpace.comap_comp]
  let _ := field X S
  apply measurable_iff_comap_le.mp
  by_cases h : origin i
  · simp only [Function.comp_def,rekey,ite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_snd
  simp only [Function.comp_def,rekey,ite_eq_right h]
  have hm : Measurable (fun x : Full d X => x i) :=
    measurable_iff_comap_le.mpr (le_localField (coordinate X) hi)
  exact (K.mi _).comp ((hm.comp measurable_fst).prodMk
    ((measurable_pi_apply _).comp measurable_snd))

theorem uses.visible (hu : uses W) (u : Node d) :
    Measurable[(sceneInfo X M (zeroSupport u)).prod inferInstance]
      (fun z => visibleRule K W z u) := by
  let j := zeroSupport u
  have hr := rekey_local K (segment j)
  let _ := field X (segment j)
  let _ := field M (Iic j)
  exact (hu u).comp ((measurable_snd.comp measurable_fst).prodMk
    ((hr.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)))

theorem uses.visible_meas (hu : uses W) : Measurable (visibleRule K W) :=
  hu.grid.meas.comp ((measurable_snd.comp measurable_fst).prodMk
    (((rekey_meas K).comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)))

def scene (o : M → X) (z : Pack d M) : Scene d X M :=
  (fresh K (each o) z,z.1)

def visibleLaw (o : M → X) (ξ : ProbabilityMeasure (Cell (Face d) M)) : Measure (Scene d X M) :=
  (dataLaw d (ξ : Measure _)).map (scene K o)

theorem scene_mp (ξ : ProbabilityMeasure (Cell (Face d) M)) (ho : Measurable o) :
    MeasurePreserving (scene K o) (dataLaw d (ξ : Measure _)) (visibleLaw K o ξ) :=
  ⟨(fresh_meas K (each_meas ho)).prodMk measurable_fst,rfl⟩

theorem visibleLaw_prob (ξ : ProbabilityMeasure (Cell (Face d) M)) (ho : Measurable o) :
    IsProbabilityMeasure (visibleLaw K o ξ) :=
  (Measure.isProbabilityMeasure_map_iff (scene_mp K ξ ho).measurable.aemeasurable).mpr inferInstance

theorem visibleLaw_marks (ξ : ProbabilityMeasure (Cell (Face d) M)) (ho : Measurable o) :
    MeasurePreserving Prod.snd (visibleLaw K o ξ) (ξ : Measure (Cell (Face d) M)) :=
  push_mp (scene_mp K ξ ho) measurable_snd measurePreserving_fst

theorem visibleLaw_grid [MeasurableEq X] (h : Hierarchy ρ ω)
    (ha : MeasurePreserving (each o) (ξ : Measure (Cell (Face d) M)) (ω : Measure (Cell (Face d) X))) (ho : Measurable o) :
    MeasurePreserving Prod.fst (visibleLaw K o ξ) (gridWit K ω : Measure (Full d X)) :=
  push_mp (scene_mp K ξ ho) measurable_fst (fresh_mp K h ha)

abbrev scenario (o : M → X) (ξ : ProbabilityMeasure (Cell (Face d) M)) :=
  (visibleLaw K o ξ).prod (total d)

structure Success (ξ : ProbabilityMeasure (Cell (Face d) M)) (ℓ : Cell (Face d) X → Z)
    (o v : M → X) (R : Scene d X M × Extra d → Full d X) : Prop where
  output : MeasurePreserving (fun z => (R z,z.1.2)) (scenario K o ξ) (visibleLaw K v ξ)
  center : ∀ᵐ z ∂scenario K o ξ, R z ∘ cell 0 = each v z.1.2
  labels : ∀ s : Fin d → ℕ, s ≠ 0 → ∀ᵐ z ∂scenario K o ξ,
    ℓ (R z ∘ cell s) = ℓ (z.1.1 ∘ cell s)

end Szemeredi.Seeds.Grid
