module
public import Szemeredi.ArrayRootLaw
public import Szemeredi.ArrayInheritance

/-! # The two countable grid experiments over a finite hierarchy -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy)
open Graph.Hierarchy (Aux Keys uniform World extended)

theorem push_mp {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {f : Ω → X} {g : X → Y} {μ : Measure Ω} {ν : Measure X} {π : Measure Y}
    (hf : MeasurePreserving f μ ν) (hg : Measurable g)
    (he : MeasurePreserving (g ∘ f) μ π) : MeasurePreserving g ν π := by
  refine ⟨hg,?_⟩
  rw [← hf.map_eq,Measure.map_map hg hf.measurable,he.map_eq]

variable {d : ℕ} {X : Type} [MeasurableSpace X]
  {ρ ω : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)

def gridRef : ProbabilityMeasure (Full d X) :=
  ⟨(noise _).map (roll K),
    (Measure.isProbabilityMeasure_map_iff (roll_meas K).aemeasurable).mpr inferInstance⟩

def gridWit (ω : ProbabilityMeasure (Cell (Face d) X)) : ProbabilityMeasure (Full d X) :=
  ⟨(replaced K ω).map (roll K),
    (Measure.isProbabilityMeasure_map_iff (roll_meas K).aemeasurable).mpr inferInstance⟩

theorem gridRef_mp :
    MeasurePreserving (roll K) (noise _) (gridRef K : Measure (Full d X)) := ⟨roll_meas K,rfl⟩

theorem gridWit_mp :
    MeasurePreserving (roll K) (replaced K ω) (gridWit K ω : Measure (Full d X)) :=
  ⟨roll_meas K,rfl⟩

theorem gridRef_eq (h : Hierarchy ρ ω) : gridWit K ρ = gridRef K := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((inputLaw ρ).map (insertOrigin K)).map (roll K) = (noise _).map (roll K)
  rw [(insert_mp K h).map_eq]

theorem exchange (σ : Fin d → Equiv.Perm ℕ) :
    MeasurePreserving (fun x => x ∘ rename σ) (gridRef K : Measure (Full d X))
      (gridRef K : Measure (Full d X)) := by
  apply push_mp (g := fun x : Full d X => x ∘ rename σ) (gridRef_mp K) (Measurable.of_eval fun _ => measurable_pi_apply _)
  have he : (fun x : Full d X => x ∘ rename σ) ∘ roll K =
      roll K ∘ (fun u => u ∘ rename σ) :=
    funext fun u => (roll_equivariant K σ u).symm
  rw [he]
  exact (gridRef_mp K).comp (noise_on (rename_inj _))

theorem projection (h : Hierarchy ρ ω) (s : Fin d → ℕ) :
    MeasurePreserving (fun x => x ∘ cell s) (gridRef K : Measure (Full d X))
      (ρ : Measure (Cell (Face d) X)) := by
  apply push_mp (g := fun x : Full d X => x ∘ cell s) (gridRef_mp K) (Measurable.of_eval fun _ => measurable_pi_apply _)
  have he : (fun x : Full d X => x ∘ cell s) ∘ roll K =
      K.replay ∘ (fun u => u ∘ cell s) := funext fun u => roll_cell K u s
  rw [he]
  exact (K.replay_law h).comp (noise_finite (cell_inj _))

theorem projection_off (h : Hierarchy ρ ω) (s : Fin d → ℕ) (hs : s ≠ 0) :
    MeasurePreserving (fun x => x ∘ cell s) (gridWit K ω : Measure (Full d X))
      (ρ : Measure (Cell (Face d) X)) := by
  apply push_mp (g := fun x : Full d X => x ∘ cell s) ((gridWit_mp K).comp (replaced_mp K))
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have he : (fun x : Full d X => x ∘ cell s) ∘ (roll K ∘ insertOrigin K) =
      K.replay ∘ (fun z => insertOrigin K z ∘ cell s) := funext fun z => roll_cell K _ _
  rw [he]
  exact (K.replay_law h).comp (inserted_off K h hs)

theorem projection_origin [MeasurableEq X] (h : Hierarchy ρ ω) :
    MeasurePreserving (fun x => x ∘ cell 0) (gridWit K ω : Measure (Full d X))
      (ω : Measure (Cell (Face d) X)) := by
  apply push_mp (g := fun x : Full d X => x ∘ cell 0) ((gridWit_mp K).comp (replaced_mp K))
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have he : (fun x : Full d X => x ∘ cell 0) ∘ (roll K ∘ insertOrigin K) =
      (K.replay ∘ K.bundle) ∘ Prod.fst := by
    funext z
    exact (roll_cell K (insertOrigin K z) 0).trans (congrArg K.replay (put_origin _))
  rw [he]
  have hr : MeasurePreserving (K.replay ∘ K.bundle) (extended ω) (ω : Measure (Cell (Face d) X)) :=
    ⟨K.replay_meas.comp K.bundle_meas,by
      rw [Measure.map_congr (K.replay_bundle (K.recovers_witness h))]
      exact measurePreserving_fst.map_eq⟩
  exact hr.comp measurePreserving_fst

theorem gridLaw [MeasurableEq X] (h : Hierarchy ρ ω) :
    Moments.Grid.GridLaw ρ ω (gridRef K) (gridWit K ω) :=
  ⟨projection K h,projection_origin K h,projection_off K h,
    fun j => roll_relative K (gridRef_mp K) j (noise_indep j),
    fun j hj => roll_relative K (gridWit_mp K) j (inserted_indep K hj),exchange K⟩

theorem exists_gridLaw [StandardBorelSpace X] (h : Hierarchy ρ ω) :
    ∃ α β, Moments.Grid.GridLaw ρ ω α β := by
  obtain ⟨L⟩ := Graph.Hierarchy.keys_exist h
  exact ⟨_,_,gridLaw L h⟩

end Szemeredi.Seeds.Grid
