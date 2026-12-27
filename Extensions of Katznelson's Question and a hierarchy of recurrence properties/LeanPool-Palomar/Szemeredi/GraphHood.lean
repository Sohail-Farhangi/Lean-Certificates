module
public import Szemeredi.GraphRuleOutput
public import Szemeredi.GraphAppend

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward


set_option synthInstance.maxSize 4096
namespace Suffix
open Parts MeasurableSpace

variable {k d a : ℕ} {Y M U T B Ω : Type} [MeasurableSpace Y] [MeasurableSpace M]
    [MeasurableSpace U] [MeasurableSpace T] [MeasurableSpace B] [MeasurableSpace Ω]
    {μ : ProbabilityMeasure (ShiftSpace k)}

/-! # Coordinates of the moving origin visible to a given face -/

abbrev Mask (d : ℕ) (B : Type) := Cell (Face d) B

def mask (b : B) (z : Mask d B) (j : Face (d+1)) (i : Face d) :=
  if full i ≤ j then z i else b

omit [MeasurableSpace B] in
theorem mask_cont [TopologicalSpace B] (b : B) :
    Continuous (mask (d := d) b) := by
  refine continuous_pi fun j => continuous_pi fun i => ?_
  by_cases h : full i ≤ j
  · simp only [mask,h,ite_true]
    exact continuous_apply _
  · simp only [mask,h,ite_false]
    exact continuous_const

theorem mask_meas (b : B) : Measurable (mask (d := d) b) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun i => ?_
  by_cases h : full i ≤ j
  · simp only [mask,h,ite_true]
    exact measurable_pi_apply _
  · simp only [mask,h,ite_false]
    exact measurable_const

theorem full_le {i t : Face d} : full i ≤ full t ↔ i ≤ t := by
  rw [Parts.le_iff]
  simp only [full_tail,full_star,imp_self,and_true]
  rfl

theorem star_is_full {j : Face (d+1)} (hj : star j) :
    ∃ t, j = full t := by
  refine ⟨⟨tail j,Parts.proper hj⟩,le_antisymm ?_ ?_⟩ <;> simp [Parts.le_iff,hj]

variable (P : Fields Ω μ (d+1) a) (box : Cell (Face d) M → Cell (Face (d+1)) (Mask d B))

abbrev room (j : Face (d+1)) :=
  MeasurableSpace.comap (window (T := T) P box j) inferInstance

omit [MeasurableSpace M] in
theorem room_static (j : Face (d+1)) :
    Measurable[room (T := T) P box j,P.M j] (fun z => z.1.1) := by
  rw [← P.name_field j]
  refine Measurable.of_comap_le ?_
  rw [MeasurableSpace.comap_comp]
  have h : Measurable[room (T := T) P box j] (window (T := T) P box j) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_fst.comp (measurable_fst.comp h)).comap_le

omit [MeasurableSpace M] in
theorem room_fresh (j : Face (d+1)) :
    Measurable[room (T := T) P box j] (fun z => z.2) :=
  by
    have h : Measurable[room (T := T) P box j] (window (T := T) P box j) :=
      Measurable.of_comap_le le_rfl
    have hs := measurable_snd.comp h
    exact hs

theorem room_marks (t : Face d)
    (h : ∀ i : Face d, i ≤ t → ∃ f : B → M, Measurable f ∧
      ∀ z, f (box z (full t) i) = z i) :
    Measurable[room (T := T) P box (full t),field M (Iic t)] (fun z => z.1.2) := by
  refine Measurable.of_comap_le ?_
  rw [comap_field]
  refine iSup_le fun i => iSup_le fun hi => ?_
  obtain ⟨f,hf,he⟩ := h i hi
  have hw : Measurable[room (T := T) P box (full t)] (window (T := T) P box (full t)) :=
    Measurable.of_comap_le le_rfl
  have hr := hf.comp ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_fst.comp hw)))
  simp only [Function.comp_def,window,pairAt,exposeBoard,he] at hr
  exact hr.comap_le

end Suffix
end Szemeredi.Graph
