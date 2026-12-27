module
public import Szemeredi.ArrayInheritance
public import Szemeredi.ArrayNoise
public import Szemeredi.MomentsTraceRecovery

/-! # Recovery of stationary labels from the punctured countable grid -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Moments.Grid

open Szemeredi.Graph (Cell Face)
open Szemeredi.Seeds (Site localField)
open Szemeredi.Seeds.Grid

variable {d : ℕ} {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
  {ρ ν : ProbabilityMeasure (Cell (Face (d+1)) X)}
  {α β : ProbabilityMeasure (Cell (Node (d+1)) X)}

def transposition (s : Site d) (i : Fin (d+1)) : Equiv.Perm ℕ := Equiv.swap 0 (s i)

def permuted (s : Site d) (x : Cell (Node (d+1)) X) : Cell (Node (d+1)) X :=
  x ∘ rename (transposition s)

omit [MeasurableSpace X] in
theorem permuted_cell (s : Site d) (x : Cell (Node (d+1)) X) :
    permuted s x ∘ cell 0 = x ∘ cell s := by
  funext i
  change x (rename (transposition s) (cell 0 i)) = x (cell s i)
  simp [rename_cell,transposition]

abbrev ignoring (i : Fin (d+1)) := {j : Face (d+1) // i ∉ j.val}

def partialRead (i : Fin (d+1)) (x : Cell (Node (d+1)) X) (j : ignoring i) := x (cell 0 j.val)

abbrev partialInfo (X : Type) [MeasurableSpace X] (i : Fin (d+1)) :=
  MeasurableSpace.comap (partialRead (X := X) i) inferInstance

theorem omits : Seeds.OmitsDirection (partialInfo X) (permuted (d := d)) := by
  intro i s t h A ha x
  obtain ⟨D,_,rfl⟩ := measurableSet_comap.mp ha
  have he : partialRead i (permuted s x) = partialRead i (permuted t x) := by
    funext j
    change (permuted s x ∘ cell 0) j.val = (permuted t x ∘ cell 0) j.val
    simp only [permuted_cell]
    refine congrArg x (cell_eq s t j.val fun r hr => ?_)
    have hi : r ≠ i := fun hh => j.prop (hh ▸ hr)
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq hi
    exact congrFun h a
  exact iff_of_eq (congrArg (· ∈ D) he)

theorem partial_origin :
    Measurable[localField (partialInfo X) (univ : Set (Fin (d+1)))]
      (fun x : Cell (Node (d+1)) X => x ∘ cell 0) := by
  let _ := localField (partialInfo X) (univ : Set (Fin (d+1)))
  apply Measurable.of_eval
  intro j
  obtain ⟨i,_,hi⟩ := Finset.not_subset.mp
    (show ¬ Finset.univ ⊆ j.val from fun h => j.prop (le_antisymm (Finset.subset_univ _) h))
  have hm : Measurable (partialRead (X := X) i) :=
    measurable_iff_comap_le.mpr (Seeds.le_localField (partialInfo X) (mem_univ i))
  exact (measurable_pi_apply (⟨j,hi⟩ : ignoring i)).comp hm

theorem pi_cg {I : Type} [Fintype I] [CountablyGenerated X] : CountablyGenerated (I → X) := by
  classical
  let m := fun i : I => MeasurableSpace.comap (fun x : I → X => x i) inferInstance
  have h : ∀ s : Finset I, @CountablyGenerated (I → X) (⨆ i ∈ s, m i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ i ∈ (∅ : Finset I),m i) = ⊥ by simp]
      exact @CountablyGenerated.mk _ ⊥ ⟨∅,countable_empty,generateFrom_empty.symm⟩
    | insert i s _ ih =>
      rw [Finset.iSup_insert]
      exact CountablyGenerated.sup (CountablyGenerated.comap _) ih
  have ht := h Finset.univ
  rw [show (⨆ i ∈ (Finset.univ : Finset I),m i) = ⨆ i,m i by simp] at ht
  exact ht

theorem GridLaw.determined [CountablyGenerated X] [StandardBorelSpace Z]
    (H : GridLaw ρ ν α β) (D : Cell (Face (d+1)) X → Z) (hD : Measurable D) :
    Trace.Determined (α : Measure (Cell (Node (d+1)) X))
      (fun x (s : {s : Fin (d+1) → ℕ // s ≠ 0}) => D (x ∘ cell s.val))
      (fun x => D (x ∘ cell 0)) := by
  let a := fun x : Cell (Node (d+1)) X => fun s : {s : Site d // s ≠ 0} => D (x ∘ cell s.val)
  have ht : ∀ s : Site d, MeasurePreserving (permuted s)
      (α : Measure (Cell (Node (d+1)) X)) (α : Measure _) :=
    fun s => H.exchange (transposition s)
  have : ∀ i : Fin (d+1), CountablyGenerated (ignoring i → X) := fun i => pi_cg
  refine Trace.determined_of_proper_faces (partialInfo X)
    (fun i => CountablyGenerated.comap (partialRead i)) permuted
    (fun i => (Measurable.of_eval fun _ => measurable_pi_apply _).comap_le)
    omits ht _ (hD.comp partial_origin) ?_ ?_ ?_
  · exact Eventually.of_forall fun x => congrArg D (permuted_cell 0 x)
  · intro r s
    refine ⟨Equiv.piCongrRight (transposition s),permuted s,?_,ht s,?_⟩
    · funext i
      exact Equiv.swap_apply_right _ _
    intro t x
    simp only [permuted_cell]
    refine congrArg (Trace.bit r) (congrArg D (funext fun i => ?_))
    exact congrArg x (rename_cell (transposition s) t i)
  · intro s hs
    have hm : Measurable[MeasurableSpace.comap a inferInstance] a :=
      measurable_iff_comap_le.mpr le_rfl
    have he : (fun x => D (x ∘ cell 0)) ∘ permuted s = fun x => a x ⟨s,hs⟩ :=
      funext fun x => congrArg D (permuted_cell s x)
    rw [he]
    exact (measurable_pi_apply _).comp hm

end Szemeredi.Moments.Grid
