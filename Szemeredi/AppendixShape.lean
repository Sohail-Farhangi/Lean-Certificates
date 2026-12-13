module

public import Szemeredi.AppendixWeighted
public import Szemeredi.ArrayShape
public import Szemeredi.GraphTransport

/-! # The proper-subset hierarchy for the uniform vertex space -/
@[expose] public section
noncomputable section
open Set MeasureTheory MeasurableSpace ProbabilityTheory Szemeredi.Seeds
open Szemeredi.Graph (Face opposite)
namespace Szemeredi.Simplex

variable {d k : ℕ}

def erasePart (u : Face d) (a : Fin d) : Face d :=
  ⟨u.val.erase a,fun he => Finset.notMem_erase a u.val (he.symm ▸ Finset.mem_univ a)⟩

def partAt (u : Face d) : Fin (Fintype.card u.val) ≃ u.val := (Fintype.equivFin _).symm

def properShape (d : ℕ) : Shape (Face d) (Fin d) where
  carrier u := u.val
  dim u := Fintype.card u.val
  lower u i := erasePart u (partAt u i).val
  outside u := {v | ¬ u ≤ v}
  subset _ _ := Finset.erase_subset _ _
  mem u i h := Finset.notMem_erase _ _ (h (partAt u i).prop)
  meet u v h := by
    obtain ⟨a,ha,hv⟩ := Finset.not_subset.mp (show ¬ u.val ⊆ v.val from h)
    refine ⟨(partAt u).symm ⟨a,ha⟩,?_⟩
    rw [Equiv.apply_symm_apply]
    intro b hb
    exact Finset.mem_erase.mpr ⟨fun he => hv ((show b = a from he) ▸ hb.1),hb.2⟩

abbrev refLaw (k : ℕ) : ProbabilityMeasure (Cube k) := ⟨uniforms k,inferInstance⟩

abbrev hierarchy (k : ℕ) : Faces (refLaw k : Measure (Cube k)) (Face (k+1)) :=
  (properShape (k+1)).independent (uniforms_indep k)

theorem field_opposite (i : Fin (k+1)) :
    (hierarchy k).field (opposite i) = localField (factor k) (off i) := by
  have he : ((opposite i).val : Set (Fin (k+1))) = off i := by
    ext x
    simp [opposite,off]
  exact congrArg (localField (factor k)) he

theorem field_mono : Monotone (hierarchy k).field := by
  intro u v h
  change localField (factor k) (u.val : Set _) ≤ localField (factor k) (v.val : Set _)
  exact iSup_le fun _ => iSup_le fun hi => le_localField _ (h hi)

theorem le_opposite (u : Face (k+1)) : ∃ i, u ≤ opposite i := by
  obtain ⟨i,_,hi⟩ := Finset.not_subset.mp (show ¬ Finset.univ ⊆ u.val from
    fun h => u.prop (Finset.Subset.antisymm (Finset.subset_univ _) h))
  refine ⟨i,?_⟩
  change u.val ⊆ Finset.univ.erase i
  exact fun j hj => Finset.mem_erase.mpr ⟨fun he => hi (he ▸ hj),Finset.mem_univ _⟩

variable {I : Type} (L : Lists I (Cube k))

theorem node_mono : Monotone (L.node (hierarchy k)) :=
  fun _ _ h => L.visible_mono (fun _ ha s => field_mono h _ (ha s))

theorem lower_field (u : Face (k+1)) :
    (⨆ i, L.node (hierarchy k) ((hierarchy k).lower u i)) =
      localField (L.node (hierarchy k)) (Iio u) := by
  refine le_antisymm (iSup_le fun i => le_localField _ ?_) (iSup_le fun v => iSup_le fun hv => ?_)
  · exact lt_of_le_not_ge (show (erasePart u _).val ⊆ u.val from Finset.erase_subset _ _)
      ((hierarchy k).mem u i)
  have hu : ¬ u.val ⊆ v.val := not_le_of_gt (show v < u from hv)
  obtain ⟨a,ha,hv'⟩ := Finset.not_subset.mp hu
  refine le_iSup_of_le ((partAt u).symm ⟨a,ha⟩) (node_mono L ?_)
  change v.val ⊆ u.val.erase (partAt u ((partAt u).symm ⟨a,ha⟩)).val
  rw [Equiv.apply_symm_apply]
  have hle : v.val ⊆ u.val := le_of_lt (show v < u from hv)
  exact fun j hj => Finset.mem_erase.mpr ⟨fun he => hv' ((show j = a from he) ▸ hj),hle hj⟩

end Szemeredi.Simplex
