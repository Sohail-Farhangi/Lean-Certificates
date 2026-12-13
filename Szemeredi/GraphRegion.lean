module
public import Szemeredi.GraphVisible
public import Szemeredi.MomentsReplicaTrace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Punctured labels and the marginals of the two-layer array -/

namespace Replicas
open MeasurableSpace Seeds.Grid Parts Suffix
variable {d : ℕ} {Y Z X : Type} [my : MeasurableSpace Y] [mz : MeasurableSpace Z]
    [mx : MeasurableSpace X] [CountablyGenerated Z] [CountablyGenerated (Cell (Face d) Y)]
    {L : Cell (Face d) Y → Z} {B : Set ℕ}

abbrev layers (L : Cell (Face d) Y → Z) (B : Set ℕ) :=
  Split.combined (scope (id : Cell (Face d) Y → Cell (Face d) Y) B) (scope L B)

theorem region_cg (i : Face (d+1)) : @CountablyGenerated _ (layers L B i) := by
  by_cases hi : star i
  · rw [show layers L B i = scope (id : Cell (Face d) Y → Cell (Face d) Y) B (tail i)
        by simp [layers,Split.combined,hi]]
    exact scope_cg
  · rw [show layers L B i = scope L B (tail i) by simp [layers,Split.combined,hi]]
    exact scope_cg

theorem missing {i : Face (d+1)} (hi : i ≠ topFace d) : tail i ≠ Finset.univ := by
  intro h
  apply hi
  apply maximal_top
  rw [topFace,opposite_zero,Parts.le_iff]
  simp [h]

theorem old_region (hL : Measurable L) {i : Face (d+1)} (hi : i ≠ topFace d)
    (h0 : 0 ∉ B) : ∃ r : Fin d, layers L B i ≤ field Y (avoiding r) := by
  obtain ⟨r,_,hr⟩ := Finset.not_subset.mp (show ¬ Finset.univ ⊆ tail i from
    fun h => missing hi (le_antisymm (Finset.subset_univ _) h))
  refine ⟨r,le_trans ?_ (allowed hr h0)⟩
  unfold layers Split.combined
  split
  · exact le_rfl
  · exact subgrid hL _

abbrev labels (L : Cell (Face d) Y → Z) := Moments.Grid.punctured L

theorem puncture (h0 : 0 ∉ B) : lower (layers L B) (topFace d) ≤ Seeds.observed (labels L) := by
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  have hi' : i < topFace d := hi
  have h : ¬ star i := fun he => Finset.notMem_erase _ _ (hi'.le he)
  simp only [layers,Split.combined,h,↓reduceIte]
  apply scope_le
  intro s hs
  have hn : s ≠ 0 := by
    intro e
    subst s
    exact missing hi'.ne (Finset.eq_univ_of_forall fun r =>
      (hs r).elim (fun h => (h0 h).elim) And.left)
  have ht : Measurable[Seeds.observed (labels L)] (labels L) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (⟨s,hn⟩ : Moments.Grid.Off d)).comp ht

theorem label_agree {μ ν : Measure (space d Y × X)} (hL : Measurable L)
    (h0 : 0 ∉ B) (h : μ.map (Prod.map (labels L) id) = ν.map (Prod.map (labels L) id)) :
    Agree μ ν ((lower (layers L B) (topFace d)).prod mx) := by
  have hm : Measurable (Prod.map (labels L) (id : X → X)) :=
    (Moments.Grid.punctured_meas hL).prodMap measurable_id
  have he : (Seeds.observed (labels L)).prod mx =
      (inferInstance : MeasurableSpace ((Moments.Grid.Off d → Z) × X)).comap
        (Prod.map (labels L) id) := by
    change _ = ((inferInstance : MeasurableSpace (Moments.Grid.Off d → Z)).prod mx).comap _
    simp only [Seeds.observed,MeasurableSpace.prod,MeasurableSpace.comap_sup,MeasurableSpace.comap_comp]
    rfl
  apply Agree.mono _ (paired_mono mx (puncture h0))
  rw [he]
  intro A ha
  obtain ⟨C,hC,rfl⟩ := measurableSet_comap.mp ha
  rw [← Measure.map_apply hm hC,h,Measure.map_apply hm hC]

end Replicas
end Szemeredi.Graph
