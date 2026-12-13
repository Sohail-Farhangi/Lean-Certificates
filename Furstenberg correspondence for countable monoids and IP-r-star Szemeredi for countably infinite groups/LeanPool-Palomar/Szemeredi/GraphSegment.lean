module
public import Szemeredi.GraphAllPos
public import Szemeredi.ArrayPanel

/-! # The exact sigma fields visible from the positive grid -/

@[expose] public section
noncomputable section
open Set MeasurableSpace MeasureTheory
namespace Szemeredi.Graph.Replicas
open Seeds.Grid

variable {d : ℕ} {Y Z : Type}

theorem cell_segment {s : Fin d → ℕ} {j : Face d} (hs : zone allPos j.val s)
    (i : Face d) : cell s i ∈ segment j := by
  intro r hr
  have he := (mem_zeroSupport _ _).mp hr
  by_cases hi : r ∈ i.val
  · have hz : s r = 0 := by simpa [hi] using he
    exact (hs r).elim (fun h => (h hz).elim) And.left
  simp [hi] at he

theorem segment_cell {u : Node d} {j : Face d} (hu : u ∈ segment j) :
    ∃ s, zone allPos j.val s ∧ cell s (support u) = u := by
  let s : Fin d → ℕ := fun i => (u.val i).getD 1
  refine ⟨s,?_,?_⟩
  · intro i
    by_cases hi : s i = 0
    · refine Or.inr ⟨hu ((mem_zeroSupport _ _).mpr ?_),hi⟩
      cases he : u.val i <;> simp [s,he] at hi ⊢
      exact hi
    exact Or.inl hi
  · refine Subtype.ext (funext fun i => ?_)
    cases he : u.val i <;> simp [he,s]

section
variable [MeasurableSpace Y] [CountablyGenerated (Cell (Face d) Y)]

theorem scope_segment (j : Face d) :
    scope (id : Cell (Face d) Y → Cell (Face d) Y) allPos j.val =
      field Y (segment j) := by
  apply le_antisymm
  · apply scope_le
    intro s hs
    let : MeasurableSpace (space d Y) := field Y (segment j)
    change Measurable (view (X := Y) s)
    apply Measurable.of_eval
    intro i
    exact Measurable.of_comap_le (Seeds.le_localField (coordinate Y) (cell_segment hs i))
  · refine iSup_le fun u => iSup_le fun hu => ?_
    obtain ⟨s,hs,he⟩ := segment_cell hu
    have h := scope_read (D := (id : Cell (Face d) Y → Cell (Face d) Y)) hs
    have h' := (measurable_pi_apply (support u)).comp h
    simp only [view,Function.comp_def,id_eq,he] at h'
    exact h'.comap_le

theorem origin_scope (j : Face d) :
    Measurable[scope (id : Cell (Face d) Y → Cell (Face d) Y) allPos j.val,field Y (Iic j)]
      (view 0) := by
  rw [scope_segment]
  apply Measurable.of_comap_le
  conv_lhs => simp only [field,Seeds.localField,MeasurableSpace.comap_iSup]
  refine iSup_le fun i => iSup_le fun hi => ?_
  have hseg : cell 0 i ∈ segment j := by
    intro r hr
    have he := (mem_zeroSupport _ _).mp hr
    by_cases h : r ∈ i.val
    · exact (show i ≤ j from hi) h
    simp [h] at he
  rw [coordinate,MeasurableSpace.comap_comp]
  exact Seeds.le_localField (coordinate Y) hseg

end

variable [MeasurableSpace Z] [CountablyGenerated Z] {S : Cell (Face d) Y → Z}

theorem scope_agree (j : Face d) {z w : space d Y}
    (h : ∀ s : Fin d → ℕ, s ≠ 0 → S (view s z) = S (view s w))
    {A : Set (space d Y)} (hA : MeasurableSet[scope S allPos j.val] A) :
    z ∈ A ↔ w ∈ A := by
  let W := {s : Fin d → ℕ // s ≠ 0}
  let L : space d Y → W → Z := fun v s => S (view s.val v)
  have he : L z = L w := funext fun s => h _ s.prop
  have hle : scope S allPos j.val ≤ (inferInstance : MeasurableSpace (W → Z)).comap L := by
    apply scope_le
    intro s hs
    have hn : s ≠ 0 := by
      intro hh
      subst s
      exact j.prop (Finset.eq_univ_of_forall fun r =>
        (hs r).elim (fun h => (h rfl).elim) And.left)
    have hL : Measurable[(inferInstance : MeasurableSpace (W → Z)).comap L] L :=
      Measurable.of_comap_le le_rfl
    exact (measurable_pi_apply (⟨s,hn⟩ : W)).comp hL
  obtain ⟨B,_,rfl⟩ := measurableSet_comap.mp (hle _ hA)
  simp only [mem_preimage,he]

end Szemeredi.Graph.Replicas
