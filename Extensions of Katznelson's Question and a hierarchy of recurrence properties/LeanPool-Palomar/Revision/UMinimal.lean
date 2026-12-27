module
public import Revision.UPlus

/-! A minimal left ideal and an idempotent with a concrete left-division property. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {T : G} {Z : Process}

def Left (S A : Set Ultra) :=
  IsClosed A ∧ A.Nonempty ∧ A ⊆ S ∧ ∀ x ∈ S, ∀ y ∈ A, x+y ∈ A

theorem minimal_left (S : Set Ultra) (hs : Left S S) :
    ∃ A, Left S A ∧ ∀ B, Left S B → B ⊆ A → A ⊆ B := by
  have h : S ∈ {A | Left S A} := hs
  obtain ⟨A,_,ha⟩ := zorn_ge_nonempty₀ _ (by
    intro D hD hc X hx
    have : Nonempty D := ⟨X,hx⟩
    let F := fun i : D => i.val
    have hd : Directed (· ⊇ ·) F := by
      intro i j
      obtain ⟨k,hk,hi,hj⟩ := hc.directedOn _ i.property _ j.property
      exact ⟨⟨k,hk⟩,hi,hj⟩
    have hf (i : D) : IsClosed (F i) := (hD i.property).1
    have hn := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
      hd (fun i => (hD i.property).2.1) (fun i => (hf i).isCompact) hf
    refine ⟨⋂ i, F i,⟨isClosed_iInter hf,hn,fun x h =>
      (hD hx).2.2.1 (Set.mem_iInter.mp h ⟨X,hx⟩),fun x h y hy =>
      Set.mem_iInter.mpr (fun i => (hD i.property).2.2.2 _ h y (Set.mem_iInter.mp hy i))⟩,
      fun Y hy => Set.iInter_subset F ⟨Y,hy⟩⟩) _ h
  exact ⟨A,ha.1,fun _ hb hh => ha.2 hb hh⟩

theorem anchor {S : Set Ultra} (hs : Left S S) :
    ∃ e ∈ S, e+e = e ∧ ∀ x ∈ S, x+e = x → ∃ y ∈ S, y+x = e := by
  obtain ⟨A,ha,hm⟩ := minimal_left S hs
  obtain ⟨e,he,hh⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left A ha.2.1 ha.1.isCompact
    (fun _ hu => ha.2.2.2 _ (ha.2.2.1 hu))
  refine ⟨e,ha.2.2.1 he,hh,fun x hx he' => ?_⟩
  have h : x ∈ A := he' ▸ ha.2.2.2 x hx e he
  have hi : Left S ((· + x) '' S) := by
    refine ⟨(hs.1.isCompact.image (Ultrafilter.continuous_add_left x)).isClosed,
      hs.2.1.image _,?_,?_⟩
    · rintro _ ⟨u,hu,rfl⟩
      exact hs.2.2.2 _ hu _ hx
    rintro u hu _ ⟨v,hv,rfl⟩
    exact ⟨_,hs.2.2.2 _ hu _ hv,add_assoc _ _ _⟩
  exact hm _ hi (Set.image_subset_iff.mpr fun _ hu => ha.2.2.2 _ hu x h) he

end Katznelson.Lifting
end
