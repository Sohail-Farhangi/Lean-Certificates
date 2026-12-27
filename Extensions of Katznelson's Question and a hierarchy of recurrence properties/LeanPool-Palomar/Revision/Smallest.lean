module
public import Revision.Touch

/-! Choose a minimal closed subgroup hitting a fixed compact set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]

def meets (C : Set G) (L : Subgroup G) : Prop := IsClosed (L : Set G) ∧ (C ∩ L).Nonempty

theorem choose_smallest {C : Set G} (hc : IsClosed C) (hn : C.Nonempty) :
    ∃ L : Subgroup G, meets C L ∧ ∀ L', meets C L' → L' ≤ L → L ≤ L' := by
  have base : (⊤ : Subgroup G) ∈ {L | meets C L} := ⟨isClosed_univ,by simpa⟩
  obtain ⟨M,_,hM⟩ := zorn_ge_nonempty₀ _ (by
    intro D hD hchain L hL
    have : Nonempty D := ⟨L,hL⟩
    let F (i : D) := C ∩ (i.val : Set G)
    have hf (i : D) : IsClosed (F i) := hc.inter (hD i.property).1
    have hh : Directed (· ⊇ ·) F := by
      intro i j
      obtain ⟨k,hk,hi,hj⟩ := hchain.directedOn _ i.property _ j.property
      exact ⟨⟨k,hk⟩,fun _ h => ⟨h.1,hi h.2⟩,fun _ h => ⟨h.1,hj h.2⟩⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
      hh (fun i => (hD i.property).2) (fun i => (hf i).isCompact) hf
    refine ⟨sInf D,⟨?_,x,(Set.mem_iInter.mp hx ⟨L,hL⟩).1,Subgroup.mem_sInf.mpr
      (fun K hK => (Set.mem_iInter.mp hx ⟨K,hK⟩).2)⟩,fun _ h => sInf_le h⟩
    have he : (↑(sInf D) : Set G) = ⋂ i : D, (i.val : Set G) := by
      ext g
      rw [SetLike.mem_coe,Subgroup.mem_sInf,Set.mem_iInter]
      exact ⟨fun f i => f _ i.property,fun f i hi => f ⟨i,hi⟩⟩
    rw [he]
    exact isClosed_iInter fun i => (hD i.property).1) _ base
  exact ⟨M,hM.1,fun _ h hm => hM.2 h hm⟩

end Katznelson.Hull
end
