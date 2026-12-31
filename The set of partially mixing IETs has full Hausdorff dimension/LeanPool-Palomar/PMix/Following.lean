module

public import PMix.Occurrences

/-! # A complete internal copy has a successor; two positive refinements suffice -/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Columns.Partitions
variable {A : Type*} (P : Partitions A) {p q u : ℕ} {J I : A}

theorem next (h : p ≤ q) (hu : u ∈ P.occ p q J I) (hf : u + P.h p I < P.h q J) :
    ∃ L, u + P.h p I ∈ P.occ p q J L := by
  obtain ⟨v,L,hv,ha,hb,hs⟩ := P.span p q h J _ hf
  rcases hv.eq_or_lt with he|he
  · exact ⟨L,he ▸ P.embeds_occ (show P.embeds p q J v L from ⟨hb,hs⟩)⟩
  let a := u + P.h p I - 1 - v
  have hp := P.pos p I
  have ha' : a < P.h p L := by unfold a; omega
  obtain ⟨x,hx⟩ := P.occupied q J (v+a) (by omega)
  have hl := hs a ha' hx
  have ht : P.h p I - 1 < P.h p I := by omega
  rw [show v+a = u + (P.h p I-1) by unfold a; omega] at hx
  obtain ⟨rfl,heq⟩ := P.unique p L _ I _ ha' ht x hl ((P.occ_embeds h hu).2 _ ht hx)
  unfold a at heq
  omega

def Full : Prop := ∀ p J I, (P.occ p (p+1) J I).Nonempty

theorem early [Nontrivial A] (h : P.Full) (p : ℕ) (J I : A) :
    ∃ u ∈ P.occ p (p+2) J I, u + P.h p I < P.h (p+2) J := by
  obtain ⟨K,L,hkl⟩ := exists_pair_ne A
  obtain ⟨v,hv⟩ := h (p+1) J K
  obtain ⟨w,hw⟩ := h (p+1) J L
  have hv' := P.occ_embeds (Nat.le_succ _) hv
  have hw' := P.occ_embeds (Nat.le_succ _) hw
  obtain ⟨a,ha⟩ := h p K I
  obtain ⟨b,hb⟩ := h p L I
  have h₁ := (P.occ_shift (Nat.le_succ p) hv' (P.mem_occ ha)).mpr ha
  have h₂ := (P.occ_shift (Nat.le_succ p) hw' (P.mem_occ hb)).mpr hb
  have hm := (P.occ_embeds (show p ≤ p+2 by omega) h₁).1
  have hn := (P.occ_embeds (show p ≤ p+2 by omega) h₂).1
  by_cases he : v+a+P.h p I < P.h (p+2) J
  · exact ⟨v+a,h₁,he⟩
  refine ⟨w+b,h₂,hn.lt_of_ne fun e ↦ ?_⟩
  obtain ⟨x,hx⟩ := P.occupied _ _ _ (P.mem_occ h₁)
  have hx' := hv'.2 _ (P.mem_occ ha) hx
  rw [show v+a = w+b by omega] at hx
  exact hkl (P.unique _ _ _ _ _ (P.mem_occ ha) (P.mem_occ hb) x hx'
    (hw'.2 _ (P.mem_occ hb) hx)).1

end PMix.Columns.Partitions
