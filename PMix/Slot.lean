module

public import PMix.Following
public import PMix.RowColumns

/-! # Two equal labels at a prescribed separation -/
@[expose] public section
noncomputable section
open PMix.Tower Finset
open scoped Classical
namespace PMix.Columns.Partitions

variable {A : Type*} [Nonempty A] (P : Partitions A) {p q u : ℕ} {J I : A}

theorem slot (h : p ≤ q) (hu : u ∈ P.occ p q J I) :
    u ∈ (P.tile h J).slots ∧ (P.tile h J).label u = I := by
  obtain ⟨v,hv,a,ha,he⟩ := (P.tile h J).cover u (P.mem_occ hu)
  obtain ⟨x,hx⟩ := P.occupied q J u (P.mem_occ hu)
  have hy := (mem_filter.mp hu).2 hx
  rw [he] at hx
  obtain ⟨hi,rfl⟩ := P.unique p _ _ _ _ ha (P.pos p I) x ((P.tile_embeds h J hv).2 _ ha hx) hy
  rw [he]
  exact ⟨hv,hi⟩

def Common (d : ℕ) (L : A) := ∀ p I, 0 ∈ P.occ p (p+d) I L

omit [Nonempty A] in
theorem repeated [Nontrivial A] {L : A} {d : ℕ} (hf : P.Full) (hc : P.Common d L)
    (p : ℕ) (I J : A) :
    ∃ u, u ∈ P.occ p (p+d+2) J L ∧ u+P.h (p+d) I ∈ P.occ p (p+d+2) J L := by
  obtain ⟨u,hu,ht⟩ := P.early hf (p+d) J I
  have h : p+d ≤ p+d+2 := Nat.le_add_right _ _
  obtain ⟨M,hm⟩ := P.next h hu ht
  have hs (v : ℕ) (B : A) (hv : v ∈ P.occ (p+d) (p+d+2) J B) :
      v ∈ P.occ p (p+d+2) J L :=
    (P.occ_shift (Nat.le_add_right _ _) (P.occ_embeds h hv) (P.pos _ _)).mpr (hc p B)
  exact ⟨u,hs _ _ hu,hs _ _ hm⟩

theorem split_stack (h : p ≤ q) {x τ b : ℝ}
    (hu : u ∈ P.occ p q J I) {v : ℕ} (hv : v ∈ P.occ p q J I) (hn : u ≠ v)
    (hb : b ≤ P.h p I / (P.h q J:ℝ)) (ht : τ ≤ Rounding.error (x * ((v:ℝ)-u))) :
    ((P.tile h J).stack (P.pos q J)).Separated x τ b := by
  obtain ⟨hu',he⟩ := P.slot h hu
  obtain ⟨hv',he'⟩ := P.slot h hv
  refine ⟨v,hv',u,hu',hn,he.trans he'.symm,?_,?_,ht⟩
  · simp only [Tiling.stack,he,he']
  simpa only [Tiling.stack,he'] using hb

end PMix.Columns.Partitions
