module

public import PMix.ColumnTiling
public import PMix.ColumnBlock

/-! # A common interface for refinement, nesting and disjointness of genuine floors -/
@[expose] public section
noncomputable section
open PMix.Tower PMix.Columns
open scoped Classical
namespace PMix.Columns

structure Partitions (A : Type*) where
  h : ℕ → A → ℕ
  pos : ∀ p I, 0 < h p I
  floor : ℕ → A → ℕ → Set ℝ
  occupied : ∀ p I u, u < h p I → (floor p I u).Nonempty
  unique : ∀ p I u J v, u < h p I → v < h p J →
    ∀ x ∈ floor p I u, x ∈ floor p J v → I = J ∧ u = v
  span : ∀ p q, p ≤ q → ∀ J v, v < h q J →
    ∃ u I, u ≤ v ∧ v < u + h p I ∧ u + h p I ≤ h q J ∧
      ∀ t < h p I, floor q J (u+t) ⊆ floor p I t

namespace Partitions
variable {A : Type*} (P : Partitions A) {p q : ℕ}

def embeds (p q : ℕ) (J : A) (u : ℕ) (I : A) :=
    u + P.h p I ≤ P.h q J ∧
      ∀ t < P.h p I, P.floor q J (u+t) ⊆ P.floor p I t

theorem label_eq {J I I' : A} {u : ℕ} (h : P.embeds p q J u I)
    (h' : P.embeds p q J u I') : I = I' := by
  have ht := P.pos p I
  have ht' := P.pos p I'
  obtain ⟨x,hx⟩ := P.occupied q J (u+0) (by have := h.1; omega)
  exact (P.unique p I 0 I' 0 ht ht' x (h.2 0 ht hx) (h'.2 0 ht' hx)).1

theorem tiles [Nonempty A] (h : p ≤ q) (J : A) :
    ∃ W : Tiling (P.h p) (P.h q J), ∀ u ∈ W.slots, P.embeds p q J u (W.label u) := by
  let s := (Finset.range (P.h q J)).filter fun u ↦ ∃ I, P.embeds p q J u I
  have hs : ∀ u ∈ s, ∃ I, P.embeds p q J u I := fun _ hu ↦ (Finset.mem_filter.mp hu).2
  choose! l hl using hs
  have hu : ∀ u ∈ s, u + P.h p (l u) ≤ P.h q J := fun _ hu ↦ (hl _ hu).1
  refine ⟨⟨s,l,hu,?_,?_⟩,hl⟩
  · intro v hv
    obtain ⟨u,I,hu₁,hu₂,hu₃,he⟩ := P.span p q h J v hv
    have hmem : u ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hu₁.trans_lt hv),
      I,hu₃,he⟩
    refine ⟨u,hmem,v-u,?_,by omega⟩
    rw [P.label_eq (hl u hmem) (show P.embeds p q J u I from ⟨hu₃,he⟩)]
    omega
  intro u hu' v hv a ha b hb he
  obtain ⟨x,hx⟩ := P.occupied q J (u+a) ((Nat.add_lt_add_left ha u).trans_le (hu u hu'))
  have h₀ := (hl u hu').2 a ha hx
  rw [he] at hx
  have hh := (P.unique p _ a _ b ha hb x h₀ ((hl v hv).2 b hb hx)).2
  omega

def tile [Nonempty A] (h : p ≤ q) (J : A) := Classical.choose (P.tiles h J)

theorem tile_embeds [Nonempty A] (h : p ≤ q) (J : A) {u : ℕ}
    (hu : u ∈ (P.tile h J).slots) : P.embeds p q J u ((P.tile h J).label u) :=
  (Classical.choose_spec (P.tiles h J)) u hu

end Partitions
end PMix.Columns
