module

public import PMix.Partitions

/-! # Recognition of occurrences by a single point of a later floor -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace PMix.Columns.Partitions

variable {A : Type*} (P : Partitions A) {p q s u v a : ℕ} {I J M : A} {x : ℝ}

theorem recognize (h : p ≤ q) (ha : a < P.h p I) (hv : v < P.h q J)
    (hx : x ∈ P.floor q J v) (hy : x ∈ P.floor p I a) :
    ∃ u, v = u+a ∧ P.embeds p q J u I := by
  obtain ⟨u,M,h₁,h₂,h₃,hs⟩ := P.span p q h J v hv
  have ht : v-u < P.h p M := by omega
  have he : x ∈ P.floor p M (v-u) := hs _ ht (by rwa [Nat.add_sub_of_le h₁])
  obtain ⟨rfl,he'⟩ := P.unique p _ _ _ _ ht ha x he hy
  exact ⟨u,by omega,h₃,hs⟩

def occ (p q : ℕ) (J I : A) :=
  (range (P.h q J)).filter fun v ↦ P.floor q J v ⊆ P.floor p I 0

theorem mem_occ (hv : v ∈ P.occ p q J I) : v < P.h q J :=
  mem_range.mp (mem_filter.mp hv).1

theorem embeds_occ (he : P.embeds p q J u I) : u ∈ P.occ p q J I :=
  mem_filter.mpr ⟨mem_range.mpr ((Nat.lt_add_of_pos_right (P.pos p I)).trans_le he.1),
    he.2 0 (P.pos p I)⟩

theorem occ_embeds (h : p ≤ q) (hv : v ∈ P.occ p q J I) : P.embeds p q J v I := by
  obtain ⟨x,hx⟩ := P.occupied q J v (P.mem_occ hv)
  obtain ⟨u,rfl,he⟩ := P.recognize h (P.pos p I) (P.mem_occ hv) hx ((mem_filter.mp hv).2 hx)
  exact he

theorem occ_of_point (h : p ≤ q) (hv : v < P.h q J)
    (hx : x ∈ P.floor q J v) (hy : x ∈ P.floor p I 0) : v ∈ P.occ p q J I := by
  obtain ⟨u,rfl,he⟩ := P.recognize h (P.pos p I) hv hx hy
  exact P.embeds_occ he

theorem occ_shift (h : p ≤ s) (he : P.embeds s q J u M) (hv : v < P.h s M) :
    u+v ∈ P.occ p q J I ↔ v ∈ P.occ p s M I := by
  have ht := (Nat.add_lt_add_left hv u).trans_le he.1
  obtain ⟨x,hx⟩ := P.occupied _ _ _ ht
  refine ⟨fun hh ↦ P.occ_of_point h hv (he.2 v hv hx) ((mem_filter.mp hh).2 hx),?_⟩
  intro hh
  exact mem_filter.mpr ⟨mem_range.mpr ht,(he.2 v hv).trans (mem_filter.mp hh).2⟩

end PMix.Columns.Partitions
