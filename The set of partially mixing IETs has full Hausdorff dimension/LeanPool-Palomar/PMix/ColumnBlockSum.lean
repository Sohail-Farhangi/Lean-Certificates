module

public import PMix.RowColumns

/-! # Occurrence sets for blocks of consecutive floors -/
@[expose] public section
noncomputable section
open PMix.Tower PMix.Sampling Finset
open scoped Classical
namespace PMix.Columns.Partitions

variable {A : Type*} (P : Partitions A) {p q s u v a : ℕ} {I J M : A}

def block (p q l : ℕ) (J I : A) :=
    ((P.occ p q J I) ×ˢ range l).image fun w ↦ w.1 + w.2

theorem block_lt (hp : p ≤ q) {l : ℕ} (hl : l ≤ P.h p I)
    (hu : u ∈ P.block p q l J I) : u < P.h q J := by
  obtain ⟨⟨v,b⟩,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨hv,hb⟩ := mem_product.mp hv
  exact (Nat.add_lt_add_left ((mem_range.mp hb).trans_le hl) v).trans_le
    (P.occ_embeds hp hv).1

theorem block_sum {G : Type*} [AddCommMonoid G] (hp : p ≤ q) {l : ℕ} (hl : l ≤ P.h p I)
    (J : A) (f : ℕ → G) :
    ∑ v ∈ P.block p q l J I, f v =
      ∑ u ∈ P.occ p q J I, ∑ a ∈ range l, f (u+a) := by
  unfold block
  rw [sum_image, sum_product]
  rintro ⟨u,a⟩ hu ⟨v,b⟩ hv he
  obtain ⟨hu,ha⟩ := mem_product.mp hu
  obtain ⟨hv,hb⟩ := mem_product.mp hv
  have ha' := (mem_range.mp ha).trans_le hl
  have hb' := (mem_range.mp hb).trans_le hl
  have ht := (Nat.add_lt_add_left ha' u).trans_le (P.occ_embeds hp hu).1
  obtain ⟨x,hx⟩ := P.occupied q J _ ht
  have hx' := (P.occ_embeds hp hu).2 _ ha' hx
  change u+a = v+b at he
  rw [he] at hx
  have hh : a = b := (P.unique _ _ _ _ _ ha' hb' x hx' ((P.occ_embeds hp hv).2 _ hb' hx)).2
  exact Prod.ext (by dsimp; omega) hh

end PMix.Columns.Partitions
