module
public import Witness.NoCarry
/-! From binary words to a one-dimensional tile. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset

variable {h A N : ℕ} {l : ℕ → Mask} {E : Block}

def moveBy (A N h : ℕ) (l : ℕ → Mask) (E : Block) :=
  pack (base A N) (maskAdvance h l E)
def steps (A N h : ℕ) (l : ℕ → Mask) (δ : ℝ) : Set ℕ :=
  moveBy A N h l '' Retained l δ N

theorem move_pos (h : ℕ) (l : ℕ → Mask) (ha : 0 < A) (he : E.Nonempty) :
    0 < moveBy A N h l E := by
  refine pack_pos ?_ (width_pos _) (lt_of_lt_of_le (by decide : 0 < 2) (base_ge ha N))
  intro j
  exact sum_pos (fun i _ => by unfold digit; omega) he

theorem move_lt (h : ℕ) (l : ℕ → Mask) (ha : 0 < A) (hs : E ⊆ range N) :
    moveBy A N h l E < (base A N)^width h := by
  apply pack_bound
  intro j
  have hle := maskAdvance_le h l hs j
  unfold base
  omega

def bitAt (h A N n : ℕ) : Bit := majorityBit (h := h) (bits (base A N) (width h) n)

def Works (l : ℕ → Mask) (δ : ℝ) (N : ℕ) (G : Finset (Word h)) : Prop :=
  ∀ E ∈ Retained l δ N, ∀ x ∈ G, ∀ y : Word h,
    (∀ j, y j = x j + (lab l E).val j.val) → majorityBit y = majorityBit x + 1

theorem change_bit {δ : ℝ} {G : Finset (Word h)} (ha : 0 < A) (hw : Works l δ N G)
    {x : Word h} (hx : x ∈ G) (t : Copies h A) (he : E ∈ Retained l δ N) :
    bitAt h A N (entry N (x,t) + moveBy A N h l E) = bitAt h A N (entry N (x,t)) + 1 := by
  have hb : 0 < base A N := lt_of_lt_of_le (by decide : 0 < 2) (base_ge ha N)
  have hx' : ∀ i, start x t i < base A N :=
    fun i => (start_less x t i).trans_le (Nat.le_add_right _ _)
  change bitAt h A N (pack (base A N) (start x t) + pack (base A N) (maskAdvance h l E)) =
    bitAt h A N (pack (base A N) (start x t)) + 1
  unfold bitAt
  rw [← pack_add,bits_pack hb (no_carry x t he.1 l),bits_pack hb hx']
  simp only [Pi.add_apply,Nat.cast_add,start_bits,maskAdvance_bits]
  exact hw _ he _ hx _ (fun _ => rfl)

def tile {δ : ℝ} {G : Finset (Word h)} (ha : 0 < A) (hw : Works l δ N G) : Tile where
  len := (base A N)^width h
  bound := (base_ge ha N).trans (by simpa using Nat.pow_le_pow_right (show 0 < base A N from lt_of_lt_of_le (by decide : 0 < 2) (base_ge ha N)) (show 1 ≤ width h from width_pos _))
  moves := steps A N h l δ
  small := by
    rintro _ ⟨E,he,rfl⟩
    exact ⟨move_pos _ _ ha he.2.1,move_lt _ _ ha he.1⟩
  bit := bitAt h A N
  good := (G ×ˢ (univ : Finset (Copies h A))).image (entry N)
  inside := by
    intro n hn
    obtain ⟨⟨x,t⟩,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (pack_bound (B := base A N) fun i =>
      (start_less x t i).trans_le (Nat.le_add_right _ _))
  flip := by
    intro n hn
    obtain ⟨⟨x,t⟩,hx,rfl⟩ := mem_image.mp hn
    rintro _ ⟨E,he,rfl⟩
    refine ⟨?_,change_bit ha hw (mem_product.mp hx).1 t he⟩
    change pack (base A N) (start x t) + pack (base A N) (maskAdvance h l E) < _
    rw [← pack_add]
    exact pack_bound (no_carry x t he.1 l)

theorem tile_count {δ : ℝ} {G : Finset (Word h)} (ha : 0 < A) (hw : Works l δ N G) :
    (tile ha hw).good.card = G.card * A^width h := by
  change ((G ×ˢ (univ : Finset (Copies h A))).image (entry N)).card = _
  rw [card_image_of_injOn (entry_injective _).injOn,card_product,card_univ]
  simp [Copies,Cell]
end Witness
