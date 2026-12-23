module
public import Witness.Prepare
/-! Two successive phases of the periodic placement rule. -/
@[expose] public section
noncomputable section
namespace Witness.Tower
open Finset

theorem flat_aligned (T : Tile) (r : ℕ) (h : 12 * T.len ≤ r) :
    Aligned (flat T) T r T.len := by
  let L := T.len
  have hL : 0 < L := lt_of_lt_of_le (by decide) T.bound
  let q := r / (3*L)
  let I := grid (3*L) (range q) (range L)
  let J := I.image (· + L)
  have hc : I.card = q*L := by
    unfold I
    rw [grid_card (range_mono (show L ≤ 3*L by omega)),card_range,card_range]
  have hd : J.card = I.card := card_image_of_injective _ (add_left_injective L)
  have hk : r ≤ 128 * I.card := by
    have h₁ := Nat.mod_lt r (show 0 < 3*L by omega)
    have h₂ : r % (3 * L) + (3*L)*q = r := Nat.mod_add_div _ _
    rw [show 3*L*q = 3*(q*L) by ring] at h₂
    change 12 * L ≤ r at h
    omega
  have hm (i) (hi : i ∈ I) :
      i+L+L < r ∧ (flat T).e i = 0 ∧ (flat T).e (i+L) = 0 ∧ (flat T).e (i+L+L) = 1 := by
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb⟩ := mem_product.mp ha
    change a ∈ range q at ha
    have hb' : b < L := mem_range.mp hb
    dsimp only
    constructor
    · rw [add_assoc,add_assoc]
      exact (grid_bound (mem_range.mp ha) (show b+(L+L) < 3*L by omega)).trans_le
        (Nat.mul_div_le r (3*L))
    have he : (3*L*a+b)/L = 3*a := by
      rw [show 3*L*a = L*(3*a) by ring,Nat.mul_add_div hL,Nat.div_eq_of_lt hb',add_zero]
    simp only [flat,← show L = T.len from rfl,Nat.add_div_right _ hL,he]
    split_ifs <;> omega
  have he (i) : T.color (i+L) - T.color i = 0 := by simp [Tile.color,L]
  refine ⟨0,I,J,hk,by rwa [hd],?_,?_⟩
  · intro i hi
    obtain ⟨h₁,h₂,h₃,_⟩ := hm i hi
    exact ⟨(Nat.le_add_right _ _).trans_lt h₁,he i,h₂,h₃⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨h₁,_,h₂,h₃⟩ := hm i hi
    exact ⟨h₁,he _,h₂,h₃⟩
end Witness.Tower
