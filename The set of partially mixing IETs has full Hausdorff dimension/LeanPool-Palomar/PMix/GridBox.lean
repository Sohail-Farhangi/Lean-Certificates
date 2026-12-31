module

public import PMix.GridRows
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Counting possible lattice corrections in a gap -/
@[expose] public section
noncomputable section
open Finset PMix.Wedge
open scoped Classical
namespace PMix.Window

variable {k : ℕ} {x y : Row k} {r : ℝ}

def gridBox (x : Row k) (r : ℝ) : Finset (Row k) :=
  (univ : Finset (Fin k → Set.Icc (-⌊r⌋) ⌊r⌋)).image
    (fun a ↦ x + integerRow (fun i ↦ (a i).val))

theorem mem_gridBox (h : Grid (y-x)) (hr : ‖y-x‖ ≤ r) : y ∈ gridBox x r := by
  obtain ⟨a,ha⟩ := h
  have he (i) : a i ∈ Set.Icc (-⌊r⌋) ⌊r⌋ := by
    have hi := (abs_entry (y-x) i).trans hr
    rw [ha,integerRow,← Int.cast_abs] at hi
    exact abs_le.mp (Int.le_floor.mpr hi)
  exact mem_image.mpr ⟨fun i ↦ ⟨a i,he i⟩,mem_univ _,by
    change x + integerRow a = y
    rw [← ha]; abel⟩

theorem gridBox_card (x : Row k) (hr : 0 ≤ r) :
    ((gridBox x r).card : ℝ) ≤ (2*r + 1)^k := by
  unfold gridBox
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  have h : -⌊r⌋ ≤ ⌊r⌋ + 1 := by have := Int.floor_nonneg.mpr hr; omega
  have he := congrArg (Int.cast : ℤ → ℝ) (Int.card_fintype_Icc_of_le _ _ h)
  push_cast at he
  linarith only [he,Int.floor_le r]

end PMix.Window
