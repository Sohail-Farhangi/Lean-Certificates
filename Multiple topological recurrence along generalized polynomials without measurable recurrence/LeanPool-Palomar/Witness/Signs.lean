module
public import Witness.Mask

/-! Finite Rademacher sums. No independence is taken as a hypothesis:
pairing words differing in one coordinate proves the moment recursions. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset
def sign (x : Bit) : ℝ := if x = 0 then 1 else -1

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact .inl rfl
  · exact .inr rfl
@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]
theorem sign_sq (x : Bit) : sign x ^ 2 = 1 := by
  rcases bit_cases x with rfl|rfl <;> norm_num
@[simp] theorem abs_sign (x : Bit) : |sign x| = 1 := by
  rcases bit_cases x with rfl|rfl <;> simp
theorem sign_add (x y : Bit) : sign (x+y) = sign x * sign y := by
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;>
    simp [show (1:Bit)+1 = 0 by decide]

variable {I : Type} [DecidableEq I]
def score (S : Finset I) (x : I → Bit) : ℝ := ∑ i ∈ S, sign (x i)
def switchAt (i : I) : (I → Bit) ≃ (I → Bit) :=
  Equiv.addRight (fun j => if j = i then 1 else 0)

theorem score_switch {S : Finset I} {i : I} (hi : i ∉ S) (x : I → Bit) :
    score (insert i S) (switchAt i x) = score S x - sign (x i) := by
  have e : score S (switchAt i x) = score S x := by
    apply sum_congr rfl
    intro j hj
    have hn : j ≠ i := fun e => hi (e ▸ hj)
    simp [switchAt,hn]
  change (∑ j ∈ insert i S, sign (switchAt i x j)) = _
  rw [sum_insert hi,show (∑ j ∈ S, sign (switchAt i x j)) = score S x from e]
  simp [switchAt,sign_add]
  ring

theorem score_insert {S : Finset I} {i : I} (hi : i ∉ S) (x : I → Bit) :
    score (insert i S) x = score S x + sign (x i) := by
  simp [score,hi,add_comm]

end Witness
