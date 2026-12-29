module
public import Covers.Combined
public import Covers.Laser
public import Katznelson.RouteCount

/-! Allocation of disjoint full blocks of bands for all eligible restrictions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Switches Routing
open scoped ENNReal

def width (i : ℕ) := (i+1)*q i
def rangeB (t : ℕ) (i : Slot t) := width i.val

def pick (i u : ℕ) : Fin (q i) → Fin (width i) := fun b =>
  ⟨min i u * q i + b.val, by
    have h := Nat.mul_le_mul_right (q i) (min_le_left i u)
    unfold width
    rw [Nat.succ_mul]
    omega⟩

theorem pick_mono (i u : ℕ) : StrictMono (pick i u) :=
  fun _ _ h => Nat.add_lt_add_left h _

def block {i : ℕ} (b : Fin (width i)) := b.val / q i

theorem block_pick {i u : ℕ} (h : u ≤ i) (b : Fin (q i)) : block (pick i u b) = u := by
  dsimp [block,pick]
  rw [min_eq_right h, add_comm, Nat.add_mul_div_right _ _ (NeZero.pos _), Nat.div_eq_of_lt b.isLt,
    zero_add]

def tag (i l : ℕ) (b : Fin (width i)) := Nat.pair (Nat.pair i b.val) l

theorem tag_injective {i l i' l' : ℕ} {b : Fin (width i)} {c : Fin (width i')}
    (he : tag i l b = tag i' l' c) : i = i' ∧ b.val = c.val ∧ l = l' := by
  unfold tag at he
  simp only [Nat.pair_eq_pair] at he
  tauto

end Katznelson.Gears
end
