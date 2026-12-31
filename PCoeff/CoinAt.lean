module

public import PCoeff.CoinStock

/-! # Aligned occurrences after a fixed initial delay -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Coin
open PMix.Fixed.Pressure Real
open scoped Classical
variable {ι : Type*} {n m l r N j d : ℕ} {E F U : Set (List ι)} (G : Gauge ι)

variable (v : List ι)


def slot (N j : ℕ) := N + v.length*j

def occurs (p : ℕ) : Set (List ι) := {w | (w.drop p).take v.length = v}

def clean (N j : ℕ) : Set (List ι) := {w | ∀ i < j, w ∉ occurs v (slot v N i)}

theorem slot_next (N j) : slot v N (j+1) = slot v N j + v.length := by
  unfold slot
  rw [Nat.mul_succ,Nat.add_assoc]

theorem hit (x y : List ι) (hx : x.length = m) : x ++ (v ++ y) ∈ occurs v m := by
  subst m
  simp [occurs]

theorem clean_past {x : List ι} (hx : x ∈ clean v N j)
    (hl : x.length = slot v N j) (y : List ι) : x ++ y ∈ clean v N j := by
  intro i hi he
  apply hx i hi
  have hm : slot v N i + v.length ≤ x.length := by
    rw [← slot_next,hl]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
  change ((x ++ y).drop _).take _ = v at he
  rw [List.drop_append_of_le_length (by omega : slot v N i ≤ x.length),
    List.take_append_of_le_length (by rw [List.length_drop]; omega : v.length ≤ (x.drop (slot v N i)).length)] at he
  exact he

end Coin

end PMix.Fixed
