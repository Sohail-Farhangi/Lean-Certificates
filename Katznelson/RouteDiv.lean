module
public import Katznelson.RouteColor

/-! Facts about the low, structural and randomizing place values. All divisions are Euclidean, including at negative sites. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit
variable {S : Set Profile} {P : Plan S} {A : Fleet}
namespace Deck
variable (E : Deck) (A : Fleet)

theorem divisors (t : ℕ) : E.D A t ∣ E.splitAt A t ∧
    E.splitAt A t ∣ E.endAt A t ∧ E.endAt A t ∣ E.D A (t+1) :=
  ⟨dvd_mul_right ..,dvd_mul_right ..,by rw [E.next]; exact dvd_mul_right ..⟩

theorem divides {i t : ℕ} (hi : i ≤ t) : E.D A i ∣ E.D A t := by
  induction t, hi using Nat.le_induction with
  | base => exact dvd_refl _
  | succ t _ ih => rw [D]; exact dvd_mul_of_dvd_left ih _

theorem higher {d e : ℕ} {a b : ℤ} (hd : d ∣ e) (hx : a/(d:ℤ) = b/(d:ℤ)) :
    a/(e:ℤ) = b/(e:ℤ) := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.cast_mul,← Int.ediv_ediv_of_nonneg (Nat.cast_nonneg d),hx,Int.ediv_ediv_of_nonneg
    (Nat.cast_nonneg d)]

theorem periodic {d v l : ℕ} (hd : 0 < d) (h : d*v ∣ l) (x : ℤ) :
    raw d v (x+l) = raw d v x := by
  obtain ⟨k,rfl⟩ := h
  rw [raw,raw,Nat.cast_mul,Nat.cast_mul,mul_assoc,Int.add_mul_ediv_left _ _ (by omega),
    Int.add_mul_emod_self_left]

end Deck

end Katznelson.Routing
end
