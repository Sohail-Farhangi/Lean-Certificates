module
public import Katznelson.RouteDiv

/-! The single step at a low place does not reach the structural digit whenever that low digit is below its last value. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit
variable {S : Set Profile} {P : Plan S} {A : Fleet}
namespace Deck
variable (E : Deck) (A : Fleet)

theorem raise (i : ℕ) (a : ℤ) (hv : (E.digits A a).w i + 1 < V i) :
    (E.digits A (a+E.D A i)).w i = (E.digits A a).w i + 1 ∧
    (a+E.D A i)/(E.splitAt A i:ℤ) = a/(E.splitAt A i:ℤ) := by
  have hd := E.pos A i
  have hq : (a+E.D A i)/(E.D A i:ℤ) = a/(E.D A i:ℤ)+1 := by
    simpa using Int.add_mul_ediv_left a 1 (show (E.D A i:ℤ) ≠ 0 by omega)
  let y := a/(E.D A i:ℤ)
  have hh : 0 ≤ y%V i := Int.emod_nonneg _ (by have := v_pos i; omega)
  change y%V i + 1 < V i at hv
  constructor
  · change (a+E.D A i)/(E.D A i:ℤ)%V i = _
    rw [hq,Int.add_emod,Int.emod_eq_of_lt (a:=1) (b:=V i) (by decide) (by omega),
      Int.emod_eq_of_lt (by omega) hv]
    rfl
  rw [← (E.split A _ i).1,← (E.split A a i).1,hq,add_comm (a/(E.D A i:ℤ)) 1]
  exact no_carry (v_pos i) 1 y (by unfold badEnd; omega)

end Deck

end Katznelson.Routing
end
