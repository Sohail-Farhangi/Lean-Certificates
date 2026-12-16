module
public import Katznelson.RouteLine

/-! Adding the digits back together: the place values, the displacement and the tags satisfy exact finite sum identities. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Lineup
variable (u : Lineup P A) (E : Deck)

def tape := concat (fun t => (u t).chunk E)

theorem length (n : ℕ) : extent (u.tape E n) = E.D A n := by
  induction n with
  | zero => simp [tape,concat,extent,Deck.D]
  | succ n ih =>
    change extent (u.tape E n ++ (u n).chunk E) = _
    rw [span_add,ih,Rail.rad,Deck.D]
    push_cast
    rfl

theorem distance (n : ℕ) : displacement (u.tape E n) =
    ∑ t ∈ range n, (E.D A t:ℤ) * (u t).delta := by
  induction n with
  | zero => simp [tape,concat,displacement]
  | succ n ih =>
    change displacement (u.tape E n ++ (u n).chunk E) = _
    rw [shift_add,ih,u.length,Rail.amount,sum_range_succ]

theorem labels (n : ℕ) (a : ℤ) :
    Carry.total (u.tape E n) a = stamps P A E n (E.digits A a) := by
  induction n with
  | zero => simp [tape,concat,Carry.total,stamps]
  | succ n ih =>
    change Carry.total (u.tape E n ++ (u n).chunk E) a = _
    rw [price_add,ih,u.length,Rail.charge,stamps,stamps,sum_range_succ]

theorem count (n : ℕ) (z : Zone) :
    ((u.tape E n).filterMap Place.key).count z =
      ∑ t ∈ range n, (u t).keys.count z := by
  induction n with
  | zero => simp [tape,concat]
  | succ n ih =>
    change ((u.tape E n ++ (u n).chunk E).filterMap Place.key).count z = _
    rw [List.filterMap_append,List.count_append,ih,Rail.note,sum_range_succ]

theorem exact_digits {n : ℕ} {a b : ℤ} (he : b = a + displacement (u.tape E n))
    (h : Direct (u.tape E n) a) (t : ℕ) (ht : t < n) :
    (E.digits A b).w t = (E.digits A a).w t + (u t).w.c ∧
    (E.digits A b).x t = (E.digits A a).x t + (u t).x.c ∧
    (E.digits A b).d t = (E.digits A a).d t := by
  have v := follow_rank (A:=fun t => (u t).chunk E) (direct_for _ he h) ht
  apply (u t).trace
  rw [← u.length E t]
  exact v

end Lineup

end Katznelson.Routing
end
