module
public import Katznelson.RouteSigned

/-! Overlay a forward record and a later reversed record on disjoint intervals. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Hop
variable (r : Hop P A) (h : Ready A)

variable (s : Hop P A)

def both : Lineup P A :=
  fun t => if t ≤ r.l then r.line h false t else s.line h true t

theorem both_w (e : r.l < s.i) (t : ℕ) : (r.both h s t).w.c =
    (if t = r.i then r.low else 0) - (if t = s.i then s.low else 0) := by
  have := r.before
  rw [both]
  split
  · rw [wc,ite_eq_right (show t ≠ s.i by omega),sub_zero]
    rfl
  rw [wc,ite_eq_right (show t ≠ r.i by omega)]
  split <;> simp [signed]

theorem both_x (e : r.l < s.i) (t : ℕ) : (r.both h s t).x.c =
    (if t = r.l then r.high h else 0) - (if t = s.l then s.high h else 0) := by
  have := s.before
  rw [both]
  split
  · rw [xc,ite_eq_right (show t ≠ s.l by omega),sub_zero]
    rfl
  rw [xc,ite_eq_right (show t ≠ r.l by omega)]
  split <;> simp [signed]

theorem double_keys (e : r.l < s.i) (t : ℕ) (z : Zone) :
    (r.both h s t).keys.count z =
      (r.line h false t).keys.count z + (s.line h true t).keys.count z := by
  have hr := r.before
  have hs := s.before
  rw [both]
  split
  · rw [s.occurrence,ite_eq_right (show t ≠ s.i by omega),
      ite_eq_right (show t ≠ s.l by omega),zero_add,add_zero]
  rw [r.occurrence,ite_eq_right (show t ≠ r.i by omega),
    ite_eq_right (show t ≠ r.l by omega),zero_add,zero_add]

theorem ordered (e : r.l < s.i) (hne : r.a ≠ s.a) (E : Deck) {n : ℕ} (hs : s.l < n) :
    Keys (((r.both h s).tape E n).filterMap Place.key) := by
  have hr := (e.trans s.before).trans hs
  right
  apply List.Perm.trans (l₂:=[(false,r.a),(true,r.a)] ++ [(false,s.a),(true,s.a)])
  · apply List.perm_iff_count.mpr
    intro z
    rw [Lineup.count,List.count_append,← r.tally h false E hr,← s.tally h true E hs,
      Lineup.count,Lineup.count,← sum_add_distrib]
    exact sum_congr rfl (fun t _ => r.double_keys h s e t z)
  generalize r.a = a at hne ⊢
  generalize s.a = b at hne ⊢
  cases a <;> cases b <;> first | contradiction | exact List.Perm.refl _ |
    exact List.perm_append_comm

theorem difference (e : r.l < s.i) (E : Deck) {n : ℕ} (hs : s.l < n) :
    displacement ((r.both h s).tape E n) =
      (r.record h (E.D A)).d - (s.record h (E.D A)).d := by
  have hr := (e.trans s.before).trans hs
  have a := r.integral h false E hr
  have b := s.integral h true E hs
  rw [sub_eq_add_neg,← show displacement ((r.line h false).tape E n) =
    (r.record h (E.D A)).d from a,← show displacement ((s.line h true).tape E n) =
      -(s.record h (E.D A)).d from b,Lineup.distance,Lineup.distance,
      Lineup.distance,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [Rail.delta,Rail.delta,Rail.delta,both_w _ _ _ e,both_x _ _ _ e,wc,xc,wc,xc]
  have signmove (p : Prop) [Decidable p] (z : ℤ) :
      (if p then -z else 0) = -(if p then z else 0) := by split <;> simp
  simp only [signed,Bool.false_eq_true,↓reduceIte,signmove]
  ring

end Hop

end Katznelson.Routing
end
