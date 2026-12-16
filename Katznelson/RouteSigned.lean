module
public import Katznelson.RouteKeys

/-! Exact count of each of the two designated keys, and the resulting integer sum, for a single move in either direction. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Hop
variable (r : Hop P A) (h : Ready A)

variable (b : Bool)

theorem wc (t : ℕ) : (r.line h b t).w.c = if t = r.i then signed b r.low else 0 := by
  by_cases he : t = r.i <;> simp [line,he,left,asleep,Carry.low,idle]

theorem xc (t : ℕ) : (r.line h b t).x.c = if t = r.l then signed b (r.high h) else 0 := by
  by_cases he : t = r.l <;> simp [line,he,right,hidden,Carry.high,idle]

theorem occurrence (t : ℕ) (z : Zone) :
    (r.line h b t).keys.count z =
    (if t = r.i then [(false,r.a)].count z else 0) +
      (if t = r.l then [(true,r.a)].count z else 0) := by
  rw [Rail.keys,List.count_append]
  congr 1
  · by_cases he : t = r.i <;> simp [line,he,left,asleep,Carry.low,idle]
  by_cases he : t = r.l <;> simp [line,he,right,hidden,Carry.high,idle]

theorem tally (E : Deck) {n : ℕ} (hr : r.l < n) (z : Zone) :
    (((r.line h b).tape E n).filterMap Place.key).count z =
      [(false,r.a),(true,r.a)].count z := by
  have hi := r.before.trans hr
  rw [Lineup.count]
  simp only [r.occurrence h b,sum_add_distrib,sum_ite_eq',mem_range,hr,hi,↓reduceIte]
  exact (List.count_append (l₁:=[(false,r.a)]) (l₂:=[(true,r.a)]) (a:=z)).symm

theorem integral (E : Deck) {n : ℕ} (hr : r.l < n) :
    displacement ((r.line h b).tape E n) = signed b (r.record h (E.D A)).d := by
  have hi := r.before.trans hr
  rw [Lineup.distance]
  simp only [Rail.delta,wc,xc,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
    mem_range,hr,hi,↓reduceIte,record]
  cases b <;> simp [signed,add_comm]

end Hop

end Katznelson.Routing
end
