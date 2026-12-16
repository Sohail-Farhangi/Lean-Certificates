module
public import Katznelson.RouteRadix

/-! A line of signed commands. The ticket, radices and marks at a place are fixed; only the increment and the two optional keys vary. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

structure Rail (P : Plan S) (A : Fleet) (t : ℕ) where
  w : Place
  x : Place
  wq : w.q = V t
  xq : x.q = Q A t
  wf : w.f = lowTag (V t) 1 (broad t)
  xf : x.f = highTag (Q A t) (P.answer t)

abbrev Lineup (P : Plan S) (A : Fleet) := ∀ t, Rail P A t

namespace Rail
variable {t : ℕ} (r : Rail P A t) (E : Deck)

def chunk := [r.w,r.x,idle _ _ (E.long t) (E.slow t)]
def keys := r.w.key.toList ++ r.x.key.toList
def delta := r.w.c + (V t:ℤ) * r.x.c

theorem rad : extent (r.chunk E) = (V t:ℤ) * (Q A t * (E.F t:ℤ)) := by
  simp only [chunk,idle,extent,r.wq,r.xq,mul_one]

theorem amount : displacement (r.chunk E) = r.delta := by
  simp only [chunk,idle,displacement,r.wq,mul_zero,add_zero,delta]

theorem note : (r.chunk E).filterMap Place.key = r.keys := by
  simp [chunk,idle,keys,List.filterMap_cons]
  cases r.w.key <;> cases r.x.key <;> simp

theorem charge (a : ℤ) : Carry.total (r.chunk E) (a/(E.D A t:ℤ)) =
    Routing.ink P A E (E.digits A a) t := by
  simp only [chunk,Carry.total,idle,r.wq,r.xq,r.wf,r.xf,(E.split A a t).1,
    (E.split A a t).2,add_zero]
  rfl

theorem trace {a b : ℤ}
    (h : Follow (r.chunk E) (a/(E.D A t:ℤ)) (b/(E.D A t:ℤ))) :
    (E.digits A b).w t = (E.digits A a).w t + r.w.c ∧
    (E.digits A b).x t = (E.digits A a).x t + r.x.c ∧
    (E.digits A b).d t = (E.digits A a).d t := by
  simp only [chunk,Follow,idle,r.wq,r.xq,(E.split A a t).1,(E.split A b t).1,
    (E.split A a t).2,(E.split A b t).2,add_zero,and_true] at h
  exact h

end Rail

end Katznelson.Routing
end
