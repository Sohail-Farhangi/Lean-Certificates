module
public import Katznelson.RouteTape

/-! Attach the two signed coefficients to their designated places, leaving every other digit idle. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Hop
variable (r : Hop P A) (h : Ready A)

theorem answer : P.answer r.l = r.a := P.bit r.lt.le

def signed (b : Bool) (c : ℤ) := if b then -c else c

theorem abs_signed (b : Bool) (c : ℤ) : |signed b c| = |c| := by
  cases b <;> simp [signed]

def left (b : Bool) : Place :=
  Carry.low (V r.i) 1 (broad r.i) (signed b r.low) r.a
    (by decide) (by simpa using (margin r.i).1) (margin r.i).2
    (by rw [abs_signed]; exact r.valid_low.1)
    (by rw [abs_signed]; exact r.valid_low.2)

def right (b : Bool) : Place :=
  Carry.high (Q A r.l) (signed b (r.high h)) r.a
    (by rw [abs_signed]; exact (r.valid_high h).1)
    (by rw [abs_signed]; exact (r.valid_high h).2)

def asleep (t : ℕ) : Place :=
  idle (V t) _ (by have := margin t; omega)
    (quiet_low (by decide : (0:ℤ) < 1) (by have := margin t; omega) (margin t).2)

def hidden (P : Plan S) (A : Fleet) (t : ℕ) : Place :=
  idle (Q A t) _ (by have := q_large A t; omega)
    (quiet_high (q_large A t) (P.answer t))

def line (b : Bool) : Lineup P A := fun t =>
  { w := if t = r.i then r.left b else asleep t
    x := if t = r.l then r.right h b else hidden P A t
    wq := by split <;> first | subst t; rfl | rfl
    xq := by split <;> first | subst t; rfl | rfl
    wf := by split <;> first | subst t; rfl | rfl
    xf := by split; · subst t; rw [r.answer]; rfl
             rfl }

end Hop

end Katznelson.Routing
end
