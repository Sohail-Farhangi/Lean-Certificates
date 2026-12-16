module
public import Katznelson.CarryDials

/-! A place carries a specified coefficient and a color function. The condition on a designated place must hold even with an incoming ±1. -/
@[expose] public section
noncomputable section
namespace Katznelson.Carry
open Finset

abbrev UnitCarry := {z : ℤ // |z| ≤ 1}
def clear : UnitCarry := ⟨0,by simp⟩

def Jump.out (x : Jump) : UnitCarry :=
  ⟨x.carry,by rw [abs_le]; have := x.options; omega⟩

def Valid (z : Zone) (x : Jump) (g : Tags) : Prop :=
  if z.1 then
    2000 ≤ x.q ∧ 40 < |x.e| ∧ g = highTag x.q z.2 x.v - highTag x.q z.2 x.u
  else
    ∃ d : Address, d.move = x ∧ (if z.2 then d.heavy else d.light) ∧
      g = lowTag x.q d.lo d.hi x.v - lowTag x.q d.lo d.hi x.u

structure Pulse where
  key : Zone
  x : Jump
  g : Tags
  good : Valid key x g

def taps (l : List Pulse) : Tags := (l.map Pulse.g).sum

def Keys (l : List Zone) : Prop :=
  (∃ b : Bool, l.Perm [(false,b),(true,b)]) ∨
    l.Perm [(false,false),(true,false),(false,true),(true,true)]

theorem taps_perm {l t : List Pulse} (e : l.Perm t) : taps l = taps t :=
  (e.map Pulse.g).sum_eq

def Charges (x : Jump) (f : ℤ → Tags) (op : Option Zone) : Prop :=
  ∀ z, op = some z → Valid z x (f x.v - f x.u)

structure Place where
  q : ℤ
  c : ℤ
  f : ℤ → Tags
  key : Option Zone
  small : 100*(|c|+1) < q
  quiet : Quiet q f
  idle : key = none → c = 0
  charges : ∀ x : Jump, x.q = q → |x.e - c| ≤ 1 → Charges x f key

namespace Place
variable (d : Place)

theorem pos : 0 < d.q := lt_of_le_of_lt (by positivity) d.small

def jump (a : ℤ) (i : UnitCarry) : Jump where
  q := d.q
  u := a%d.q
  v := (a+(d.c+i.val))%d.q
  e := d.c+i.val
  carry := (a+(d.c+i.val))/d.q - a/d.q
  ux := Int.emod_nonneg _ d.pos.ne'
  uy := Int.emod_lt_of_pos _ d.pos
  vx := Int.emod_nonneg _ d.pos.ne'
  vy := Int.emod_lt_of_pos _ d.pos
  add := by
    rw [Int.emod_def, Int.emod_def]
    ring
  size := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add le_rfl i.property)) (by decide)) d.small

def pulse (a : ℤ) (i : UnitCarry) (z : Zone) (hz : d.key = some z) : Pulse :=
  ⟨z,d.jump a i,d.f (d.jump a i).v - d.f (d.jump a i).u,
    d.charges _ rfl (by simpa only [jump,add_sub_cancel_left] using i.property) z hz⟩

end Place

end Katznelson.Carry
end
