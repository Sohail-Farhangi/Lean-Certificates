module
public import Covers.Offset
public import Covers.Subtract

/-! Actual placement of vertices. Coordinate one drives the finite dial and two the signed low phase. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Gears.UnitAt Routing Loom Stages Spin

variable {r : Specs} {S : Set Profile} {P : Plan S} {A : Factory r}

def spot (P : Plan S) (A : Factory r) (n i : ℕ) (x : (A (Routing.start n+i)).C.X)
    (v : LabelAt P A n i) (t : ℕ) : Torus := by
  classical
  exact if t = Routing.start n+i then (A (Routing.start n+i)).north x
    else if h : takes P n i t then
      (A t).east (Routing.slot h.2.1) (v.2 ⟨⟨t,h.1⟩,h.2⟩)
    else 0

def lone (i : ℕ) : Deck := fun t j =>
  if t = i ∧ j = 2 then -root (Answer.common i).val else 0

def tape (P : Plan S) (A : Factory r) : Program P A where
  low := lone
  bound i t h := funext fun j => ite_eq_right (fun he => by have := he.1; omega)
  place n i x v t j := if j = 1 then spot P A n i x v t else 0

def diff (s : Jump P A) (t : ℕ) := spot P A s.n s.i s.y s.w t - spot P A s.n s.i s.x s.v t

theorem tape_addr (s : Jump P A) (t : ℕ) : (tape P A).move s t 1 = diff s t := by
  cases h : s.bit <;> simp [Program.move,tape,sign,h,lone,diff]

theorem tape_small (s : Jump P A) (t : ℕ) :
    (tape P A).move s t 2 = (interval s).script.lo t • root (Answer.common t).val := by
  by_cases he : t = s.i
  · subst t
    cases h : s.bit <;>
      simp [Program.move,tape,sign,h,lone,Interval.script,interval,Interval.i,Answer.Path.route]
  cases h : s.bit <;>
    simp [Program.move,tape,sign,h,lone,Interval.script,interval,Interval.i,Answer.Path.route,he]

def quiet (d : Dial) := ∀ j ≥ 3, d j = 0
theorem tape_quiet (s : Jump P A) (t : ℕ) : quiet ((tape P A).move s t) := by
  intro j hj
  have hn : j ≠ 1 := by omega
  have hm : j ≠ 2 := by omega
  cases h : s.bit <;> simp [Program.move,tape,sign,h,lone,hn,hm]

end Katznelson.Eleven
end
