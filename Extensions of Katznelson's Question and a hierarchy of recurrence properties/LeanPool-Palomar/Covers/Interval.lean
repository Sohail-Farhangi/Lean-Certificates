module
public import Covers.Recast
public import Covers.Route

/-! An interval carries its signed phase instructions and the socket that can interrupt them. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion
open Routing

structure Interval where
  v : Socket
  l : ℕ
  bit : Bool
  lt : v.1 < l
  role : Routing.role l = v.1

namespace Interval
variable (a : Interval)
abbrev i := a.v.1
abbrev script := Answer.Path.route a.i a.l a.bit

def armed (t : ℕ) := a.i ≤ t ∧ t < a.l
def within (t : ℕ) := a.i ≤ t ∧ t ≤ a.l

def paintGate (t : ℕ) (g : Gates) : Gates := by
  classical
  exact fun b v => if a.armed t ∧ b = a.bit ∧ v = a.v then
    (g b v).act (tip t) 1 else g b v

theorem lo_out {t : ℕ} (h : ¬a.within t) : a.script.lo t = 0 := by
  have hh : t ≠ a.i := fun e => h ⟨e.ge,e.le.trans a.lt.le⟩
  simp [script,Answer.Path.route,hh]

theorem hi_out {t : ℕ} (h : ¬a.within t) : a.script.hi t = 0 := by
  have hh : t ≠ a.l := fun e => h ⟨a.lt.le.trans e.ge,e.le⟩
  simp [script,Answer.Path.route,hh]

theorem gate_out {t : ℕ} (h : ¬a.within t) (g : Gates) :
    a.paintGate t g = g := by
  have hh : ¬a.armed t := fun h' => h ⟨h'.1,h'.2.le⟩
  funext b v
  simp [paintGate,hh]

def clear (t : ℕ) (g : Gates) := a.armed t → (g a.bit a.v).tail ≠ 0

variable {S : Set Profile}
def ready (p : S) (t : ℕ) (c : Raw) :=
  a.armed t → p.val (ask a.i) ≠ a.bit → (c.2 a.bit a.v).tail ≠ 0 → c.1.2.1.tail = 0

end Interval

end Katznelson.Stages
end
