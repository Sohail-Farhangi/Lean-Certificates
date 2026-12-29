module
public import Covers.HubCont
public import Covers.Glow
public import Covers.Gleam

/-! A dial drives all the masks and the high coordinate in a rank. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches Iris
open scoped Real Quaternion

open Routing
namespace UnitAt
variable {r : Specs} {t : ℕ} (A : UnitAt r t)

abbrev H := A.C.X × A.C.MasksAt
def dial : Dial A.H := Classical.choice (Routing.dial A.C.cycle)
abbrev point := Hub.addr A.dial.base
abbrev wt := Hub.level (Hub.N A.H)
abbrev face (u : A.H) := A.C.board u.1 u.2

abbrev Plug (t : ℕ) := Switches.Cell (rangeB t)
def hi (u : A.H) (w : ℝ) := dimmer w • taper (glow (A.face u)) (A.C.P u.1 u.2)
def gate (c : Plug t) (u : A.H) (w : ℝ) := bright w (Switches.port (A.face u c.1) c.2)

def hill (x : Torus) : Duo := fun b => A.hi (A.point x b) (A.wt x b)
def wire (x : Torus) (c : Plug t) : Duo := fun b => A.gate c (A.point x b) (A.wt x b)

theorem hill_cont : Continuous A.hill := by
  apply continuous_pi
  intro b
  apply Hub.cont A.dial.base b (f:=A.hi)
  · intro u
    simp [hi,dimmer,Switches.clip]
  intro u
  exact (clip_cont.comp ((continuous_const.mul continuous_id).sub continuous_const)).smul
    continuous_const

theorem wire_cont (c : Plug t) : Continuous fun x => A.wire x c := by
  apply continuous_pi
  intro b
  apply Hub.cont A.dial.base b (f:=A.gate c)
  · intro u
    simp [gate,bright,Switches.clip]
  intro u
  exact (clip_cont.comp (continuous_const.mul continuous_id)).smul continuous_const

theorem hill_bound (x : Torus) : Capped (A.hill x) := by
  intro b
  rw [hill,hi,dimmer,glow,norm_smul,Real.norm_of_nonneg (Switches.clip_mem _).1,
    taper_norm (Switches.clip_mem _).1]
  exact (mul_le_of_le_one_left (Switches.clip_mem _).1 (Switches.clip_mem _).2).trans
    (Switches.clip_mem _).2

theorem wire_bound (x : Torus) (c : Plug t) : Capped (A.wire x c) :=
  fun _ => bright_norm _ _

theorem hill_on {x : Torus} {b : Bool} (h : A.wt x b = 1)
    (hu : light (A.face (A.point x b)) = false) : ‖A.hill x b‖ = 1 := by
  rw [hill,hi,h,glow_on hu,dimmer,Switches.clip_one (by norm_num),one_smul,
    taper_norm zero_le_one]

theorem move (x : Torus) (u : A.H) (b : Bool) :
    A.point (x+Hub.token A.dial u) b = A.point x b + u ∧ A.wt (x+Hub.token A.dial u) b = A.wt x b :=
  Hub.moved _ _ _ _

end UnitAt

end Katznelson.Gears
end
