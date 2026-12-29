module
public import Covers.Shield
public import Covers.Across

/-! Differences of two position codes induce the prescribed finite translation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Palette Probes Spin FiniteRotation Switches Iris
open scoped Real Quaternion

open Routing
namespace UnitAt
variable {r : Specs} {t : ℕ} (A : UnitAt r t)

theorem slide (u v : A.H) (x : Torus) (b : Bool) :
    let y := (Hub.token A.dial v - Hub.token A.dial u) + x
    A.point y b = A.point x b + (v-u) ∧ A.wt y b = A.wt x b := by
  dsimp only
  rw [show Hub.token A.dial v - Hub.token A.dial u + x =
    x - Hub.token A.dial u + Hub.token A.dial v by abel]
  obtain ⟨ha,hb⟩ := A.move (x-Hub.token A.dial u) u b
  rw [sub_add_cancel] at ha hb
  rw [(A.move _ v b).1,(A.move _ v b).2,ha,hb]
  exact ⟨by abel,rfl⟩

def north (u : A.C.X) := Hub.token A.dial (u,0)
def east (i : Routing.Slot t) (u : A.C.Y i) := Hub.token A.dial (0,Pi.single i u)

theorem north_arc {u v : A.C.X} (h : A.C.G u v) (x : Torus) :
    A.Arc x (A.north v - A.north u + x) := by
  intro b
  obtain ⟨hu,hv⟩ := A.slide (u,0) (v,0) x b
  refine ⟨?_,hv⟩
  rw [Across,north,north,hu]
  simp only [Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,sub_zero,add_zero,and_true]
  simpa only [sub_add_cancel,show (A.point x b).1 - u + v = (A.point x b).1 + (v-u) by abel]
    using A.C.cayley _ _ ((A.point x b).1-u) h

theorem east_rise {c : Plug t} {u v : A.C.Y c.1}
    (h : ∃ w, v = u + (A.C.data c.1).step c.2 w) (x : Torus) :
    A.Rise c x (A.east c.1 v - A.east c.1 u + x) := by
  obtain ⟨w,rfl⟩ := h
  intro b
  refine ⟨(A.slide _ _ x b).2,?_⟩
  let k := (A.C.data c.1).step c.2 w
  rw [east,east,(A.slide (0, Pi.single c.1 u) (0, Pi.single c.1 (u+k)) x b).1]
  simp only [Prod.fst_add,Prod.fst_sub,sub_zero,add_zero,true_and,face,Prod.snd_add,Prod.snd_sub]
  apply A.C.vertical (i:=c.1) (b:=c.2) (v:=w)
  · simp [k]
  intro j hj
  simp [Pi.single_eq_of_ne hj]

end UnitAt

end Katznelson.Gears
end
