module
public import Covers.StageCont

/-! Two checked recursions extracted from one trajectory of the coupled update. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion

variable {S : Set Profile}
def see (z : State S) : Spin × Spin := (z.2 none,z.1.2)

theorem see_cont : Continuous (see (S:=S)) :=
  ((continuous_apply none).comp continuous_snd).prodMk continuous_fst.snd

structure Strip (P : Choice S) (k : ℕ → Locks) where
  c : ℕ → Raw
  z : ℕ → State S
  eqn : ∀ t, z t = stage t (P t) (c t,k t) (z (t+1))

namespace Strip
variable {P : Choice S} {k : ℕ → Locks} (x : Strip P k)

def view := see (x.z 0)

def G : Flow (fun t => guard (k t)) where
  g := fun t => (x.c t).2
  s := fun t => (x.z t).2
  recurs t v := congrFun (congrArg Prod.snd (x.eqn t)) v

def D : Answer.Path P (fun t => answer (k t)) (fun t => top (k t)) where
  cfg := fun t => (x.c t).1
  x := fun t => (x.z t).1.1
  d := fun t => (x.z t).1.2
  prob t := congrArg prob (x.eqn t)
  amp t v := congrArg (fun z : State S => z.1.1.lane v) (x.eqn t)
  tail t := congrArg (fun z : State S => z.1.2) (x.eqn t)

def Same (x y : Strip P k) := ∀ᶠ t in atTop, y.z t = x.z t

theorem Same.G {x y : Strip P k} (h : x.Same y) : x.G.SameTail y.G :=
  Filter.Eventually.mono h fun _ he => congrArg Prod.snd he

theorem Same.D {x y : Strip P k} (h : x.Same y) : x.D.SameTail y.D :=
  Filter.Eventually.mono h fun _ he =>
    ⟨congrArg (fun z : State S => z.1.1) he,congrArg (fun z : State S => z.1.2) he⟩

end Strip

end Katznelson.Stages
end
