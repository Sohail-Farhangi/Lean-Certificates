module
public import Covers.Splice

/-! The guard recursion as a single map on a compact product. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion

def branch (t : ℕ) (g : Gates) (x : Panel) (b : Bool) (v : Socket) :=
  feed (inside t) (g b v) (rest t x b v)

def tap (t : ℕ) (g : Gates) (x : Panel) (u : Option ℕ) (i : Fin (width t)) : Spin :=
  match u with
  | none => branch t g x false ⟨t,i⟩
  | some j => if block i = j then branch t g x true ⟨t,i⟩ else 1

def main (u : Option ℕ) : Key := u.map Sum.inl

def relay (t : ℕ) (g : Gates) (x : Panel) (u : Option ℕ) :=
  (pack t).fuse (drop t (x (main u))) (tap t g x u)

def step (t : ℕ) (g : Gates) (x : Panel) : Panel
  | none => relay t g x none
  | some (.inl u) => relay t g x (some u)
  | some (.inr (b,v)) => (pack t).fuse (branch t g x b v) (fun _ => 1)

@[simp] theorem step_channel (t : ℕ) (g : Gates) (x : Panel) (b : Bool) (v : Socket) :
    step t g x (channel b v) = (pack t).fuse (branch t g x b v) (fun _ => 1) := rfl

@[simp] theorem step_main (t : ℕ) (g : Gates) (x : Panel) (u : Option ℕ) :
    step t g x (main u) = relay t g x u := by cases u <;> rfl

end Katznelson.Watch
end
