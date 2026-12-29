module
public import Covers.GArm

/-! Single-branch motions, including their endpoint and supporting band. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion
open Filter

namespace Flow
variable {p : ℕ → Panel} {x y : Flow p} {n j : ℕ} {u : Option ℕ} {v : Socket}

/-- The gate on the moving branch is turned even when only partially active. -/
structure Stroke (x y : Flow p) (b : Bool) (v : Socket) (l : ℕ) : Prop where
  longer : v.1 < l
  root : ∀ t ≥ v.1, t < l → y.g t b v = (x.g t b v).act (tip t) 1
  endAt : ∀ t ≥ l, y.g t b v = x.g t b v
  other : ∀ w, w ≠ v → ∀ t ≥ w.1, y.g t b w = x.g t b w

def Full (x : Flow p) (b : Bool) (v : Socket) (l : ℕ) :=
  ∃ t, v.1 ≤ t ∧ t < l ∧ (x.g t b v).tail = 0

def Quiet (x y : Flow p) (u : ℕ) := ∀ t, y.s t (bus u) = x.s t (bus u)

theorem SameTail.hush (h : SameTail x y) (u : ℕ)
    (he : ∀ w : Socket, block w.2 = u → ∀ t ≥ w.1, y.g t true w = x.g t true w) :
    Quiet x y u := by
  intro t
  apply h.fixed (u:=some u)
  intro j _
  funext i
  simp only [line,tap]
  split
  · rename_i hi
    exact h.still (v:=⟨j,i⟩) (he ⟨j,i⟩ hi) (by simp)
  rfl

theorem Stroke.other_bus {l : ℕ} (h : SameTail x y) (s : Stroke x y true v l)
    {u : ℕ} (hu : u ≠ block v.2) : Quiet x y u := by
  apply h.hush
  intro w hw
  exact s.other _ (fun e => hu (hw.symm.trans (congrArg (fun z : Socket => block z.2) e)))

end Flow

end Katznelson.Watch
end
