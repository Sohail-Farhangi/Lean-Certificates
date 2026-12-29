module
public import Covers.GStroke

/-! The continuing early channel is unchanged at its endpoint. A full guard can erase any later change. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion
open Filter

namespace Flow
variable {p : ℕ → Panel} {x y : Flow p} {n j : ℕ} {u : Option ℕ} {v : Socket}

variable {l : ℕ}

def Isolated (x y : Flow p) (v : Socket) (l : ℕ) :=
  ∀ u, u ≠ port v l → Quiet x y u

theorem Isolated.ignore (h : Isolated x y v l) {t : ℕ} (ht : t+1 ≠ l) :
    y.s (t+1) (bus (port v (t+1))) = x.s (t+1) (bus (port v (t+1))) :=
  h _ (fun he => ht (port_eq he).2) _

theorem Stroke.blocked (s : Stroke x y false v l) (h : Isolated x y v l)
    (hf : Full x false v l) :
    y.arm v.1 false v = tooth v.1 * x.arm v.1 false v := by
  obtain ⟨t,ht,hl,hf⟩ := hf
  exact advance ht (fun j hj hj' => s.root j hj (hj'.trans hl))
    (fun _ _ _ h' => h.ignore (by omega)) (arm_fill (s.root t ht hl) hf)

theorem Stroke.unchanged (ht : SameTail x y) (s : Stroke x y false v l)
    (h : Isolated x y v l) : y.s l (channel false v) = x.s l (channel false v) :=
  arm_eq (ht.still s.endAt (fun _ _ hi => h.ignore (by omega)))

end Flow

end Katznelson.Watch
end
