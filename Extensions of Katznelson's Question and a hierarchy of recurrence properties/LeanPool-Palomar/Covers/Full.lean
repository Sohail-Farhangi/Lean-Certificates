module
public import Covers.Transfer

/-! Two-record and single-record guard alternatives. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion
open Filter

namespace Flow
variable {p : ℕ → Panel} {x y : Flow p} {n j : ℕ} {u : Option ℕ} {v : Socket}

theorem paired {v w : Socket} {l k : ℕ} (ht : SameTail x y)
    (a : Stroke x y false v l) (d : Stroke x y true w k) (hl : l < w.1)
    (hi : block w.2 = port v l) (hf : Full x false v l ∨ Full x true w k) :
    y.s 0 none = gear 0 * x.s 0 none := by
  have h : Isolated x y v l := fun _ hu => d.other_bus ht (by rw [hi]; exact hu)
  apply a.publish ht h
  rcases hf with hf|hf
  · exact a.blocked h hf
  apply a.injected ht h
  rw [← hi]
  exact d.recent ht hf hl.le

theorem single {l : ℕ} (ht : SameTail x y) (a : Stroke x y false v l)
    (d : ∀ t w, y.g t true w = x.g t true w) (hf : Full x false v l) :
    y.s 0 none = gear 0 * x.s 0 none := by
  have h : Isolated x y v l := fun u _ => ht.hush u (fun w _ t _ => d t w)
  exact a.publish ht h (a.blocked h hf)

end Flow

end Katznelson.Watch
end
