module
public import Covers.GFlow

/-! A single active socket in a bundle, and propagation from a fixed tail. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion
open Filter

namespace Flow
variable {p : ℕ → Panel} {x y : Flow p} {n j : ℕ} {u : Option ℕ} {v : Socket}

def SameTail (x y : Flow p) := ∀ᶠ t in atTop, y.s t = x.s t

theorem SameTail.fixed (h : SameTail x y) (hl : ∀ t ≥ n, y.line t u = x.line t u) :
    y.s n (main u) = x.s n (main u) := by
  apply tailwards (P := fun t => y.s t (main u) = x.s t (main u))
  · exact Filter.Eventually.mono h fun _ he => congrFun he _
  intro t ht he
  rw [y.output,x.output,he,hl t ht]

theorem SameTail.route (h : SameTail x y) (hn : n ≤ j)
    (hl : ∀ t ≥ n, t ≠ j → y.line t u = x.line t u) {i : Fin (width j)}
    (he : ∀ b, b ≠ i → y.line j u b = x.line j u b)
    (hr : y.line j u i = tooth j * x.line j u i) :
    y.s n (main u) = gear n * x.s n (main u) := by
  have hs := h.fixed (u:=u) (n:=j+1) (fun t ht => hl t (by omega) (by omega))
  apply backwards (P := fun t => y.s t (main u) = gear t * x.s t (main u)) (b:=j) _ _ hn
  · rw [x.output,y.output,hs,← mul_assoc]
    exact congrArg (· * p j (main u)) ((pack j).fuse_right 1 _ hr he)
  intro t ht hj h'
  rw [x.output,y.output,h',drop_eq,hl t ht hj.ne,← mul_assoc]
  exact congrArg (· * p t (main u)) ((pack t).fuse_left 1 _ _)

theorem arm_rotate {b : Bool} (he : y.arm n b v = tooth n * x.arm n b v) :
    y.s n (channel b v) = gear n * x.s n (channel b v) := by
  rw [y.value,x.value,he,← mul_assoc]
  exact congrArg (· * p n (channel b v)) ((pack n).fuse_left 1 _ _)

theorem arm_eq {b : Bool} (he : y.arm n b v = x.arm n b v) :
    y.s n (channel b v) = x.s n (channel b v) := by rw [y.value,x.value,he]

theorem arm_fill {b : Bool} (hg : y.g n b v = (x.g n b v).act (tip n) 1)
    (he : (x.g n b v).tail = 0) : y.arm n b v = tooth n * x.arm n b v := by
  unfold arm branch
  rw [hg]
  exact feed_full _ _ _ _ _ he

end Flow

end Katznelson.Watch
end
