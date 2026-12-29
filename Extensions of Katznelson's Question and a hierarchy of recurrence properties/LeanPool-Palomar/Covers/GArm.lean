module
public import Covers.GRoute

/-! An unchanged branch and a branch carrying a turn, including a partially active local input. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion
open Filter

namespace Flow
variable {p : ℕ → Panel} {x y : Flow p} {n j : ℕ} {u : Option ℕ} {v : Socket}

theorem SameTail.still (h : SameTail x y) {b : Bool}
    (he : ∀ t ≥ n, y.g t b v = x.g t b v)
    (hz : b = false → ∀ t ≥ n, y.s (t+1) (bus (port v (t+1))) =
      x.s (t+1) (bus (port v (t+1)))) :
    y.arm n b v = x.arm n b v := by
  have hh : ∀ t ≥ n, y.s (t+1) (channel b v) = x.s (t+1) (channel b v) →
      y.arm t b v = x.arm t b v := by
    intro t ht eq
    unfold arm branch
    rw [he t ht]
    cases b
    · simp only [rest,Bool.false_eq_true,ite_false,hz rfl t ht,eq]
    simp only [rest,ite_true,eq]

  apply hh n le_rfl
  refine tailwards (P := fun t => y.s t (channel b v) = x.s t (channel b v))
    (Filter.Eventually.mono h fun _ e => congrFun e _) ?_
  intro t ht ih
  exact arm_eq (hh t (by omega) ih)

theorem advance {b : Bool} (hn : n ≤ j)
    (he : ∀ t ≥ n, t < j → y.g t b v = (x.g t b v).act (tip t) 1)
    (hz : b = false → ∀ t ≥ n, t < j → y.s (t+1) (bus (port v (t+1))) =
      x.s (t+1) (bus (port v (t+1))))
    (hj : y.arm j b v = tooth j * x.arm j b v) :
    y.arm n b v = tooth n * x.arm n b v := by
  apply backwards (P:=fun t => y.arm t b v = tooth t * x.arm t b v) hj _ hn
  intro t ht h' ih
  have eq := arm_rotate ih
  unfold arm branch
  rw [he t ht h']
  have hrest : rest t (y.s (t+1)) b v =
      twist (tip t).val 1 * rest t (x.s (t+1)) b v := by
    cases b
    · simp only [rest,Bool.false_eq_true,ite_false,hz rfl _ ht h',eq,splice_left]
    simp only [rest,ite_true,eq,roll_eq]
  rw [hrest]
  exact feed_turn _ _ _ _

end Flow

end Katznelson.Watch
end
