module
public import Covers.Together
public import Covers.Scale

/-! The single zero rule, even if several local guards are full. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion
open Routing

variable {S : Set Profile} {P : Choice S} {k : ℕ → Locks} {x y : Strip P k}
namespace Interval
variable {a d : Interval}
open Eleven.Charts (quarter)
theorem guard_zero : gear 0 = quarter := twist_one 4
theorem answer_zero : twist (order 0).val 1 = quarter := twist_one 4

theorem alone (ha : a.Correct P) (hz : a.bit = false) (ht : x.Same y)
    (he : ∀ t, a.Fits (P t) t (x.c t) (y.c t)) :
    y.view.1 = quarter * x.view.1 ∨ y.view.2 = x.view.2 := by
  by_cases h : a.Lit x
  · left
    have hs := guard_cert (a:=a) (x:=x) (y:=y)
      (fun t w => congrFun (congrFun (he t).1 a.bit) w)
    unfold Lit at h
    rw [hz] at hs h
    have hh : ∀ t w, y.G.g t true w = x.G.g t true w := by
      intro t w
      change (y.c t).2 true w = _
      rw [(he t).1]
      simp [paintGate,hz,Strip.G]
    rw [← guard_zero]
    exact Flow.single ht.G hs hh h
  right
  have hd := cert ha h (fun t => (he t).2.1)
  have hr : x.D.Runs y.D a.script := fun t => (he t).2.2 (Lit.clearAt h t)
  have hh := (hd.correct hr ht.D 0).answer
  rw [show a.script.root 0 = 0 by simp [script,Answer.Path.route,hz],twist_zero,one_mul] at hh
  exact hh

end Interval

end Katznelson.Stages
end
