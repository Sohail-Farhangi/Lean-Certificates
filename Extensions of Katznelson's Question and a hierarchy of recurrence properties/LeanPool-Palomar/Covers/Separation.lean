module
public import Covers.Alone

/-! Separated pair rule and decoding of the low-coordinate lag on the same trajectory. -/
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

theorem separate (ha : a.Correct P) (hd : d.Correct P) (h : Pair a d) (ht : x.Same y)
    (he : ∀ t, Tests a d (P t) t (x.c t) (y.c t)) :
    y.view.1 = quarter * x.view.1 ∨ y.view.2 = quarter * x.view.2 := by
  by_cases hf : a.Lit x ∨ d.Lit x
  · left
    obtain ⟨hp,hq⟩ := h.both he
    unfold Lit at hf
    rw [h.earlier,h.later] at hf
    rw [h.earlier] at hp
    rw [h.later] at hq
    rw [← guard_zero]
    exact Flow.paired ht.G hp hq h.sep h.matchBand hf
  right
  obtain ⟨ha',hd'⟩ := not_or.mp hf
  have hf := cert ha ha' (fun t => by
    intro hh
    have hu := he t
    rw [Tests,ite_eq_left hh.2.le] at hu
    exact hu.2.1 hh)

  have hg := cert hd hd' (fun t => by
    intro hh
    have hu := he t
    rw [Tests,ite_eq_right (not_le.mpr (h.sep.trans_le hh.1))] at hu
    exact hu.2.1 hh)
  have hh := ((hf.plus hg).correct (h.run he ha' hd') ht.D 0).answer
  have ht' : (a.script.plus d.script).root 0 = 1 := by
    simp [script,Answer.Path.route,Script.plus,h.earlier,h.later]
  rw [ht',answer_zero] at hh
  exact hh

theorem lagRead {i : ℕ} (ht : x.Same y) (he : x.D.Delay y.D i)
    (hg : ∀ t, (y.c t).2 = (x.c t).2)
    (h : (prob (x.z i)).mass (Answer.test (i,false)) = 0) :
    y.view.1 = x.view.1 ∧ y.view.2 = quarter⁻¹ * x.view.2 := by
  have hd := he.detect ht.D h
  have hi : twist (order 0).val (-1) = quarter⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← answer_zero,← twist_add,neg_add_cancel,twist_zero]
  rw [hi] at hd
  refine ⟨?_,hd⟩
  have hh (t : ℕ) : y.G.s t = x.G.s t := by
    apply Watch.tailwards (P:=fun t => y.G.s t = x.G.s t) ht.G
    intro t _ ih
    funext j
    rw [y.G.recurs,x.G.recurs,ih,show y.G.g t = x.G.g t from hg t]
  exact congrFun (hh 0) none

end Interval

end Katznelson.Stages
end
