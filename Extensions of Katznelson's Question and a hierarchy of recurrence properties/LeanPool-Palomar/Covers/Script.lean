module
public import Covers.FinalTurn
public import Covers.GFlow

/-! Linear bookkeeping on the answer side. The zero-reset support condition is stable under sums. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

abbrev Choice (S : Set Profile) := ℕ → S
abbrev Locks := ℕ → Site → Spin
abbrev EndLocks := ℕ → Spin

variable {S : Set Profile} {P : Choice S} {r : Locks} {q : EndLocks}

structure Path (P : Choice S) (r : Locks) (q : EndLocks) where
  cfg : ℕ → Settings
  x : ℕ → Ribbon S
  d : ℕ → Spin
  prob : ∀ t, (x t).prob = profile t (P t) (cfg t) (x (t+1))
  amp : ∀ t v, (x t).lane v = (bank t (P t) (cfg t) (x (t+1))).lane v * (r t v).val
  tail : ∀ t, d t = out t (P t) (cfg t) (x (t+1)) (d (t+1)) * q t

structure Script where
  lo : ℕ → ℤ
  hi : ℕ → ℤ
  dv : ℕ → Site → ℤ
  root : ℕ → ℤ

def Script.plus (a b : Script) : Script :=
  ⟨a.lo+b.lo,a.hi+b.hi,a.dv+b.dv,a.root+b.root⟩

namespace Path
variable (x y : Path P r q) (a : Script)
structure Exact : Prop where
  high : ∀ t v, a.dv t v = a.dv (t+1) v + spark t (P t) v (a.hi t)
  stop : ∀ t (v : Site), v.1 ≤ t → a.dv t v = 0 ∨ reset (P t) v (x.cfg t) = 0
  low : ∀ t, a.lo t + a.dv t (t,true) = a.dv t (t,false)
  result : ∀ t, a.root t = a.dv t (t,false) + a.root (t+1)
  done : ∀ᶠ t in atTop, (∀ v, a.dv t v = 0) ∧ a.root t = 0

def SameTail := ∀ᶠ t in atTop, y.x t = x.x t ∧ y.d t = x.d t

def Runs := ∀ t, y.cfg t = change t (a.lo t) (a.hi t) (x.cfg t)

variable {x y a} {b : Script}

theorem Exact.plus (h : x.Exact a) (g : x.Exact b) : x.Exact (a.plus b) := by
  constructor
  · intro t v
    simp only [Script.plus,Pi.add_apply]
    rw [h.high t v,g.high t v]
    unfold spark
    split <;> abel
  · intro t v hv
    simp only [Script.plus,Pi.add_apply]
    rcases h.stop t v hv with hh|hh
    · rcases g.stop t v hv with hg|hg
      · left; rw [hh,hg,add_zero]
      exact Or.inr hg
    exact Or.inr hh
  · intro t
    simp only [Script.plus,Pi.add_apply]
    linarith [h.low t,g.low t]
  · intro t
    simp only [Script.plus,Pi.add_apply]
    linarith [h.result t,g.result t]
  filter_upwards [h.done,g.done] with t ha hb
  simp only [Script.plus,Pi.add_apply,ha.1,ha.2,hb.1,hb.2,add_zero,and_self,implies_true]

end Path

end Katznelson.Answer
end
