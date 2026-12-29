module
public import Covers.Interval
public import Covers.Allowance

/-! Rankwise comparison hypotheses. The high signal is unrestricted at a full interruption. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion
open Routing

variable {S : Set Profile} {P : Choice S} {k : ℕ → Locks}

namespace Interval
variable (a : Interval)

def Fits (p : S) (t : ℕ) (c d : Raw) : Prop :=
  d.2 = a.paintGate t c.2 ∧ a.ready p t c ∧
    (a.clear t c.2 → d.1 = change t (a.script.lo t) (a.script.hi t) c.1)

theorem Fits.outside {t : ℕ} {p : S} {c : Raw} (h : ¬a.within t) :
    a.Fits p t c c := by
  refine ⟨(a.gate_out h _).symm,fun ha => (h ⟨ha.1,ha.2.le⟩).elim,fun _ => ?_⟩
  rw [a.lo_out h,a.hi_out h,unchanged]

def Correct (P : Choice S) := (P a.l).val (ask a.i) = a.bit

def Lit (x : Strip P k) := Watch.Flow.Full x.G a.bit a.v a.l

variable {a} {x y : Strip P k}

theorem Lit.clearAt (h : ¬a.Lit x) (t : ℕ) : a.clear t (x.c t).2 :=
  fun h' e => h ⟨t,h'.1,h'.2,e⟩

theorem cert (h : a.Correct P) (hn : ¬a.Lit x)
    (hs : ∀ t, a.ready (P t) t (x.c t)) : x.D.Exact a.script :=
  Answer.Path.Safe.exact a.lt a.role h (fun t ht hl hd =>
    hs t ⟨ht,hl⟩ hd (Lit.clearAt hn t ⟨ht,hl⟩))

theorem guard_cert (h : ∀ t w, (y.c t).2 a.bit w = a.paintGate t (x.c t).2 a.bit w) :
    Watch.Flow.Stroke x.G y.G a.bit a.v a.l := by
  refine ⟨a.lt,?_,?_,?_⟩
  · intro t ht hl
    exact (h t a.v).trans (ite_eq_left ⟨⟨ht,hl⟩,rfl,rfl⟩)
  · intro t ht
    exact (h t a.v).trans (ite_eq_right (fun hh => ht.not_gt hh.1.2))
  intro w hw t _
  exact (h t w).trans (ite_eq_right (fun hh => hw hh.2.2))

end Interval

end Katznelson.Stages
end
