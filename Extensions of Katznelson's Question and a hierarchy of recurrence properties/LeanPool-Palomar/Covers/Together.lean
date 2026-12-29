module
public import Covers.Fits

/-! Two disjoint intervals touch different families of guard inputs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion
open Routing

variable {S : Set Profile} {P : Choice S} {k : ℕ → Locks} {x y : Strip P k}

namespace Interval

variable {a d : Interval}

structure Pair (a d : Interval) : Prop where
  earlier : a.bit = false
  later : d.bit = true
  sep : a.l < d.i
  matchBand : Gears.block d.v.2 = Watch.port a.v a.l

def Tests (a d : Interval) (p : S) (t : ℕ) (c e : Raw) :=
  if t ≤ a.l then a.Fits p t c e else d.Fits p t c e

theorem Pair.both (h : Pair a d)
    (he : ∀ t, Tests a d (P t) t (x.c t) (y.c t)) :
    Flow.Stroke x.G y.G a.bit a.v a.l ∧ Flow.Stroke x.G y.G d.bit d.v d.l := by
  constructor
  · apply guard_cert
    intro t w
    have ht := he t
    unfold Tests at ht
    split at ht
    · rw [ht.1]
    rename_i h'
    rw [ht.1,a.gate_out (fun hh => h' hh.2)]
    simp [paintGate,h.earlier,h.later]
  apply guard_cert
  intro t w
  have ht := he t
  unfold Tests at ht
  split at ht
  · rename_i h'
    rw [ht.1,d.gate_out (fun hh => (h'.trans_lt h.sep).not_ge hh.1)]
    simp [paintGate,h.earlier,h.later]
  rw [ht.1]

theorem Pair.run (h : Pair a d) (he : ∀ t, Tests a d (P t) t (x.c t) (y.c t))
    (ha : ¬ a.Lit x) (hd : ¬ d.Lit x) : x.D.Runs y.D (a.script.plus d.script) := by
  intro t
  change (y.c t).1 = change t _ _ (x.c t).1
  have ht := he t
  unfold Tests at ht
  simp only [Script.plus,Pi.add_apply]
  split at ht
  · rename_i h'
    have hh : ¬d.within t := fun hh => (h'.trans_lt h.sep).not_ge hh.1
    rw [d.lo_out hh,d.hi_out hh,add_zero,add_zero]
    exact ht.2.2 (Lit.clearAt ha _)
  rename_i h'
  have hh : ¬a.within t := fun hh => h' hh.2
  rw [a.lo_out hh,a.hi_out hh,zero_add,zero_add]
  exact ht.2.2 (Lit.clearAt hd _)

end Interval
end Katznelson.Stages
end
