module
public import Covers.Weights

/-! Continuity of the scalar and pole data. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

variable {S : Set Profile} (t : ℕ) (p : S)

theorem conditional_cont :
    Continuous (uncurry (conditional (S:=S) t)) :=
  (biased_cont (question t)).comp
    (f := fun u : Settings × Ribbon S => (u.2.prob,u.1.2.2))
    ((Ribbon.prob_cont.comp continuous_snd).prodMk continuous_fst.snd.snd)

theorem profile_cont :
    Continuous (uncurry (profile t p)) :=
  (blend_cont p).comp
    (f := fun u : Settings × Ribbon S => (u.1.2.1,conditional t u.1 u.2))
    (continuous_fst.snd.fst.prodMk (conditional_cont t))

theorem pole_cont (v : Site) : Continuous (pole t p v) := by
  have h : Continuous (fun s : Settings => s.2.1.head) :=
    Bud.head_cont.comp continuous_snd.fst
  unfold pole
  split
  · exact h
  exact h.norm.smul continuous_const

theorem reset_cont (v : Site) : Continuous (reset p v) := by
  unfold reset
  split
  · exact (Bud.tail_cont.comp continuous_snd.fst).smul continuous_const
  exact continuous_const

end Katznelson.Answer
end
