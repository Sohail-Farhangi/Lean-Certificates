module
public import Covers.Blend

/-! Compact state space of answer amplitudes with a common underlying probability. -/
@[expose] public section
noncomputable section
namespace Katznelson.Answer
open Set Topology Filter Function TopologicalSpace Spin Iris Routing Belief Belief.Law
open scoped Quaternion

abbrev Site := ℕ × Bool
abbrev Threads := Site → ℍ
def test (v : Site) := bit (ask v.1) v.2

def valid {S : Set Profile} (x : Law S × Threads) :=
  ∀ v, ‖x.2 v‖^2 = x.1.mass (test v)
abbrev Ribbon (S : Set Profile) := {x : Law S × Threads // valid x}

namespace Ribbon
variable {S : Set Profile}
abbrev prob (x : Ribbon S) := x.val.1
abbrev lane (x : Ribbon S) := x.val.2
theorem rule (x : Ribbon S) (v : Site) : ‖x.lane v‖^2 = x.prob.mass (test v) := x.property v

theorem prob_cont : Continuous (prob (S:=S)) := continuous_subtype_val.fst
theorem lanes_cont : Continuous (lane (S:=S)) := continuous_subtype_val.snd
theorem lane_cont (v : Site) : Continuous (fun x : Ribbon S => x.lane v) :=
  (continuous_apply _).comp lanes_cont

instance compact : CompactSpace (Ribbon S) := by
  apply (isCompact_iff_compactSpace (s:={x : Law S × Threads | valid x})).mp
  have hc : IsCompact {x : Threads | ∀ v, x v ∈ Metric.closedBall (0:ℍ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  refine ((isCompact_univ (X:=Law S)).prod hc).of_isClosed_subset ?_ ?_
  · have he : {x : Law S × Threads | valid x} =
        ⋂ v, {x : Law S × Threads | ‖x.2 v‖^2 = x.1.mass (test v)} := by ext; simp [valid]
    rw [he]
    exact isClosed_iInter fun v => isClosed_eq
      (((continuous_apply v).comp continuous_snd).norm.pow 2) ((Law.eval _).comp continuous_fst)
  intro x hx
  refine ⟨trivial,fun v => ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have hh := (hx v).le.trans (x.1.bound _).2
  nlinarith

def flat (μ : Law S) : Ribbon S := ⟨(μ,fun v => Real.sqrt (μ.mass (test v)) • (1:ℍ)),by
  intro v
  change ‖Real.sqrt (μ.mass (test v)) • (1:ℍ)‖^2 = _
  rw [sq_smul,norm_one,one_pow,mul_one,Real.sq_sqrt (μ.bound _).1]
  ⟩

theorem flat_cont : Continuous (flat (S:=S)) :=
  (continuous_id.prodMk (continuous_pi fun v =>
    (Law.eval (test v)).sqrt.smul (continuous_const (y:=(1:ℍ))))).subtype_mk _

instance nonempty [Nonempty S] : Nonempty (Ribbon S) :=
  ⟨flat (Law.point (Classical.arbitrary _))⟩

end Ribbon
end Katznelson.Answer
end
