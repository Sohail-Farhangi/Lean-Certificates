module
public import Covers.OrbitSpin

/-! There is no need to select directions measurably: the finite mean estimates are pointwise. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

open Belief
open Answer (Site test)
open scoped Quaternion
variable {S : Set Profile}

def assemble (x : State S) (f : Site → Spin) : Locks
  | .inl none => x.1.2
  | .inl (some i) => f i
  | .inr i => x.2 i

theorem acts_on (x : State S) : ∃ u : Locks, paint u (bare (prob x)) = x := by
  choose v hv using fun i => polar (x.1.1.lane i)
  refine ⟨assemble x v,Prod.ext (Prod.ext (Subtype.ext (Prod.ext rfl
    (funext fun i => ?_))) ?_) (funext fun i => ?_)⟩
  · change Real.sqrt (x.1.1.prob.mass (test i)) • (1:ℍ) * (v i).val = x.1.1.lane i
    rw [← x.1.1.rule,Real.sqrt_sq (norm_nonneg _)]
    exact hv i
  · exact one_mul _
  · exact one_mul _

theorem all_spins (x : State S) :
    ∃ u : Locks, ∀ k, paint k x = paint (u*k) (bare (prob x)) := by
  obtain ⟨u,hu⟩ := acts_on x
  exact ⟨u,fun k => (congrArg (paint k) hu.symm).trans (paint_twice u k _)⟩

end Katznelson.Eleven.Refreshing
end
