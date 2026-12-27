module
public import Revision.ZMMult
public import Revision.ZMState

/-! The Hilbert closure and the algebra of its bounded elements. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ]
def room (A : Subalgebra ℝ (B μ)) := (A.toSubmodule.map (B.lin μ)).topologicalClosure
variable (A : Subalgebra ℝ (B μ))
theorem roomClosed : IsClosed (room A : Set (E μ)) := isClosed_closure
instance roomComplete : CompleteSpace (room A) :=
  (roomClosed A).isComplete.completeSpace_coe
theorem entry {x : B μ} (hx : x ∈ A) : x.vec ∈ room A :=
  Submodule.le_topologicalClosure _ ⟨x,hx,rfl⟩
theorem into {K : Set (E μ)} (hk : IsClosed K) (h : ∀ x ∈ A, B.vec x ∈ K) :
    (room A : Set (E μ)) ⊆ K := by
  apply closure_minimal _ hk
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

theorem stays {x : B μ} (hx : x ∈ A) {v : E μ} (hv : v ∈ room A) :
    x.times v ∈ room A := by
  have hi := into A ((roomClosed A).preimage x.times.continuous) (by
    intro y hy
    rw [Set.mem_preimage,B.times_vec]
    exact entry A (A.mul_mem hx hy))
  exact hi hv

theorem close_mul {x : B μ} (hx : x.vec ∈ room A) {v : E μ} (hv : v ∈ room A) :
    x.times v ∈ room A := by
  have hi := into A ((roomClosed A).preimage x.times.continuous) (by
    intro y hy
    rw [Set.mem_preimage,B.times_vec,mul_comm,← B.times_vec]
    exact stays A hy hx)
  exact hi hv
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
