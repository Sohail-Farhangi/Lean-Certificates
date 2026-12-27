module
public import Revision.ZMRoom

/-! The bounded part of the Hilbert closure is an algebra with the same annihilators. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable [IsProbabilityMeasure μ] (A : Subalgebra ℝ (B μ))

def full : Subalgebra ℝ (B μ) :=
  ((room A).comap (B.lin μ)).toSubalgebra (entry A A.one_mem)
    (fun x y hx hy => show (x*y).vec ∈ room A by
      rw [← B.times_vec]; exact close_mul A hx hy)

theorem full_iff (x : B μ) : x ∈ full A ↔ x.vec ∈ room A := Iff.rfl
theorem full_le : A ≤ full A := fun _ ha => entry A ha
theorem full_test {x : B μ} (hx : x ∈ full A)
    (z : B μ) (h : ∀ a ∈ A, (B.state μ).m (a*z) = 0) :
    (B.state μ).m (x*z) = 0 := by
  rw [← B.inner]
  have hc : IsClosed {u : E μ | ⟪u,z.vec⟫ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact into A hc (fun a ha => (a.inner z).trans (h a ha)) hx
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
