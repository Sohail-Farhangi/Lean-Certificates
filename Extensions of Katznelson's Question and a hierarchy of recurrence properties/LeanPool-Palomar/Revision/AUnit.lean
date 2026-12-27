module
public import Revision.ACenter

/-! An orthogonal representation of the integers and the ordinary invariant projection. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Powers (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  A : ℤ → E →ₗᵢ[ℝ] E
  zero : ∀ x, A 0 x = x
  add : ∀ i j x, A (i+j) x = A i (A j x)

namespace Powers
variable (U : Powers E)

def fixed : Submodule ℝ E :=
  LinearMap.ker ((U.A 1).toLinearMap - LinearMap.id)

theorem mem (x : E) : x ∈ U.fixed ↔ U.A 1 x = x := sub_eq_zero

theorem all {x : E} (hx : x ∈ U.fixed) (i : ℤ) : U.A i x = x := by
  have hh (n : ℕ) : U.A n x = x := by
    induction n with
    | zero => rw [Nat.cast_zero,U.zero]
    | succ n ih => rw [Nat.cast_succ,U.add,(U.mem x).mp hx,ih]
  rcases Int.eq_nat_or_neg i with ⟨n,rfl|rfl⟩
  · exact hh n
  exact (U.A (n:ℤ)).injective (by rw [← U.add,add_neg_cancel,U.zero,hh])

theorem closed : IsClosed (U.fixed : Set E) := by
  have he : (U.fixed : Set E) = {x | U.A 1 x = x} := Set.ext U.mem
  rw [he]
  exact isClosed_eq (U.A 1).continuous continuous_id

variable [CompleteSpace E]
instance complete : CompleteSpace U.fixed := U.closed.completeSpace_coe

def proj (x : E) := U.fixed.starProjection x
theorem fixed_proj (x : E) : U.proj x ∈ U.fixed := (U.fixed.orthogonalProjectionOnto x).property

def Detects (V : Times) := ∀ x, (∀ n : ℕ → ℤ, (∀ i, n i ∈ V i) →
    Tendsto (fun i => U.A (n i) x) atTop (𝓝 x)) → x ∈ U.fixed
end Powers

end Katznelson.Lifting.Averaging
end
