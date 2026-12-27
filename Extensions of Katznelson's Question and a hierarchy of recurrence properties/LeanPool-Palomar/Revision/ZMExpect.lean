module
public import Revision.ZMBounded
public import Revision.ZMAlgebra

/-! Pull the orthogonal projection back to the bounded algebra; multiplication by a base function comes out. -/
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
def take (x : B μ) := (bounded_projection A x).choose
theorem take_vec (x : B μ) : (take A x).vec = (room A).starProjection x.vec :=
  (bounded_projection A x).choose_spec

def expect : B μ →ₗ[ℝ] B μ where
  toFun := take A
  map_add' x y := by
    apply B.injective
    rw [take_vec,show (x+y).vec = _ from (B.lin μ).map_add x y,map_add]
    change _ = B.lin μ (_ + _)
    rw [map_add]
    exact congrArg₂ (· + ·) (take_vec A x).symm (take_vec A y).symm
  map_smul' c x := by
    apply B.injective
    rw [take_vec,show (c • x).vec = _ from (B.lin μ).map_smul c x,map_smul]
    change _ = B.lin μ (c • take A x)
    rw [map_smul]
    exact congrArg (c • ·) (take_vec A x).symm

theorem take_mult (a : B μ) (ha : a ∈ full A) (x : B μ) :
    expect A (a*x) = a * expect A x := by
  change take A _ = a*take A _
  apply B.injective
  rw [take_vec,← B.times_vec,intertwine A ((full_iff A a).mp ha),← B.times_vec,take_vec]
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
