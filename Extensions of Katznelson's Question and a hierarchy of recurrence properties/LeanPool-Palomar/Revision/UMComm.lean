module
public import Revision.UMCenter
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! Commutation along a one-parameter subgroup and recurrence of its integer powers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace

theorem returns {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (x : K) : MapClusterPt 1 atTop (fun n : ℕ => x^n) :=
  mapClusterPt_atTop_pow_iff_mem_topologicalClosure_zpowers.mpr (Subgroup.one_mem _)

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

theorem comm_diff {u v : E} (h : ∀ t : ℝ, Commute u (exp (t • v))) : Commute u v := by
  have he : (fun t : ℝ => u * exp (t • v)) = fun t : ℝ => exp (t • v) * u :=
    funext fun t => h t
  have hd := (MatrixSet.dexp v).const_mul u
  rw [he] at hd
  exact hd.unique ((MatrixSet.dexp v).mul_const u)

namespace MatrixSet
variable (B : MatrixSet E)
def Abelian : Prop := ∀ u ∈ B.S, ∀ v ∈ B.S, Commute u v
def Return : Prop := ∀ u ∈ B.S, MapClusterPt 1 atTop (fun n : ℕ => u^n)

theorem comm (hb : B.Abelian) {u v : E} (hu : u ∈ B.tangent) (hv : v ∈ B.tangent) :
    Commute u v :=
  comm_diff fun t => (comm_diff (v:=u) fun s => hb _ (hv t) _ (hu s)).symm

end MatrixSet

end Curves

end Katznelson.Expressions
end
