module
public import Revision.AReturn
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A choice of return times that works in operator norm on the entire finite-dimensional span. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Rotate
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
-- The two topology arguments are the unitary-group facts from Mathlib.Topology.Algebra.Star.Unitary, specialized here.
local instance invU : ContinuousInv (unitary (E →L[ℝ] E)) where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star
local instance topU : IsTopologicalGroup (unitary (E →L[ℝ] E)) where

theorem closedU : IsClosed (unitary (E →L[ℝ] E) : Set (E →L[ℝ] E)) := by
  let f (u : E →L[ℝ] E) := (star u * u, u * star u)
  have hf : f ⁻¹' {(1, 1)} = unitary (E →L[ℝ] E) := by ext u; simp [f, Unitary.mem_iff]
  rw [← hf]
  exact isClosed_singleton.preimage (by fun_prop)

theorem compact : CompactSpace (unitary (E →L[ℝ] E)) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset closedU
  intro T hT
  rw [Metric.mem_closedBall,dist_zero_right]
  apply T.opNorm_le_bound zero_le_one
  intro x
  rw [ContinuousLinearMap.norm_map_of_mem_unitary hT,one_mul]

theorem return_op {V : Times} (h : Windows V) (g : E ≃ₗᵢ[ℝ] E) :
    ∃ n : ℕ → ℕ, (∀ i, (n i : ℤ) ∈ V i) ∧
      Tendsto (fun i => (g : E →L[ℝ] E)^(n i+1)) atTop (𝓝 1) := by
  let := compact (E:=E)
  let a : unitary (E →L[ℝ] E) := Unitary.linearIsometryEquiv.symm g
  obtain ⟨n,hn,ht⟩ := h.hits a
  refine ⟨n,hn,?_⟩
  have hr := (continuous_subtype_val.tendsto _).comp ht
  let f := (unitary (E →L[ℝ] E)).subtype
  change Tendsto (fun i => f (a^(n i+1))) atTop (𝓝 (f 1)) at hr
  simp only [map_pow,map_one] at hr
  exact hr
end Rotate

end Katznelson.Lifting.Averaging.ZeroMean
end
