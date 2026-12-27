module
public import Revision.UMSum

/-! The matrix group of the center and all its tangent vectors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Curves
open NormedSpace

namespace Model
variable {K E : Type} [Group K] [TopologicalSpace K] [NormedRing E]
    [CompactSpace K] [T2Space K] [IsTopologicalGroup K] (ρ : Model K E)

def ab : MatrixSet E := by
  have h : IsClosed (Subgroup.center K : Set K) := by
    have he : (Subgroup.center K : Set K) = {x | ∀ y, y * x = x * y} :=
      Set.ext fun _ => Subgroup.mem_center_iff
    rw [he,Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq
      (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  let _ : CompactSpace (Subgroup.center K) := isCompact_iff_compactSpace.mp h.isCompact
  exact image (ρ.rep.comp (Subgroup.center K).subtype) (ρ.cont.comp continuous_subtype_val)

theorem abelian : ρ.ab.Abelian := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  change ρ.rep x.val * ρ.rep y.val = ρ.rep y.val * ρ.rep x.val
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp y.property x.val]

theorem recurrent : ρ.ab.Return := by
  rintro _ ⟨x,rfl⟩
  have hh := (returns x.val).continuousAt_comp ρ.cont.continuousAt
  simpa only [Function.comp_def,map_pow,map_one] using! hh

variable [NormedAlgebra ℝ E] [CompleteSpace E]
theorem ab_tangent {v : E} (hv : ∀ t : ℝ, ∃ k, ρ.rep k = exp (t • v))
    (h : ∀ k, Commute v (ρ.rep k)) : v ∈ ρ.ab.tangent := by
  intro t
  obtain ⟨k,hk⟩ := hv t
  refine ⟨⟨k,Subgroup.mem_center_iff.mpr fun b => ρ.faith ?_⟩,hk⟩
  rw [map_mul,map_mul,hk]
  exact ((h b).smul_left t).exp_left.symm

end Model

end Curves

end Katznelson.Expressions
end
