module
public import Revision.UWEigen

/-! Every moved vector is detected on some nonzero, and hence finite-dimensional, eigenspace. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Spectral
open TopologicalSpace InnerProductSpace Module
open scoped ENNReal RealInnerProductSpace

variable {K E : Type} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Action K E)

variable [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] [CompleteSpace E]

namespace Action
include μ in
theorem separates {g : K} {v : E} (hg : P.A g v ≠ v) :
    ∃ r : ℝ, r ≠ 0 ∧ ∃ u ∈ P.space μ v r, P.A g u ≠ u := by
  by_contra! hh
  let d := P.A g v - v
  have h (r : ℝ) (u : E) (hu : u ∈ P.space μ v r) : ⟪d,u⟫ = 0 := by
    dsimp only [d]
    rw [inner_sub_left,sub_eq_zero]
    by_cases hr : r = 0
    · have he : S μ (fun k => P.A k v) u = 0 := by
        have he' : P.avg μ v u = r • u := Module.End.mem_eigenspace_iff.mp hu
        rw [hr,zero_smul] at he'; exact he'
      have hk := kernel_S μ _ (P.cont v) u he
      simpa only [P.one] using (hk g).trans (hk 1).symm
    exact (congrArg (fun w => ⟪P.A g v,w⟫) (hh r hr u hu).symm).trans
      ((P.A g).inner_map_map v u)

  have he : (⨆ r : ℝ, P.space μ v r) ≤ LinearMap.ker (innerSL ℝ d).toLinearMap :=
    iSup_le fun r u hu => h r u hu
  have ht : d ∈ (⨆ r : ℝ, P.space μ v r)ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun u hu => (real_inner_comm d u).trans (he hu)
  have hb : (⨆ r : ℝ, P.space μ v r)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (compact_S μ _ (P.cont v)) (symmetric_S μ _ (P.cont v))
  rw [hb,Submodule.mem_bot] at ht
  exact hg (sub_eq_zero.mp ht)

end Action

end Spectral

end Katznelson.Lifting
end
