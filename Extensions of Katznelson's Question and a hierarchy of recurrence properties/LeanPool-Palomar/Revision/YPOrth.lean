module
public import Revision.UWSeparate

/-! The nonzero eigenspaces of the orbit covariance detect the initial vector. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.HaarFrames
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open InnerProductSpace
open Spectral
variable {K E : Type} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (P : Action K E)
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

theorem detect (v x : E) (h : ∀ r : ℝ, r ≠ 0 → ∀ u ∈ P.space ν v r, ⟪u,x⟫ = 0) :
    ⟪v,x⟫ = 0 := by
  let d := P.avg ν v x
  have ha (r : ℝ) (u : E) (hu : u ∈ P.space ν v r) : ⟪u,d⟫ = 0 := by
    have hs : ⟪u,d⟫ = ⟪P.avg ν v u,x⟫ := (symmetric_S ν _ (P.cont v) u x).symm
    have hh : P.avg ν v u = r • u := Module.End.mem_eigenspace_iff.mp hu
    rw [hs,hh,real_inner_smul_left]
    by_cases hr : r = 0
    · rw [hr,zero_mul]
    rw [h r hr u hu,mul_zero]
  have he : (⨆ r : ℝ, P.space ν v r) ≤ LinearMap.ker (innerSL ℝ d).toLinearMap :=
    iSup_le fun r u hu => (real_inner_comm u d).trans (ha r u hu)
  have ht : d ∈ (⨆ r : ℝ, P.space ν v r)ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun u hu => (real_inner_comm d u).trans (he hu)
  have hb : (⨆ r : ℝ, P.space ν v r)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
      (compact_S ν _ (P.cont v)) (symmetric_S ν _ (P.cont v))
  rw [hb,Submodule.mem_bot] at ht
  simpa only [P.one] using kernel_S ν _ (P.cont v) x ht 1

end Katznelson.Lifting.HaarFrames
end
