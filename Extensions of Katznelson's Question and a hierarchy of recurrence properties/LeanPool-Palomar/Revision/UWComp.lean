module
public import Revision.UWAction

/-! The integral of rank-one operators along the orbit is compact. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Spectral
open TopologicalSpace InnerProductSpace Module
open scoped ENNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem compact_rank (x : E) : IsCompactOperator (rankOne ℝ x x) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℝ x)).comp_clm (innerSL ℝ x)

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ]
    (v : K → E) (hv : Continuous v)

def D (x : K) := rankOne ℝ (v x) (v x)
def S := ∫ x, D v x ∂μ

include hv in
omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem cD : Continuous (D v) := ((rankOne ℝ).continuous.comp hv).clm_apply hv

include hv in
theorem iD : Integrable (D v) μ :=
  (cD v hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [CompleteSpace E]
include hv in
theorem compact_S : IsCompactOperator (S μ v) := by
  let W := compactOperator (RingHom.id ℝ) E E
  have hw : IsClosed (W : Set (E →L[ℝ] E)) :=
    isClosed_setOfPred_isCompactOperator
  let _ : CompleteSpace W := hw.completeSpace_coe
  let f : K → W := fun k => ⟨D v k,compact_rank _⟩
  have hf : Continuous f := (cD v hv).subtype_mk _
  have hi := hf.integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have he : S μ v = W.subtypeL (∫ k, f k ∂μ) := by
    have he' := ContinuousLinearMap.integral_comp_comm
      (𝕜:=ℝ) (E:=↥W) (Fₗ:=(E →L[ℝ] E)) (φ:=f) W.subtypeL hi
    exact he'
  rw [he]
  exact (∫ k, f k ∂μ).property


end Spectral

end Katznelson.Lifting
end
