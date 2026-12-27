module
public import Revision.YPEntries

/-! Continuous realization turns the Hilbert-space expansion into two pointwise change-of-basis identities. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.HaarFrames
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open InnerProductSpace
open Spectral
variable {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
variable {ι : Type} [Fintype ι] {W : Submodule ℝ (Lp ℝ 2 ν)}
  (b : OrthonormalBasis ι ℝ W)
  (hw : ∀ g x, x ∈ W → (regular ν).A g x ∈ W)
variable [ν.IsOpenPosMeasure]
    (u : ι → C(K,ℝ)) (hu : ∀ i, embed ν (u i) = (b i).val)
include hw hu in
theorem translate_entry (i : ι) (g k : K) :
    u i (g*k) = ∑ j, entry b i j g * u j k := by
  have h : left (u i) g⁻¹ = ∑ j, entry b i j g • u j := by
    apply embed_inj (ν:=ν)
    simp only [map_sum,map_smul,left_vec,hu,apply_entry b hw i g]
  have he := congrArg (ContinuousMap.evalCLM ℝ k) h
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  change u i (g⁻¹⁻¹ * k) = _ at he
  rw [inv_inv] at he
  exact he

def packet : Packet K where
  I := ι
  finite := inferInstance
  u := u
  a := entry b
  translate := translate_entry b hw u hu
  reverse i g k := by
    have he := translate_entry b hw u hu i g⁻¹ (g*k)
    simpa only [inv_mul_cancel_left,swap_entry] using he

end Katznelson.Lifting.HaarFrames
end
