module
public import Revision.UWSeparate
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! On continuous inputs the compact averaging operator takes its values in the continuous functions. -/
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

def left (f : C(K,ℝ)) : C(K,C(K,ℝ)) :=
  (⟨fun z => f (z.1⁻¹ * z.2),f.continuous.comp (continuous_fst.inv.mul continuous_snd)⟩ :
    C(K × K,ℝ)).curry

def embed (ν : Measure K) [IsProbabilityMeasure ν] : C(K,ℝ) →L[ℝ] Lp ℝ 2 ν :=
  ContinuousMap.toLp 2 ν ℝ

theorem left_vec (k : K) (f : C(K,ℝ)) :
    embed ν (left f k) = (regular ν).A k (embed ν f) := by
  apply Lp.ext
  have hp := measurePreserving_mul_left ν k⁻¹
  exact (ContinuousMap.coeFn_toLp ν (left f k)).trans
    ((Lp.coeFn_compMeasurePreserving (embed ν f) hp).trans
      ((ContinuousMap.coeFn_toLp ν f).comp_tendsto hp.quasiMeasurePreserving.tendsto_ae)).symm

theorem avg_lift (f : C(K,ℝ)) (x : Lp ℝ 2 ν) :
    ∃ g, embed ν g = (regular ν).avg ν (embed ν f) x := by
  let a := fun k => ⟪(regular ν).A k (embed ν f),x⟫ • left f k
  have ha : Continuous a :=
    (((regular ν).cont (embed ν f)).inner (𝕜 := ℝ) (continuous_const (y:=x))).smul (left f).continuous
  refine ⟨∫ k, a k ∂ν,?_⟩
  unfold Action.avg
  rw [← (embed ν).integral_comp_comm (ha.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)),eval_S ν _ ((regular ν).cont _)]
  simp only [a,map_smul,left_vec]

end Katznelson.Lifting.HaarFrames
end
