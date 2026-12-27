module
public import Revision.YPTranslate

/-! Peter–Weyl in the exact form needed here: coordinates of continuous finite change-of-basis tuples are total in real L². -/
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
variable [ν.IsOpenPosMeasure]
theorem total (x : Lp ℝ 2 ν) (h : ∀ p : Packet K, ∀ i : p.I, ⟪embed ν (p.u i),x⟫ = 0) :
    x = 0 := by
  have hd : DenseRange (embed ν) := ContinuousMap.toLp_denseRange ℝ ν ℝ (by norm_num)
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  have hc : IsClosed {y : Lp ℝ 2 ν | ⟪y,x⟫ = 0} :=
    isClosed_eq (continuous_id.inner (𝕜:=ℝ) (continuous_const (y:=x))) continuous_const
  refine closure_minimal ?_ hc (hd x)
  rintro _ ⟨f,rfl⟩
  apply detect (regular ν) ν (embed ν f) x
  intro r hr u hu
  let W := (regular ν).space ν (embed ν f) r
  let _ : FiniteDimensional ℝ W := ContinuousLinearMap.finite_dimensional_eigenspace
    (compact_S ν _ ((regular ν).cont _)) r hr
  let b := stdOrthonormalBasis ℝ W
  have hw : ∀ g y, y ∈ W → (regular ν).A g y ∈ W :=
    fun g _ hy => (regular ν).inv_space ν hy g
  choose w hw' using fun i => lift_eigen f r hr _ (b i).property
  have hh (i) : ⟪(b i).val,x⟫ = 0 := by
    rw [← hw' i]
    exact h (packet b hw w hw') i
  let v : W := ⟨u,hu⟩
  change ⟪W.subtype v,x⟫ = 0
  rw [← b.sum_repr' v,map_sum,sum_inner]
  apply sum_eq_zero
  intro i _
  rw [map_smul,real_inner_smul_left]
  exact mul_eq_zero_of_right _ (hh i)

end Katznelson.Lifting.HaarFrames
end
