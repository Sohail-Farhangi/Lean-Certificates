module
public import Revision.YBJoint
public import Revision.XSDelta

/-! For a family of polynomial times the scalar pairing with the initial indicator counts the intersection including time zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

namespace Positive
open Joining Hull Drive
variable {Z : Process} {A : Set Z.Y}

def oneEvent (h : Z.Pos A) : Space Z :=
  indicatorConstLp 2 h.1 (measure_ne_top Z.μ _) (1:ℂ)

theorem count_inner (h : Z.Pos A) (F : List Poly) (n : ℤ) :
    inner ℂ (oneEvent h) ((product h F).x n) = (Z.μ.real (events Z A F n) : ℂ) := by
  rw [L2.inner_def]
  have he := integral_indicator (μ:=Z.μ) (f:=fun _ => (1:ℂ)) (events_m h F n)
  refine Eq.trans (integral_congr_ae ?_) (he.trans ?_)
  swap
  · rw [setIntegral_const]
    simp
  have ha : oneEvent h =ᵐ[Z.μ] A.indicator (fun _ => 1) := indicatorConstLp_coeFn
  filter_upwards [ha,(Word.raw (product h F) n).ae] with z hz hg
  rw [Word.x,hz,hg,RCLike.inner_apply,← raw h F n z]
  simp only [product,List.map_cons,Word.raw_cons,eval_zero,Z.zero]
  by_cases ht : z ∈ A <;> simp [ht]

theorem count_limit (h : Z.Pos A) {F : List Poly} {L : Space Z}
    (hw : Ordinary ((product h F).x) L) :
    Tendsto (fun m => (block m).avg (fun n => (Z.μ.real (events Z A F n) : ℂ))) atTop
      (𝓝 (inner ℂ (oneEvent h) L)) := by
  let e := (innerSL ℂ (oneEvent h)).restrictScalars ℝ
  have hc (n : ℤ) : e ((product h F).x n) = (Z.μ.real (events Z A F n) : ℂ) := count_inner h F n
  refine ((e.continuous.tendsto _).comp hw.tendsto).congr' (Eventually.of_forall fun m => ?_)
  simp only [comp_apply,Weight.avg,map_sum,map_smul,hc]
end Positive


end Katznelson.Lifting.Averaging
end
