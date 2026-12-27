module
public import Revision.YBBox

/-! The limiting measure of configurations equals the mass of the corresponding path cylinder. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Positive
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight Joining Hull Drive
variable {Z : Process} {A : Set Z.Y} {J : Law Z} {F : List Poly}
theorem box_law (h : Z.Pos A) (hm : Moments J) (F : List Poly) :
    Tendsto (fun m => (block m).avg (fun n => Z.μ.real (events Z A F n))) atTop
      (𝓝 ((J.ξ : Measure (Joining.Path Z)).real (box Z A (0::F)))) := by
  have he := (Complex.reCLM.continuous.tendsto _).comp (hm (product h (0::F)))
  have hh {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {s : Set Ω} (hs : MeasurableSet s) :
      Complex.reCLM (∫ z, s.indicator (fun _ => (1:ℂ)) z ∂μ) = μ.real s := by
    rw [integral_indicator hs,setIntegral_const]
    simp
  simp only [Function.comp_def,Weight.avg,map_sum,map_smul,raw,read_box,
    hh _ (events_m h _ _),hh _ (box_meas (Z:=Z) h.1 _)] at he
  exact he

end Katznelson.Lifting.Averaging.Positive
end
