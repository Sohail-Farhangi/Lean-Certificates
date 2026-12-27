module
public import Revision.EThin

/-! The remote future with the original action and the trimmed probability law. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable {Z : Process} {A B C : Set Z.Y}


def tailSystem (ha : MeasurableSet A) : Process where
  Y := Z.Y
  meas := remote Z A
  μ := Z.μ.trim (remote_small (Z:=Z) ha)
  prob := ⟨by rw [trim_measurableSet_eq _ MeasurableSet.univ,measure_univ]⟩
  R := Z.R
  zero := Z.zero
  add := Z.add
  mp j := by
    have hm : Measurable[remote Z A,remote Z A] (Z.R j) := fun _ h => remote_shift h j
    have eq (U : Set Z.Y) (hu : MeasurableSet[remote Z A] U) :
        Z.μ (Z.R j ⁻¹' U) = Z.μ U :=
      (Z.mp j).measure_preimage ((remote_small ha _ hu).nullMeasurableSet)
    let : MeasurableSpace Z.Y := remote Z A
    refine ⟨hm,?_⟩
    apply Measure.ext
    intro U hu
    rw [Measure.map_apply hm hu,trim_measurableSet_eq _ (hm hu),trim_measurableSet_eq _ hu]
    exact eq U hu

theorem tail_real (ha : MeasurableSet A) (hb : MeasurableSet[remote Z A] B) :
    (tailSystem (Z:=Z) ha).μ.real B = Z.μ.real B := by
  exact congrArg ENNReal.toReal (trim_measurableSet_eq (μ:=Z.μ) (remote_small ha) hb)

end Katznelson.TailBound
end
