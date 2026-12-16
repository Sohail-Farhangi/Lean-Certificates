module
public import Katznelson.Spacer
public import Katznelson.Shifted

/-! Left and right rotations preserve the same Haar probability; they are isometries for the ambient quaternion norm. -/
@[expose] public section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

theorem right (s : Spin) : MeasurePreserving (fun x => x*s) law law := by
  let μ := law.map (fun x => x*s)
  have hm : Measurable (fun x : Spin => x*s) := measurable_id.mul measurable_const
  have : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.map_apply hm]⟩
  have : Measure.IsHaarMeasure law := by unfold law; infer_instance
  have he := Measure.isMulLeftInvariant_eq_smul μ law
  have h₁ := congrArg (fun ν : Measure Spin => ν Set.univ) he
  simp [Measure.smul_apply] at h₁
  exact ⟨hm,he.trans (by rw [h₁.symm,one_smul])⟩

def twist (u v t : Spin) := u*t*v

theorem preserve (u v : Spin) : MeasurePreserving (twist u v) law law :=
  (right v).comp (measurePreserving_mul_left law u)

theorem iso (u v x y : Spin) : dist (twist u v x) (twist u v y) = dist x y := by
  rw [twist,twist,FiniteRotation.spin_right,FiniteRotation.spin_left]

end Katznelson.Pairing
end
