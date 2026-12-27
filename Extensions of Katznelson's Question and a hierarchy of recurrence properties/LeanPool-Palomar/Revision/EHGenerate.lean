module
public import Revision.EHCylinder

/-! The finite-window algebra contains the generators and is measurable in the original system. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal



open Lifting MeasurableSpace
open scoped Classical
variable (Z : Process) (A : Set Z.Y) (r : ℤ)

theorem generation : future Z A r ≤ generateFrom (ringC Z A r) := by
  apply generateFrom_le
  rintro _ ⟨i,hi,rfl⟩
  apply measurableSet_generateFrom
  refine ⟨(i-r).toNat+1,fun x y h => ?_⟩
  have he := name_iff.mp h (i-r).toNat (Nat.lt_succ_self _)
  rw [← Z.add,← Z.add,show ((i-r).toNat:ℤ)+r=i by omega] at he
  exact he

theorem ringC_meas (ha : MeasurableSet A) {U} (hu : U ∈ ringC Z A r) : MeasurableSet U := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨p,hp⟩ := hk.factors
  have hm : Measurable (bit U) := hp.symm ▸
    (measurable_of_finite p).comp ((name_meas (Z:=Z) (bit_meas ha) k).comp (Z.mp r).measurable)
  have he : U = bit U ⁻¹' {true} := by ext x; simp [bit]
  rw [he]; exact hm (measurableSet_singleton true)

theorem ring_le (ha : MeasurableSet A) : generateFrom (ringC Z A r) ≤ Z.meas :=
  generateFrom_le fun _ hu => ringC_meas Z A r ha hu

end Katznelson.TailBound
end
