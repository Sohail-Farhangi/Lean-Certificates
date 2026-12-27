module
public import Revision.FAction
public import Revision.FJoint

/-! The group of frame changes is compact metrizable with continuous multiplication and inverse. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Frames
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Hull Drive
variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y] {T : System X} {S : System Y}

namespace Data
variable (a : Data T S) [T2Space Y] [CompactSpace X] [Fact (Distal T)]

instance : CompactSpace a.Keys :=
  isCompact_iff_compactSpace.mp (isClosed_eq a.base_cont continuous_const).isCompact

omit [Fact (Distal T)] in
theorem met_keys : MetrizableSpace a.Keys := by
  let : MetrizableSpace a.Space := a.met
  exact (IsEmbedding.subtypeVal (X:=a.Space)).metrizableSpace

theorem has_right (k : a.Keys) : ∃ l, a.times k l = a.unit := by
  obtain ⟨l,h⟩ := a.transport k.val a.unit.val k.property
  exact ⟨l,Subtype.ext h⟩

instance : One a.Keys := ⟨a.unit⟩
instance : Mul a.Keys := ⟨a.times⟩
instance : Inv a.Keys := ⟨fun k => (a.has_right k).choose⟩
instance : Group a.Keys :=
  Group.ofRightAxioms (fun _ _ _ => rfl) (fun _ => rfl) (fun k => (a.has_right k).choose_spec)

omit [Fact (Distal T)] in
theorem act_cont : Continuous (fun p : a.Keys × a.Space => a.act p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  have he : Continuous fun p : a.Keys × a.Space => a.key p.1 x :=
    ((a.eval_cont x).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  exact a.joint.comp (continuous_snd.prodMk he)

instance : IsTopologicalGroup a.Keys := by
  have cm : Continuous fun p : a.Keys × a.Keys => p.1 * p.2 :=
    (a.act_cont.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  refine { continuous_mul := cm, continuous_inv := ?_ }
  apply continuous_of_isClosed_graph
  change IsClosed {p : a.Keys × a.Keys | p.1⁻¹ = p.2}
  simp only [inv_eq_iff_mul_eq_one]
  exact isClosed_eq cm continuous_const

end Data

end Katznelson.Lifting.Frames
end
