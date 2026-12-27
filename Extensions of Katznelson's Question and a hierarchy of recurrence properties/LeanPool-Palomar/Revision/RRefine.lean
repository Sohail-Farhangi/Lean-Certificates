module
public import Revision.RMinimal

/-! Closed tests on a compact fiber can be made one by one without losing measurability. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace Z]

structure Field (X Z : Type) [TopologicalSpace X] [MeasurableSpace Z] where
  C : Z → Set X
  closed : ∀ z, IsClosed (C z)
  nonempty : ∀ z, (C z).Nonempty
  hit : ∀ D : Set X, IsClosed D → MeasurableSet {z | (C z ∩ D).Nonempty}

def initial {f : X → Y} (hf : Continuous f) {g : Z → Y} (hg : Measurable g)
    (he : ∀ z, g z ∈ Set.range f) : Field X Z where
  C z := f ⁻¹' {g z}
  closed _ := isClosed_singleton.preimage hf
  nonempty := he
  hit D hd := by
    convert hg (hd.isCompact.image hf).isClosed.measurableSet using 1
    ext z
    simp only [Set.mem_ofPred_eq,Set.Nonempty,Set.mem_inter_iff,Set.mem_preimage,
      Set.mem_singleton_iff,Set.mem_image,and_comm]

def Field.cut (F : Field X Z) (D : Set X) (hd : IsClosed D) : Field X Z := by
  classical
  let S := {z | (F.C z ∩ D).Nonempty}
  refine ⟨fun z => if z ∈ S then F.C z ∩ D else F.C z,?_,?_,?_⟩
  · intro z
    split
    · exact (F.closed z).inter hd
    · exact F.closed z
  · intro z
    split
    · assumption
    · exact F.nonempty z
  · intro A ha
    have hs := F.hit D hd
    convert (hs.inter (F.hit (D ∩ A) (hd.inter ha))).union
      (hs.compl.inter (F.hit A ha)) using 1
    ext z
    by_cases h : z ∈ S
    · simp only [Set.mem_ofPred_eq,ite_eq_left h,Set.mem_union,Set.mem_inter_iff,
        Set.mem_compl_iff,Set.inter_assoc]
      exact ⟨fun hz => Or.inl ⟨h,hz⟩,fun hz => hz.elim And.right (fun t => (t.1 h).elim)⟩
    · simp only [Set.mem_ofPred_eq,ite_eq_right h,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
      exact ⟨fun hz => Or.inr ⟨h,hz⟩,fun hz => hz.elim (fun t => (h t.1).elim) And.right⟩

end Reduction

end Katznelson.Lifting
end
