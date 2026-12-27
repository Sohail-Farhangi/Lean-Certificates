module
public import Revision.RSectionAE
public import Revision.WAll

/-! A measurable partial section taking values in any fixed compact subset. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] (T : System X) (f : X → ℝ)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ : ProbabilityMeasure X}

variable [MetrizableSpace X] {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
  [BorelSpace Y] {π : X → Y}

omit [CompactSpace X] [MetrizableSpace X] in
theorem choose_closed [SecondCountableTopology X] [Nonempty X]
    (hp : Continuous π) {F : Set X} (hf : IsCompact F) :
    ∃ g : Y → X, Measurable g ∧ ∀ y ∈ π '' F, g y ∈ F ∧ π (g y) = y := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  by_cases he : F.Nonempty
  · let _ : CompactSpace F := isCompact_iff_compactSpace.mp hf
    let _ : Nonempty F := he.to_subtype
    let s := π '' F
    let a := s.piecewise id (fun _ => π he.choose)
    have ha : Measurable a := measurable_id.piecewise
      (hf.image hp).isClosed.measurableSet measurable_const
    have hh (y : Y) : a y ∈ Set.range (fun z : F => π z) := by
      by_cases hy : y ∈ s
      · simp only [a,Set.piecewise,ite_eq_left hy,id_eq]
        obtain ⟨z,hz,ht⟩ := hy
        exact ⟨⟨z,hz⟩,ht⟩
      · exact ⟨⟨_,he.choose_spec⟩,(ite_eq_right hy).symm⟩
    obtain ⟨b,hb,ht⟩ := Reduction.lift (hp.comp continuous_subtype_val) ha hh
    exact ⟨_,hb.subtype_val,fun y hy => ⟨(b y).property,(ht y).trans (ite_eq_left hy)⟩⟩
  · exact ⟨fun _ => x,measurable_const,by rintro y ⟨z,hz,_⟩; exact (he ⟨z,hz⟩).elim⟩

end Generic

end Katznelson.Lifting
end
