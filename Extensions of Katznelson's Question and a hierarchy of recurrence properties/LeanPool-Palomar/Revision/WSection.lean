module
public import Revision.WChoose
public import Revision.WExhaust

/-! A section realizing any specified full-measure property in almost every fiber. -/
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

theorem choose_ae (hp : Continuous π) {ν : Measure Y}
    (hm : MeasurePreserving π (μ:Measure X) ν) {P : X → Prop}
    (ha : ∀ᵐ x ∂(μ:Measure X), P x) :
    ∃ b : Y → X, Measurable b ∧ ∀ᵐ y ∂ν, P (b y) ∧ π (b y) = y := by
  classical
  obtain ⟨F,hc,hP,he⟩ := exhaust ha
  have : Nonempty X := ⟨ha.exists.choose⟩
  choose f hf hf' using fun n => choose_closed hp (hc n)
  let D (i : ℕ) := π '' F i
  let S := ⋃ i, D i
  have hd (i : ℕ) : MeasurableSet (D i) := ((hc i).image hp).isClosed.measurableSet
  have hs : MeasurableSet S := MeasurableSet.iUnion hd
  have hh : ∀ᵐ y ∂ν, y ∈ S := by
    rw [← hm.map_eq]
    apply (ae_map_iff hm.measurable.aemeasurable hs).mpr
    filter_upwards [he] with x hx
    obtain ⟨i,hi⟩ := hx
    exact Set.mem_iUnion.mpr ⟨i,x,hi,rfl⟩
  let R := fun i y => y ∈ D i ∨ y ∉ S
  have hr (y : Y) : ∃ i, R i y := by
    by_cases hy : y ∈ S
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
      exact ⟨i,Or.inl hi⟩
    · exact ⟨0,Or.inr hy⟩
  refine ⟨_,Measurable.find (p:=R) hf (fun n => (hd n).union hs.compl) hr,?_⟩
  filter_upwards [hh] with y hy
  have h' := hf' _ _ ((Nat.find_spec (hr y)).resolve_right (not_not.mpr hy))
  exact ⟨hP _ _ h'.1,h'.2⟩

end Generic

end Katznelson.Lifting
end
