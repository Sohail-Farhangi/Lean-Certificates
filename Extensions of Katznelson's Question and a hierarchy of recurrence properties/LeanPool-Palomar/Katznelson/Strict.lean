module
public import Katznelson.Statements
public import Katznelson.Tests

/-! Almost one-to-one coding of the four-translate construction. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory TopologicalSpace Set Filter
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] {T : System X} {V : Set X}

theorem Coding.strict (C : Coding T V) (hm : T.Minimal) (ho : IsOpen V)
    {μ : ProbabilityMeasure X} (he : ∀ ν, T.InvariantLaw ν → ν = μ)
    (hz : (μ : Measure X) (frontier V) = 0) : C.model.Strict := by
  have same (ρ : ProbabilityMeasure C.M) (hi : C.move.InvariantLaw ρ) :
      (ρ : Measure C.M).map Subtype.val = (μ : Measure X).map (fun x => (x,name T V x)) := by
    have hp := he _ ((C.factorX hm).invariant hi)
    rw [C.lift_eq hm ho ρ hi (by rw [hp]; exact hz),hp]
  obtain ⟨ν,hν⟩ := C.model.act.invariant_exists
  refine ⟨ν,hν,fun ν' hν' => ?_⟩
  let s : Factor C.move C.model.act := C.second
  obtain ⟨ρ,hρ,hp⟩ := s.lift_invariant hν
  obtain ⟨ρ',hρ',hp'⟩ := s.lift_invariant hν'
  have hi : ρ = ρ' := ProbabilityMeasure.toMeasure_injective
    ((MeasurableEmbedding.subtype_coe C.closed.measurableSet).map_injective
      ((same _ hρ).trans (same _ hρ').symm))
  rw [← hp,← hp',hi]

theorem four_from_open [Nonempty X] {R : Set ℕ} (h0 : 0 ∉ R)
    (h4 : ∀ r ∈ R, 4 ∣ r) (hb : Bohr R) (hm : T.Minimal) (ho : IsOpen V)
    (hc : ∀ x, ∃ i : Fin 4, T i.val x ∈ V)
    (hno : ¬ T.Returns R V) {μ : ProbabilityMeasure X}
    (he : ∀ ν, T.InvariantLaw ν → ν = μ) (hz : (μ : Measure X) (frontier V) = 0) :
    ∃ Y, FourWitness R Y := by
  obtain ⟨C⟩ := Coding.exists_code T V
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,hi⟩ := hc x
  refine ⟨C.model,h0,h4,hb,C.strict hm ho he hz,?_,C.avoids hm ho ⟨_,hi⟩ hno⟩
  let F := Finset.univ.image (fun i : Fin 4 => (i.val:ℤ))
  have hF (x : X) : ∃ j ∈ F, T j x ∈ V := by
    obtain ⟨i,hi⟩ := hc x
    exact ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,hi⟩
  intro y
  obtain ⟨j,hj,hy⟩ := C.cover hF y
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  exact ⟨i,hy⟩

end Katznelson
end
