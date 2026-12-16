module
public import Katznelson.Graph

/-! Uniqueness of lifts away from the boundary, and the coding lemma. -/
@[expose] public section
noncomputable section
namespace Katznelson
open MeasureTheory Set TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : System X} {V : Set X}

theorem name_measurable (T : System X) (ho : IsOpen V) :
    Measurable (fun x => (x,name T V x)) := by
  classical
  apply measurable_id.prodMk
  apply Measurable.of_eval
  intro j
  have he : (fun x => name T V x j) = fun x => if T j x ∈ V then true else false := by
    funext x
    by_cases hx : T j x ∈ V <;> simp [name,hx]
  rw [he]
  exact Measurable.ite (ho.measurableSet.preimage (T.cont _).measurable)
    measurable_const measurable_const

namespace Coding
variable [CompactSpace X] [MetrizableSpace X] (C : Coding T V) (hm : T.Minimal)
    (ho : IsOpen V)

include ho in
theorem lift_eq (μ : ProbabilityMeasure C.M) (hi : C.move.InvariantLaw μ)
    (hz : (μ.map (C.factorX hm).f : Measure X) (frontier V) = 0) :
    (μ : Measure C.M).map Subtype.val =
      (μ.map (C.factorX hm).f : Measure X).map (fun x => (x,name T V x)) := by
  let π := C.factorX hm
  have hp : T.InvariantLaw (μ.map π.f) := π.invariant hi
  have hg : ∀ᵐ z ∂(μ : Measure C.M), ∀ i : ℤ, T i z.val.1 ∉ frontier V := by
    refine ae_all_iff.mpr fun i => ?_
    have hu : MeasurableSet (frontier V) := isClosed_frontier.measurableSet
    have hh : (μ.map π.f : Measure X) (T i ⁻¹' frontier V) = 0 :=
      ((hp i).measure_preimage hu.nullMeasurableSet).trans hz
    rw [ProbabilityMeasure.map_apply' _ π.cont.measurable.aemeasurable
      (hu.preimage (T.cont i).measurable)] at hh
    rw [ae_iff]
    simp only [not_not]
    exact hh
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (name_measurable _ ho)
    (C.factorX hm).cont.measurable]
  apply Measure.map_congr
  filter_upwards [hg] with z hz'
  refine Prod.ext rfl (funext fun i => ?_)
  change z.val.2 i = name T V z.val.1 i
  by_cases hx : T i z.val.1 ∈ V
  · exact (hull_true (C.sub z.property) ho hx).trans ((name_eq _ _ _ _).mpr hx).symm
  · have hc : T i z.val.1 ∉ closure V := by
      rw [ho.frontier_eq] at hz'
      exact fun h => hz' i ⟨h,hx⟩
    exact (Bool.eq_false_iff.mpr (hull_false (C.sub z.property) hc)).trans
      (Bool.eq_false_iff.mpr (fun h => hx ((name_eq _ _ _ _).mp h))).symm

include ho hm in
theorem at_most (hz : T.ThinFrontier V) : Nonempty (C.model.act.Boundary ↪ T.Boundary) := by
  obtain ⟨f⟩ := C.second.boundary_embedding
  let π := C.factorX hm
  have inj : Function.Injective (fun μ : C.move.Boundary =>
      (⟨μ.val.map π.f,π.ergodic μ.property⟩ : T.Boundary)) := by
    intro μ ν he
    have he' : μ.val.map π.f = ν.val.map π.f := congrArg Subtype.val he
    have hμ := C.lift_eq hm ho μ.val μ.property.1 (hz _ (π.ergodic μ.property))
    have hν := C.lift_eq hm ho ν.val ν.property.1 (hz _ (π.ergodic ν.property))
    unfold π at he'
    rw [he'] at hμ
    exact Subtype.ext (ProbabilityMeasure.toMeasure_injective
      ((MeasurableEmbedding.subtype_coe C.closed.measurableSet).map_injective
        (hμ.trans hν.symm)))
  exact ⟨f.trans ⟨_,inj⟩⟩

end Coding

variable [CompactSpace X] [MetrizableSpace X] {R : Set ℕ}

def Preserve (T : System X) (V : Set X) (Y : Binary) :=
  ∀ F : Finset ℤ, (∀ x, ∃ i ∈ F, T i x ∈ V) →
    ∀ y : Y.states, ∃ i ∈ F, Y.act i y ∈ Y.one

theorem code_fixed (hm : T.Minimal) (ho : IsOpen V) (hn : V.Nonempty)
    (hbad : ¬ T.Returns R V) (hz : T.ThinFrontier V) :
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Y.act.Boundary ↪ T.Boundary) ∧ Preserve T V Y := by
  have : Nonempty X := hn.to_subtype.map Subtype.val
  obtain ⟨C⟩ := Coding.exists_code T V
  exact ⟨C.model,C.avoids hm ho hn hbad,C.at_most hm ho hz,fun _ h => C.cover h⟩

theorem coding (hm : T.Minimal) (ho : IsOpen V) (hn : V.Nonempty)
    (hbad : ¬ T.Returns R V) (hct : T.Boundary.Countable) :
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Y.act.Boundary ↪ T.Boundary) := by
  obtain ⟨U,hs,hu,hu',hz⟩ := System.inside hct ho hn
  have hno : ¬ T.Returns R U := by
    rintro ⟨n,hr,hp,x,hx,hx'⟩
    exact hbad ⟨_,hr,hp,x,hs hx,hs hx'⟩
  obtain ⟨Y,hy,hb,_⟩ := code_fixed hm hu hu' hno hz
  exact ⟨Y,hy,hb⟩

theorem coding_preserving (hm : T.Minimal) (ho : IsOpen V) (hn : V.Nonempty)
    (hbad : ¬ T.Returns R V) (hz : ∀ μ, T.InvariantLaw μ →
      (μ : Measure X) (frontier V) = 0) :
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Y.act.Boundary ↪ T.Boundary) ∧ Preserve T V Y :=
  code_fixed hm ho hn hbad (fun μ he => hz μ he.1)

end Katznelson
end
