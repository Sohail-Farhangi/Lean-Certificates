module
public import Covers.UniformClock
public import Covers.Origin

/-! Uniqueness over a base law for the joint name model. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

variable {C : B.Film} {μ ν : ProbabilityMeasure C.M}

theorem forget (hi : C.move.InvariantLaw μ) :
    (μ : Measure C.M).map Subtype.val =
      (B.middle C μ : Measure (Room D)).map (fun x => (x,Katznelson.name B.time B.U x)) := by
  have hp := B.middle_inv hi
  have hz := B.zero_frontier hi
  have ho := B.window_open
  have hg : ∀ᵐ z ∂(μ : Measure C.M), ∀ i : ℤ, B.time i z.val.1 ∉ frontier B.U := by
    refine ae_all_iff.mpr fun i => ?_
    have hu : MeasurableSet (frontier B.U) := isClosed_frontier.measurableSet
    have hh : (μ.map (B.point C) : Measure (Room D)) (B.time i ⁻¹' frontier B.U) = 0 :=
      ((hp i).measure_preimage hu.nullMeasurableSet).trans hz
    rw [ProbabilityMeasure.map_apply' _ (B.point_cont C).measurable.aemeasurable
      (hu.preimage (B.time.cont i).measurable)] at hh
    rw [ae_iff]
    simp only [not_not]
    exact hh
  rw [middle,ProbabilityMeasure.toMeasure_map,Measure.map_map (name_measurable _ ho)
    (B.point_cont C).measurable]
  apply Measure.map_congr
  filter_upwards [hg] with z hz'
  refine Prod.ext rfl (funext fun i => ?_)
  change z.val.2 i = Katznelson.name B.time B.U z.val.1 i
  by_cases hx : B.time i z.val.1 ∈ B.U
  · exact (hull_true (C.sub z.property) ho hx).trans ((name_eq _ _ _ _).mpr hx).symm
  · have hc : B.time i z.val.1 ∉ closure B.U := by
      rw [ho.frontier_eq] at hz'
      exact fun h => hz' i ⟨h,hx⟩
    exact (Bool.eq_false_iff.mpr (hull_false (C.sub z.property) hc)).trans
      (Bool.eq_false_iff.mpr (fun h => hx ((name_eq _ _ _ _).mp h))).symm

theorem floor_down (μ : ProbabilityMeasure C.M) : floorLaw (B.middle C μ) = B.down C μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [floorLaw,middle,down,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_fst (B.point_cont C).measurable]
  rfl

theorem faithful (h : C.move.InvariantLaw μ) (k : C.move.InvariantLaw ν)
    (e : B.down C μ = B.down C ν) : μ = ν := by
  have he := B.clock_inj (B.middle_inv h) (B.middle_inv k)
    ((B.floor_down μ).trans (e.trans (B.floor_down ν).symm))
  have hm := B.forget h
  rw [he] at hm
  exact ProbabilityMeasure.toMeasure_injective
    ((MeasurableEmbedding.subtype_coe C.closed.measurableSet).map_injective
      (hm.trans (B.forget k).symm))

end Katznelson.Eleven.Tempo
end
