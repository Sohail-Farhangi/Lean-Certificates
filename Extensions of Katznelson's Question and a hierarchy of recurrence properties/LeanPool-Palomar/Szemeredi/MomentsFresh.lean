module

public import Szemeredi.MomentsRect

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


/-! ## Freshness as relative independence
The condition used to eliminate an old node follows from the relative
independence of σ-fields supplied by a hierarchy. -/

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (hx : MeasurePreserving x μ ν) (hm : m ≤ mx)

omit mo in
theorem measurable_generator :
    L = MeasurableSpace.generateFrom {A : Set Ω | MeasurableSet[L] A} :=
  by
    apply le_antisymm
    · intro A ha
      apply MeasurableSpace.measurableSet_generateFrom
      exact ha
    · exact MeasurableSpace.generateFrom_le fun _ h => h

theorem pull_cond (f : H ν) :
    Q ((MeasurableSpace.comap_mono hm).trans hx.measurable.comap_le)
      (pull hx f) = pull hx (Q hm f) := by
  have h := (MeasurableSpace.comap_mono hm).trans hx.measurable.comap_le
  have he : Q h (pull hx f) = Q h (pull hx (Q hm f)) := by
    refine separate_of_generator h measurable_generator
      (fun _ ha _ hb _ => @MeasurableSet.inter Ω (m.comap x) _ _ ha hb)
      (@MeasurableSet.univ Ω (m.comap x)) ?_
    rintro _ ⟨B, hb, rfl⟩
    refine ⟨(hm _ hb).preimage hx.measurable, ?_⟩
    rw [← pull_ind (hx := hx) (hm _ hb), (pull hx).inner_map_map,
      (pull hx).inner_map_map, innerQ_of_base hm _ (ind_base _ hb _)]
  rw [Q_fix _ (pull_sub hx (Q_base hm _))] at he
  exact he

theorem fresh_of_relative (hY : Y ≤ mo)
    (h : Seeds.RelativeTo μ (mx.comap x) Y (m.comap x)) :
    Fresh hx hm hY := by
  let N := (MeasurableSpace.comap_mono hm).trans hx.measurable.comap_le
  have he : (Q hY).comp (pull hx).toContinuousLinearMap =
      (Q N).comp (pull hx).toContinuousLinearMap := by
    apply Szemeredi.Graph.all_generator.ext (μ := (⟨ν, inferInstance⟩ : ProbabilityMeasure X))
    intro A hA
    have ha : MeasurableSet A := hA
    have hs : MeasurableSet[mx.comap x] (x ⁻¹' A) := ⟨A, ha, rfl⟩
    have hb : (pull hx (ind ν ha 1) : Ω → ℝ) =ᵐ[μ] (x ⁻¹' A).indicator (1 : Ω → ℝ) := by
      rw [pull_ind]
      exact ind_ae _ _
    change Q hY (pull hx (ind ν ha 1)) = Q N (pull hx (ind ν ha 1))
    apply Lp.ext
    exact ((Q_ae hY _).trans (condExp_congr_ae hb)).trans
      ((h _ hs).trans ((condExp_congr_ae hb).symm.trans (Q_ae N _).symm))
  intro f
  exact (DFunLike.congr_fun he f).trans (pull_cond hx hm f)

end Szemeredi.Moments
