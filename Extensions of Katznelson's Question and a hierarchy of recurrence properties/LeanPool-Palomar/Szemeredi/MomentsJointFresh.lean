module

public import Szemeredi.MomentsExtended
public import Szemeredi.ArrayPosterior

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments


open Set ProbabilityTheory MeasurableSpace
open Szemeredi.Graph (testing testing_gen)

variable {Ω X P T : Type*} {L Y : MeasurableSpace Ω} {m : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  [MeasurableSpace P] [MeasurableSpace T] {μ : Measure Ω} {ν : Measure X} {τ : Measure T}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ]
  {x : Ω → X} {parent : X → P} {sample : P × T → X}


/-! ## Freshness survives passage to a graph

The parent tuple recorded in a full face may only coincide almost surely
with the literal tuple of lower coordinates. These comparison lemmas
allow the identities in the hierarchy to be stated modulo null sets. -/

variable {y : Ω → P} {r : Ω → P}

omit [IsProbabilityMeasure μ] in
theorem base_congr (he : y =ᵐ[μ] r) {a : H μ}
    (ha : AEStronglyMeasurable[MeasurableSpace.comap y inferInstance] a μ) :
    AEStronglyMeasurable[MeasurableSpace.comap r inferInstance] a μ := by
  obtain ⟨g, hg, hg'⟩ := ha.stronglyMeasurable_mk.exists_eq_measurable_comp
  refine ⟨g ∘ r, hg.comp_measurable (comap_measurable r), ?_⟩
  have h := ha.ae_eq_mk
  rw [hg'] at h
  exact h.trans (he.mono fun _ hz => congrArg g hz)

omit [IsProbabilityMeasure μ] in
theorem Q_congr (hy : Measurable y) (hr : Measurable r) (he : y =ᵐ[μ] r) (a : H μ) :
    Q hy.comap_le a = Q hr.comap_le a := by
  have h (b : H μ) : Q hy.comap_le (Q hr.comap_le b) = Q hy.comap_le b := by
    apply ext_inner_right ℝ
    intro v
    rw [innerQ, innerQ_of_base hr.comap_le b (base_congr he (Q_base _ _)), innerQ]
  rw [← h, Q_fix _ (base_congr he.symm (Q_base _ _))]

theorem relative_joint (hx : MeasurePreserving x μ ν) (hY : Y ≤ mo) (hL : L ≤ mo)
    (h : Seeds.RelativeTo μ (mx.comap x) Y L) (a : H ν) :
    Q hY (pull hx a) = Q hL (pull hx a) := by
  have he : (Q hY).comp (pull hx).toContinuousLinearMap =
      (Q hL).comp (pull hx).toContinuousLinearMap := by
    apply Szemeredi.Graph.all_generator.ext (μ := (⟨ν, inferInstance⟩ : ProbabilityMeasure X))
    intro A ha
    have hA : MeasurableSet A := ha
    have hi : (ind μ (hA.preimage hx.measurable) 1 : Ω → ℝ) =ᵐ[μ]
        (x ⁻¹' A).indicator (1 : Ω → ℝ) := ind_ae _ _
    change Q hY (pull hx (ind ν hA 1)) = Q hL (pull hx (ind ν hA 1))
    rw [pull_ind]
    apply Lp.ext
    exact ((Q_ae hY _).trans (condExp_congr_ae hi)).trans
      ((h _ ⟨A, hA, rfl⟩).trans ((condExp_congr_ae hi).symm.trans (Q_ae hL _).symm))
  exact DFunLike.congr_fun he a

theorem fresh_actual (hx : MeasurePreserving x μ ν) (hY : Y ≤ mo)
    (hp : Measurable parent) (hr : Measurable r)
    (h : Seeds.RelativeTo μ (mx.comap x) Y (MeasurableSpace.comap r inferInstance))
    (he : r =ᵐ[μ] parent ∘ x) : Fresh hx hp.comap_le hY := by
  intro a
  rw [relative_joint hx hY hr.comap_le h, Q_congr hr (hp.comp hx.measurable) he]
  exact Trace.lift_projection hx hp a

variable {Ω' : Type*} {K : MeasurableSpace Ω'} [mo' : MeasurableSpace Ω']
    {π : Measure Ω'} [IsProbabilityMeasure π] {z : Ω' → Ω}

omit [IsProbabilityMeasure ν] in
theorem Fresh.lift {hx : MeasurePreserving x μ ν} {hm : m ≤ mx} {hY : Y ≤ mo}
    (hf : Fresh hx hm hY) (hz : MeasurePreserving z π μ) (hK : K ≤ mo')
    (he : K = Y.comap z) : Fresh (hx.comp hz) hm hK := by
  intro a
  rw [Trace.same_field (hN := (MeasurableSpace.comap_mono hY).trans hz.measurable.comap_le) he,
    ← Trace.pull_comp hz hx, pull_cond hz hY, hf, Trace.pull_comp]

end Szemeredi.Moments
