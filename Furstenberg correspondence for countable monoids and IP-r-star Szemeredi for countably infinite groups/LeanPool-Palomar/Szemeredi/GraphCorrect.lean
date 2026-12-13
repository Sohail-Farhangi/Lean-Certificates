module
public import Szemeredi.GraphCoupling
public import Szemeredi.ArrayPosterior

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Exact measure-preserving correction on a face with one spare seed -/

variable {B Y : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    [MeasurableEq B] [StandardBorelSpace Y]

def Spare (τ : Measure Y) (t : Y → B) : Prop := ∃ u : Y → unitInterval,
  MeasurePreserving (fun y => (t y,u y)) τ ((τ.map t).prod volume)

theorem correct (τ : ProbabilityMeasure Y) {t n : Y → B}
    (ht : Measurable t) (hn : Measurable n) (hs : Spare (τ : Measure Y) t)
    {c : ℝ≥0∞} (hc : c < 1) (hd : c • (τ : Measure Y).map n ≤ (τ : Measure Y).map t) :
    ∃ a : Endo τ, (τ : Measure Y) {y | t y ≠ n (a y)} ≤ 1 - c := by
  let β := (τ : Measure Y).map t
  have : IsProbabilityMeasure β := ⟨by simp [β,Measure.map_apply ht]⟩
  have : Nonempty Y := nonempty_of_isProbabilityMeasure (τ : Measure Y)
  obtain ⟨ρ,hf,hy,he⟩ := coupling β (τ : Measure Y) hn hc hd
  have : IsProbabilityMeasure ρ := by
    have e := congrArg (fun m : Measure B => m univ) hf
    exact ⟨by simpa [Measure.map_apply measurable_fst] using e⟩
  obtain ⟨f,hm,_,hl⟩ := Seeds.sample_conditional β ρ measurable_id measurable_fst measurable_snd
    (by rw [Measure.map_id,hf])
  have hmp : MeasurePreserving (Seeds.sampled id f) (β.prod volume) ρ :=
    ⟨Seeds.measurable_sampled measurable_id hm,hl.trans Measure.map_id⟩
  obtain ⟨u,hu⟩ := hs
  let F (y : Y) := Seeds.sampled id f (t y,u y)
  have hF : MeasurePreserving F (τ : Measure Y) ρ := hmp.comp hu
  have hj : MeasurePreserving Prod.snd ρ (τ : Measure Y) := ⟨measurable_snd,hy⟩
  refine ⟨⟨_,hj.comp hF⟩,?_⟩
  have hm' : MeasurableSet {z : B × Y | z.1 ≠ n z.2} :=
    (measurableSet_eq_fun measurable_fst (hn.comp measurable_snd)).compl
  exact (hF.measure_preimage hm'.nullMeasurableSet).le.trans he

variable {I : Type*} {L : Filter I}

omit [MeasurableEq B] in
theorem dominated [Finite B] [MeasurableSingletonClass B] {β : I → Measure B} {α : Measure B}
    [IsProbabilityMeasure α] [∀ i, IsProbabilityMeasure (β i)]
    (h : ∀ b, Tendsto (fun i => (β i).real {b}) L (𝓝 (α.real {b})))
    {c : ℝ≥0∞} (hc : c < 1) :
    ∀ᶠ i in L, c • α ≤ β i := by
  classical
  have hc' := hc.trans ENNReal.one_lt_top
  have h1 : c.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hc'.ne ENNReal.one_ne_top).mpr hc
  have he : ∀ᶠ i in L, ∀ b, c * α {b} ≤ β i {b} := by
    apply eventually_all.mpr
    intro b
    by_cases hz : α {b} = 0
    · simp [hz]
    have hpos : 0 < α.real {b} := ENNReal.toReal_pos hz (measure_ne_top _ _)
    filter_upwards [(h b).eventually (lt_mem_nhds (mul_lt_of_lt_one_left hpos h1))] with i hi
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hc'.ne (measure_ne_top _ _))
      (measure_ne_top _ _)).mp
    rw [ENNReal.toReal_mul]
    exact le_of_lt hi
  filter_upwards [he] with i hi
  intro A
  have hf := A.toFinite
  rw [← hf.coe_toFinset,← sum_measure_singleton,← sum_measure_singleton]
  exact Finset.sum_le_sum fun b _ => hi b

end Szemeredi.Graph
