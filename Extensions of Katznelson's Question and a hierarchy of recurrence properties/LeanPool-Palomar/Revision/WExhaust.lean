module
public import Revision.WAll
public import Revision.WRespect
public import Revision.RSectionAE

/-! Exhaust an almost-sure property by compact sets without requiring the predicate to be Borel. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] (T : System X) (f : X → ℝ)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ : ProbabilityMeasure X}

variable [MetrizableSpace X]

theorem exhaust {P : X → Prop} (h : ∀ᵐ x ∂(μ:Measure X), P x) :
    ∃ F : ℕ → Set X, (∀ i, IsCompact (F i)) ∧ (∀ i, ∀ x ∈ F i, P x) ∧
      ∀ᵐ x ∂(μ:Measure X), ∃ i, x ∈ F i := by
  obtain ⟨A,hs,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  obtain ⟨ε,_,he,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hz : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ht
  choose F hh hc hl using fun i =>
    hm.compl.exists_isCompact_sdiff_lt (measure_ne_top (μ:Measure X) Aᶜ)
      (ENNReal.ofReal_pos.mpr (he i)).ne'
  refine ⟨F,hc,fun i x hx => ?_,?_⟩
  · by_contra h'
    exact hh i hx (hs h')
  apply ae_iff.mpr
  suffices (μ:Measure X) (Aᶜ \ ⋃ i, F i) = 0 by
    refine measure_mono_null ?_ (measure_union_null hn this)
    intro x hx
    by_cases h' : x ∈ A
    · exact Or.inl h'
    · exact Or.inr ⟨h',fun hv => hx (Set.mem_iUnion.mp hv)⟩
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto hz
  exact Eventually.of_forall fun n => (measure_mono (show Aᶜ \ ⋃ i, F i ⊆ Aᶜ \ F n from
    fun _ h' => ⟨h'.1,fun t => h'.2 (Set.mem_iUnion.mpr ⟨n,t⟩)⟩)).trans (hl n).le

end Generic

end Katznelson.Lifting
end
