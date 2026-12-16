module
public import Katznelson.DoubleLift

@[expose] public section
noncomputable section
namespace Katznelson.Double
open Set MeasureTheory Paper TopologicalSpace

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetrizableSpace X] [CompactSpace X] (T : X ≃ₜ X) {μ ν : ProbabilityMeasure (X × Bool)}

omit [MetrizableSpace X] [CompactSpace X] in
theorem marginal (h : (action (lift T)).InvariantLaw μ) :
    (action T).InvariantLaw (μ.map Prod.fst) := by
  apply (invariant_iff _ _).mpr
  refine ⟨T.continuous.measurable,?_⟩
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map T.continuous.measurable measurable_fst]
  have he : (T : X → X) ∘ Prod.fst = Prod.fst ∘ action (lift T) 2 := by
    funext p
    obtain ⟨x,b⟩ := p
    rw [Function.comp_apply,Function.comp_apply,two]
  rw [he,← Measure.map_map measurable_fst ((action (lift T)).cont 2).measurable,(h 2).map_eq]

def slice (A : Set X) (b : Bool) : Set (X × Bool) := A ×ˢ {b}

omit [TopologicalSpace X] [BorelSpace X] [MetrizableSpace X] [CompactSpace X] in
theorem slice_meas {A : Set X} (h : MeasurableSet A) (b : Bool) : MeasurableSet (slice A b) :=
  h.prod (measurableSet_singleton b)

omit [MetrizableSpace X] [CompactSpace X] in
theorem level_eq (h : (action (lift T)).InvariantLaw μ)
    {A : Set X} (ha : MeasurableSet A) :
    (μ : Measure (X × Bool)) (slice A false) = (μ : Measure (X × Bool)) (slice A true) := by
  have he : lift T ⁻¹' slice A true = slice A false := by
    ext ⟨x,b⟩
    cases b <;> simp [slice]
  rw [← he]
  exact ((invariant_iff _ _).mp h).measure_preimage (slice_meas ha _).nullMeasurableSet

omit [MetrizableSpace X] [CompactSpace X] in
theorem split_mass (h : (action (lift T)).InvariantLaw μ)
    {A : Set X} (ha : MeasurableSet A) :
    ((μ.map Prod.fst : ProbabilityMeasure X) : Measure X) A =
      2 * (μ : Measure (X × Bool)) (slice A false) := by
  have he : (Prod.fst : X × Bool → X) ⁻¹' A = slice A false ∪ slice A true := by
    ext ⟨x,b⟩
    cases b <;> simp [slice]
  have hd : Disjoint (slice A false) (slice A true) := by
    rw [Set.disjoint_left]
    rintro ⟨x,b⟩ ⟨_,hb⟩ ⟨_,hb'⟩
    simp at hb hb'
    exact Bool.false_ne_true (hb.symm.trans hb')
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_fst ha,he,
    measure_union hd (slice_meas ha _),← level_eq T h ha,two_mul]

omit [MetrizableSpace X] [CompactSpace X] in
theorem same_law (h : (action (lift T)).InvariantLaw μ)
    (g : (action (lift T)).InvariantLaw ν) (he : μ.map Prod.fst = ν.map Prod.fst) : μ = ν := by
  have low (A : Set X) (ha : MeasurableSet A) :
      (μ : Measure (X × Bool)) (slice A false) = (ν : Measure (X × Bool)) (slice A false) := by
    have hh := split_mass T h ha
    rw [he,split_mass T g ha] at hh
    exact (ENNReal.mul_right_inj (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num)).mp hh.symm
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro B hB
  let A (b : Bool) := (fun x => (x,b)) ⁻¹' B
  have ha (b) : MeasurableSet (A b) := hB.preimage (measurable_id.prodMk measurable_const)
  have he' : B = slice (A false) false ∪ slice (A true) true := by
    ext ⟨x,b⟩
    cases b <;> simp [slice,A]
  have hd : Disjoint (slice (A false) false) (slice (A true) true) := by
    rw [Set.disjoint_left]
    rintro ⟨x,b⟩ ⟨_,hb⟩ ⟨_,hb'⟩
    simp at hb hb'
    exact Bool.false_ne_true (hb.symm.trans hb')
  rw [he',measure_union hd (slice_meas (ha _) _),measure_union hd (slice_meas (ha _) _),
    ← level_eq T h (ha _),← level_eq T g (ha _),low _ (ha _),low _ (ha _)]

theorem unique_lift [Nonempty X] (h : ∃! μ, (action T).InvariantLaw μ) :
    ∃! μ, (action (lift T)).InvariantLaw μ := by
  obtain ⟨m,_,hm⟩ := h
  obtain ⟨u,hu⟩ := (action (lift T)).invariant_exists
  exact ⟨u,hu,fun v hv => same_law T hv hu
    ((hm _ (marginal T hv)).trans (hm _ (marginal T hu)).symm)⟩

end Katznelson.Double
end
