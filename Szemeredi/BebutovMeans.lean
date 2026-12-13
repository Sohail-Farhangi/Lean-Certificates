module

public import Szemeredi.Bebutov
public import Szemeredi.StateExtension

/-! # Nonparadoxical values and means on the ambient bounded functions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Szemeredi.Envelope Szemeredi.Amenable
open scoped BoundedContinuousFunction
namespace Szemeredi.Bebutov

variable {G : Type*} [Group G] (D : Set G)

def retract (x : hull D) : exactOrbit D := by
  classical
  exact if h : x.val ∈ exactOrbit D then ⟨x.val,h⟩ else name D 1

theorem retract_incl (x : exactOrbit D) : retract D (incl D x) = x := by
  simp [retract,incl,x.prop]

theorem incl_retract {x : hull D} (hx : x.val ∈ exactOrbit D) : incl D (retract D x) = x := by
  rw [retract,dite_eq_left hx]
  rfl

variable [Countable G]

theorem measurable_retract : Measurable (retract D) := by
  classical
  have hm : Measurable (fun x : hull D => (retract D x).val) := by
    have he : (fun x : hull D => (retract D x).val) = fun x =>
        if x.val ∈ exactOrbit D then x.val else (name D 1).val := by
      funext x
      by_cases h : x.val ∈ exactOrbit D <;> simp [retract,h]
    rw [he]
    exact Measurable.ite (measurable_subtype_coe (exactOrbit_closed D).measurableSet)
      measurable_subtype_coe measurable_const
  exact hm.subtype_mk

/-- Every law on the hereditary hull supported by the ordinary orbit closure
is the image of an invariant law there. -/
theorem law_of_supported (μ : ProbabilityMeasure (hull D)) (hi : Invariant μ)
    (hs : ∀ᵐ x ∂(μ : Measure (hull D)), x.val ∈ exactOrbit D) :
    ∃ ν : ProbabilityMeasure (exactOrbit D), (ν : Measure _).map (incl D) = (μ : Measure _) ∧
      ∀ s, MeasurePreserving (move D s) (ν : Measure _) ν := by
  let ν := μ.map (retract D)
  have hm := measurable_retract D
  have he : (ν : Measure (exactOrbit D)).map (incl D) = (μ : Measure (hull D)) := by
    rw [show (ν : Measure (exactOrbit D)) = (μ : Measure _).map (retract D) from rfl,
      Measure.map_map (incl_continuous D).measurable hm]
    exact (Measure.map_congr (hs.mono fun _ hx => incl_retract D hx)).trans Measure.map_id
  refine ⟨ν,he,fun s => ⟨(move_continuous D s).measurable,?_⟩⟩
  calc
    _ = (ν : Measure (exactOrbit D)).map (retract D ∘ shift D s ∘ incl D) := by
      congr 1
      funext x
      exact (retract_incl D (move D s x)).symm
    _ = _ := by
      rw [← Measure.map_map hm ((continuous_shift D s).measurable.comp (incl_continuous D).measurable),
        ← Measure.map_map (continuous_shift D s).measurable (incl_continuous D).measurable,he,
        (hi s).map_eq]
      rfl

theorem integral_generator (ν : ProbabilityMeasure (exactOrbit D)) :
    (∫ x, coord D ℝ 1 x ∂(ν : Measure _)) = ((ν : Measure _).map (incl D)).real (hit D) := by
  have hm := (incl_continuous D).measurable
  have he : (coord D ℝ 1 : exactOrbit D → ℝ) = (incl D ⁻¹' hit D).indicator 1 := by
    funext x
    change (if x.val 1 = true then (1:ℝ) else 0) = _
    by_cases h : x.val 1 = true <;> simp [h,hit,incl]
  rw [measureReal_def,Measure.map_apply hm (hit_clopen D).isClosed.measurableSet]
  rw [he]
  exact integral_indicator_one (hm (hit_clopen D).isClosed.measurableSet)

variable [TopologicalSpace G] [DiscreteTopology G]

def Admissible (m : Mean G) : Prop :=
  ∀ s, ∀ f ∈ algebra D ℝ, m.M (tr s f) = m.M f

omit [Countable G] in
theorem indicator_eq : ind D = gen D ℝ 1 := by
  ext g
  rw [gen_apply,one_mul,ind_apply]

theorem value_of_mean (m : Mean G) (hm : Admissible D m) : m.M (ind D) ∈ npValues D := by
  obtain ⟨ν,hν⟩ := realize m (name D)
  have hi (s : G) : MeasurePreserving (move D s) (ν : Measure _) ν := by
    refine ⟨(move_continuous D s).measurable,?_⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map (move_continuous D s).measurable.aemeasurable
      f.continuous.aestronglyMeasurable]
    let w := f.toContinuousMap.comp ⟨move D s,move_continuous D s⟩
    change (∫ x, w x ∂(ν : Measure _)) = _
    rw [hν _ w.continuous,hν _ f.continuous]
    have hv : evaluate D ℝ f.toContinuousMap ∈ algebra D ℝ := by
      rw [← evaluate_onto]
      exact ⟨_,rfl⟩
    have ht := hm s _ hv
    rw [show tr s _ = _ from intertwine D ℝ s f.toContinuousMap] at ht
    exact ht
  refine ⟨ν.map (incl D),fun s => ⟨(continuous_shift D s).measurable,?_⟩,?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (continuous_shift D s).measurable
      (incl_continuous D).measurable]
    change (ν : Measure _).map (incl D ∘ move D s) = _
    rw [← Measure.map_map (incl_continuous D).measurable (move_continuous D s).measurable,(hi s).map_eq]
  · rw [ProbabilityMeasure.toMeasure_map]
    rw [ae_map_iff (incl_continuous D).measurable.aemeasurable
      (measurable_subtype_coe (exactOrbit_closed D).measurableSet)]
    exact Eventually.of_forall fun x => x.prop
  rw [ProbabilityMeasure.toMeasure_map,← integral_generator,hν _ (coord D ℝ 1).continuous,indicator_eq]
  rfl

theorem mean_of_value {r : ℝ} (hr : r ∈ npValues D) :
    ∃ m : Mean G, Admissible D m ∧ m.M (ind D) = r := by
  obtain ⟨μ,hi,hx,rfl⟩ := hr
  obtain ⟨ν,he,hν⟩ := law_of_supported D μ hi hx
  obtain ⟨m,hm⟩ := (State.integrate ν).extension (name D) (dense_name D)
  have hu (f : C(exactOrbit D,ℝ)) : m.M (evaluate D ℝ f) = ∫ x, f x ∂(ν : Measure _) :=
    hm f _ (fun _ => rfl)
  refine ⟨m,fun s f hf => ?_,?_⟩
  · rw [← evaluate_onto] at hf
    obtain ⟨u,rfl⟩ := hf
    change m.M (translate ℝ s (evaluate D ℝ u)) = m.M (evaluate D ℝ u)
    rw [intertwine,hu,hu]
    change (∫ x, u (move D s x) ∂(ν : Measure _)) = _
    rw [← integral_map (hν s).measurable.aemeasurable u.continuous.aestronglyMeasurable,
      (hν s).map_eq]
  rw [indicator_eq,gen,hu,integral_generator,he]

end Szemeredi.Bebutov
