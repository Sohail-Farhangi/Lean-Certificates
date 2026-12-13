module
public import Szemeredi.ArrayPhysical
public import Szemeredi.GraphTests

/-! # Array laws on countable lists of moving bits -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Topology
open Szemeredi.Seeds.Table

namespace Szemeredi.Seeds

variable {I Ω U : Type*} [m₀ : MeasurableSpace Ω]

structure Lists (I Ω : Type*) [MeasurableSpace Ω] where
  tests : Set (Obs I Ω)
  countable : tests.Countable

namespace Lists

variable (L : Lists I Ω)

instance testCountable : Countable L.tests := L.countable.to_subtype

abbrev Space := L.tests → Bool

def coord (a : Obs I Ω) (z : L.Space) : Bool := by
  classical
  exact if ha : a ∈ L.tests then z ⟨a, ha⟩ else false

theorem coord_mem {a : Obs I Ω} (ha : a ∈ L.tests) (z : L.Space) :
    L.coord a z = z ⟨a,ha⟩ := by simp [coord,ha]

theorem continuous_coord (a : Obs I Ω) : Continuous (L.coord a) := by
  unfold coord
  by_cases h : a ∈ L.tests
  · simp only [dite_eq_left h]
    exact continuous_apply _
  simp only [dite_eq_right h]
  exact continuous_const

theorem measurable_coord (a : Obs I Ω) : Measurable (L.coord a) :=
  (L.continuous_coord a).measurable

def encode (s : I) (x : Ω) : L.Space := fun i => readBit s i.val x

theorem measurable_encode (s : I) : Measurable (L.encode s) :=
  Measurable.of_eval fun i => measurable_readBit _ i.val

theorem coord_encode {a : Obs I Ω} (ha : a ∈ L.tests) (s : I) :
    L.coord a ∘ L.encode s = readBit s a :=
  funext fun _ => L.coord_mem ha _

abbrev visible (C : Set (Obs I Ω)) : MeasurableSpace L.Space :=
  generated L.coord (L.tests ∩ C)

theorem visible_le (C : Set (Obs I Ω)) : L.visible C ≤ (inferInstance : MeasurableSpace L.Space) :=
  generated_le L.coord L.measurable_coord _

theorem visible_mono {C D : Set (Obs I Ω)} (h : C ⊆ D) :
    L.visible C ≤ L.visible D :=
  generateFrom_mono (image_mono (inter_subset_inter Subset.rfl h))

theorem visible_iUnion {J : Type*} (C : J → Set (Obs I Ω)) :
    L.visible (⋃ j, C j) = ⨆ j, L.visible (C j) := by
  refine le_antisymm (generateFrom_le ?_) (iSup_le fun j => L.visible_mono (subset_iUnion _ j))
  rintro _ ⟨a,⟨ha,hh⟩,rfl⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hh
  exact (le_iSup (fun j => L.visible (C j)) j) _ (event_meas L.coord ⟨ha,hj⟩)

def law (μ : ProbabilityMeasure Ω) (p : Ultrafilter I) : ProbabilityMeasure L.Space :=
  Graph.limit p (fun s => μ.map (L.encode s))

theorem law_tendsto (μ : ProbabilityMeasure Ω) (p : Ultrafilter I) :
    Tendsto (fun s => μ.map (L.encode s)) (p : Filter I) (𝓝 (L.law μ p)) :=
  Graph.limit_tendsto _ _

theorem clopen_tendsto (μ : ProbabilityMeasure Ω) (p : Ultrafilter I)
    {E : Set L.Space} (he : IsClopen E) :
    Tendsto (fun s => (μ : Measure Ω).real (L.encode s ⁻¹' E)) (p : Filter I)
      (𝓝 ((L.law μ p : Measure L.Space).real E)) := by
  apply (Graph.clopen_tendsto (L.law_tendsto μ p) he).congr'
  exact Eventually.of_forall fun s => congrArg ENNReal.toReal
    (μ.map_apply' (L.measurable_encode s).aemeasurable he.isOpen.measurableSet)

theorem score_tendsto (μ : ProbabilityMeasure Ω) (p : Ultrafilter I)
    {A P D : Finset (Obs I Ω)} (q : (P → Bool) → ℚ)
    (ha : (A : Set (Obs I Ω)) ⊆ L.tests)
    (hp : (P : Set (Obs I Ω)) ⊆ L.tests)
    (hd : (D : Set (Obs I Ω)) ⊆ L.tests) :
    Tendsto (fun s => ∫ x, score (readBit s) A P q D x ∂(μ : Measure Ω)) (p : Filter I)
      (𝓝 (∫ z, score L.coord A P q D z ∂(L.law μ p : Measure L.Space))) := by
  have hc := continuous_score L.coord (A := A) (D := D) q L.continuous_coord
  let g := BoundedContinuousFunction.mkOfCompact ⟨_,hc⟩
  have ht := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt.tendsto.comp
    (L.law_tendsto μ p)
  apply ht.congr'
  refine Eventually.of_forall fun s => ?_
  change (∫ z, score L.coord A P q D z ∂((μ : Measure Ω).map (L.encode s))) = _
  rw [integral_map (L.measurable_encode s).aemeasurable hc.measurable.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (congrFun
    (congr_score L.coord (L.encode s) q (fun i h => L.coord_encode (ha h) s)
      (fun i h => L.coord_encode (hp h) s) (fun i h => L.coord_encode (hd h) s))))

end Lists
end Szemeredi.Seeds
