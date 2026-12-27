module
public import Revision.Loop

/-! Realize the slices of a grid coupling as a joint law with uniform first-coordinate and specified second-coordinate distribution. -/
@[expose] public section
noncomputable section
namespace Katznelson.CompactGrid
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
open scoped ENNReal

variable {G : Type} [MetricSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {m : ℕ} {δ α : ℝ}

def JointLaw (μ : Measure G) (f : Fin m → G) (δ α : ℝ) :=
  ∃ π : ProbabilityMeasure (Fin m × G),
    (∀ j, (π : Measure (Fin m × G)).real {u | u.1 = j} = 1/(m:ℝ)) ∧
    (π : Measure (Fin m × G)).map Prod.snd = μ ∧
    (π : Measure (Fin m × G)).real {u | δ ≤ dist (f u.1) u.2} < α

theorem Coupled.toJoint {μ : Measure G} [IsProbabilityMeasure μ]
    {f : Fin m → G} (h : Coupled μ f δ α) : JointLaw μ f δ α := by
  obtain ⟨K,hK,hm,he,hb⟩ := h
  let ν := ∑ i, (K i).map (Prod.mk i)
  have hi (i : Fin m) : Measurable (Prod.mk i : G → Fin m × G) :=
    measurable_const.prodMk measurable_id
  have hu (A : Set (Fin m × G)) (ha : MeasurableSet A) :
      ν A = ∑ i, K i (Prod.mk i ⁻¹' A) := by
    simp only [ν,Measure.finsetSum_apply,Measure.map_apply (hi _) ha]
  have hv (A : Set G) (ha : MeasurableSet A) : ν (Prod.snd ⁻¹' A) = μ A := by
    rw [hu _ (measurable_snd ha),← he,Measure.finsetSum_apply]
    rfl
  have : IsProbabilityMeasure ν := ⟨(hv _ MeasurableSet.univ).trans (measure_univ (μ:=μ))⟩
  refine ⟨⟨ν,this⟩,?_,?_,?_⟩
  · intro j
    change ν.real _ = _
    rw [measureReal_def,hu {u | u.1 = j} ((measurableSet_singleton j).preimage measurable_fst),
      Finset.sum_eq_single j]
    · have e : Prod.mk j ⁻¹' {u : Fin m × G | u.1 = j} = Set.univ := by ext; simp
      rw [e]; exact hm j
    · intro i _ h
      simp [Set.preimage,h]
    simp
  · ext A ha
    exact (Measure.map_apply measurable_snd ha).trans (hv _ ha)
  have ha : MeasurableSet {u : Fin m × G | δ ≤ dist (f u.1) u.2} :=
    measurableSet_le measurable_const (((measurable_of_countable f).comp measurable_fst).dist measurable_snd)
  change ν.real _ < _
  rw [measureReal_def,hu _ ha,ENNReal.toReal_sum (by intros; finiteness)]
  exact hb


end Katznelson.CompactGrid
end
