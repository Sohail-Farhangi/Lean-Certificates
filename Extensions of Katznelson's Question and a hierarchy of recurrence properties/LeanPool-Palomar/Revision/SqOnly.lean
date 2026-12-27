module
public import Revision.SqLaw
public import Revision.SqMap

/-! All invariant probabilities are the pushforward of a single Haar probability. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


open Paper Rotations
variable {a : Plane} (R : Run a)

theorem Run.proj (ha : Total a) (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving R.skew μ μ) : MeasurePreserving Prod.fst μ circleLaw := by
  have hm : MeasurePreserving Prod.fst μ (μ.map Prod.fst) := ⟨measurable_fst,rfl⟩
  have h : Semiconj Prod.fst R.skew (fun x => a.1+x) :=
    fun x => add_comm _ _
  have : IsProbabilityMeasure (μ.map Prod.fst) := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have he := only ha.first _ (hm.of_semiconj hμ h (measurable_const.add measurable_id))
  exact ⟨measurable_fst,he⟩

theorem Run.unique_formula (ha : Total a) (μ : Measure Plane)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving R.skew μ μ) :
    μ = (Measure.addHaarMeasure (whole Plane)).map R.undo := by
  have hh := (R.proj ha μ hμ).quasiMeasurePreserving.ae R.ae_shift
  have ht := law_of_intertwining R hμ (by
    filter_upwards [hh] with x hx
    have he : R.cob x.1 = R.transfer (x.1+a.1) - R.transfer x.1 := hx
    apply Prod.ext
    · exact add_comm x.1 a.1
    simp [shear,skew,he]
    abel)
  have : IsProbabilityMeasure (μ.map R.shear) :=
    (Measure.isProbabilityMeasure_map_iff R.measurable_shear.aemeasurable).mpr inferInstance
  rw [← only ha _ ht, Measure.map_map R.measurable_undo R.measurable_shear,R.recover,
    Measure.map_id]

theorem Run.unique (ha : Total a) : ∃! μ, (action R.skew).InvariantLaw μ := by
  obtain ⟨μ,hμ⟩ := (action R.skew).invariant_exists
  refine ⟨μ,hμ,fun ν hν => ProbabilityMeasure.toMeasure_injective ?_⟩
  exact (R.unique_formula ha _ ((invariant_iff _ _).mp hν)).trans
    (R.unique_formula ha _ ((invariant_iff _ _).mp hμ)).symm

end Katznelson.Square
end
