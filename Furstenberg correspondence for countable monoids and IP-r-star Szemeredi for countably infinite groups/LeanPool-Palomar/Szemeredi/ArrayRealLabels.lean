module
public import Szemeredi.ArrayRealCopies

/-!
# Standard labels of fixed law

Although standard Borel decoding need only be measurable, the encoded
law is fixed on the compact binary space. Thus almost every limiting
string is valid and decoding gives exactly the prescribed distribution.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter MeasurableSpace
open scoped Topology
namespace Szemeredi.Seeds.Lists

variable {I Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y]

def labelInverse (Y : Type*) [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] :
    (ℕ → Bool) → Y :=
  ((measurable_mapNatBool Y).measurableEmbedding (injective_mapNatBool Y)).invFun

theorem labelInverse_measurable : Measurable (labelInverse Y) :=
  ((measurable_mapNatBool Y).measurableEmbedding (injective_mapNatBool Y)).measurable_invFun

theorem labelInverse_apply (y : Y) : labelInverse Y (mapNatBool Y y) = y :=
  ((measurable_mapNatBool Y).measurableEmbedding (injective_mapNatBool Y)).leftInverse_invFun y

theorem fixed_label (L : Lists I Ω) (σ : ProbabilityMeasure Ω) (p : Ultrafilter I)
    (τ : ProbabilityMeasure Y) {f : I → Ω → Y} {r : L.Space → ℕ → Bool}
    (hr : Continuous r) (he : ∀ s x, r (L.encode s x) = mapNatBool Y (f s x))
    (hf : ∀ s, MeasurePreserving (f s) (σ : Measure Ω) (τ : Measure Y)) :
    MeasurePreserving (labelInverse Y ∘ r) (L.law σ p : Measure L.Space) (τ : Measure Y) ∧
      ∀ᵐ z ∂(L.law σ p : Measure L.Space), mapNatBool Y (labelInverse Y (r z)) = r z := by
  have hγ := L.readout_tendsto σ p (h := fun s => mapNatBool Y ∘ f s) hr he
  have heq : (L.law σ p).map r = τ.map (mapNatBool Y) := by
    refine tendsto_nhds_unique hγ (tendsto_const_nhds.congr' ?_)
    refine Eventually.of_forall fun s => ProbabilityMeasure.toMeasure_injective ?_
    simp only [ProbabilityMeasure.toMeasure_map, ← Measure.map_map (measurable_mapNatBool Y)
      (hf s).measurable, (hf s).map_eq]
  have hmap : (L.law σ p : Measure L.Space).map r = (τ : Measure Y).map (mapNatBool Y) :=
    congrArg ProbabilityMeasure.toMeasure heq
  constructor
  · refine ⟨labelInverse_measurable.comp hr.measurable, ?_⟩
    have hleft : labelInverse Y ∘ mapNatBool Y = id := funext labelInverse_apply
    rw [← Measure.map_map labelInverse_measurable hr.measurable, hmap,
      Measure.map_map labelInverse_measurable (measurable_mapNatBool Y), hleft, Measure.map_id]
  have hm : MeasurableSet {u | mapNatBool Y (labelInverse Y u) = u} :=
    measurableSet_eq_fun ((measurable_mapNatBool Y).comp labelInverse_measurable) measurable_id
  rw [← ae_map_iff hr.measurable.aemeasurable hm,hmap,ae_map_iff
    (measurable_mapNatBool Y).aemeasurable hm]
  exact Eventually.of_forall fun y => by rw [labelInverse_apply]

end Szemeredi.Seeds.Lists
