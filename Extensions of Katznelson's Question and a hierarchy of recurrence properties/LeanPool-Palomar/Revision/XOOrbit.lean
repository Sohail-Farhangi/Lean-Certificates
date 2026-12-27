module
public import Revision.XOGenerator
public import Revision.Accuracy

/-! §1.5. The invariant fibre probability is the image of normalized Haar under any orbit map. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.One
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

variable {K F : Type} [MetricSpace K] [CompactSpace K] [Group K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace F] [MulAction K F] [MulAction.IsPretransitive K F] [MeasurableSMul₂ K F]

theorem haar_orbit (ρ : Measure F) [IsProbabilityMeasure ρ] [SMulInvariantMeasure K F ρ]
    (p : F) : MeasurePreserving (fun k : K => k • p) CompactGrid.law ρ := by
  let ν : Measure K := CompactGrid.law
  have : ν.IsMulRightInvariant := Sampler.law_right
  have hm : Measurable (fun k : K => k • p) := measurable_smul_const p
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  let D : Set (K × F) := (fun y : K × F => y.1 • y.2) ⁻¹' S
  have hD : MeasurableSet D := (measurable_fst.smul measurable_snd) hS
  have hl (k : K) : ρ ((fun x => (k,x)) ⁻¹' D) = ρ S :=
    (measurePreserving_smul k ρ).measure_preimage hS.nullMeasurableSet
  have hr (x : F) : ν ((fun k => (k,x)) ⁻¹' D) = ν ((fun k : K => k • p) ⁻¹' S) := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq K p x
    have hh := (measurePreserving_mul_right ν g).measure_preimage (hm hS).nullMeasurableSet
    simpa only [D,Set.preimage_preimage, mul_smul] using hh
  have he := (Measure.prod_apply_symm (μ:=ν) (ν:=ρ) hD).symm.trans (Measure.prod_apply hD)
  simpa only [hl, hr, lintegral_const, measure_univ, mul_one] using he

end Katznelson.Lifting.One
end
