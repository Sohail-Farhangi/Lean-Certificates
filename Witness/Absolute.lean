module
public import Witness.Quotient
/-! Haar quotient law gives absolute continuity by the two-sheet
description; no measurable disintegration is required. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {θ : C1 → C1}

theorem lift_ac (h : Measurable θ) {ν : Measure Square}
    (hp : MeasurePreserving (quotient θ) ν area) : ν ≪ area := by
  intro s hs
  obtain ⟨A,ha,hm,hn⟩ := exists_measurable_superset_of_null hs
  let B := A ∪ H ⁻¹' A
  have hb : MeasurableSet B := hm.union (hm.preimage H_preserves.measurable)
  have hz : area B = 0 := by
    unfold B
    exact measure_union_null hn ((H_preserves.measure_preimage hm.nullMeasurableSet).trans hn)
  let E := choosePoint θ ⁻¹' B
  have he : MeasurableSet E := hb.preimage (choosePoint_meas h)
  have hu : quotient θ ⁻¹' E = B := by
    ext p
    change choosePoint θ (quotient θ p) ∈ B ↔ p ∈ B
    rcases preimages θ p with hl|hl
    · exact iff_of_eq (congrArg (· ∈ B) hl.symm)
    · conv_rhs => rw [hl]
      simp only [B,mem_union,mem_preimage]
      rw [H_twice _,or_comm]
  have h1 := hp.measure_preimage he.nullMeasurableSet
  have h2 := (quotient_measure h).measure_preimage he.nullMeasurableSet
  rw [hu] at h1 h2
  exact measure_mono_null (ha.trans subset_union_left) (h1.trans (h2.symm.trans hz))
end Witness.Torus
