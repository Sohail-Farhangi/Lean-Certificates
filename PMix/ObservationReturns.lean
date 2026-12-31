module

public import PMix.ObservationVisit

/-! # Recurrence of bounded observations on a stationary space -/
@[expose] public section
noncomputable section
namespace PMix.Observation
open Set Filter MeasureTheory MeasurableSpace
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ] {T : Ω → Ω}

theorem observation_returns (h : MeasurePreserving T ρ ρ) {f : Ω → ℝ} (hf : Measurable f) :
    ∀ᵐ x ∂ρ, Tendsto (fun n ↦ f (T^[n] x)) atTop (𝓝 0) → f x = 0 := by
  have hr (q : ℚ) := visit h (s := {x | (q : ℝ) < |f x|})
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf))
  filter_upwards [ae_all_iff.mpr hr] with x hx ht
  by_contra hn
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (abs_pos.mpr hn)
  have he := ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < q by simpa using hq))
  obtain ⟨n,ha,hb⟩ := ((hx q hq').and_eventually he).exists
  exact (lt_asymm ha hb)

end PMix.Observation
