module

public import PMix.OrbitSphere
public import PMix.CutComplex

/-! # A heavy ball for the conditional sample on a tower -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


theorem weighted_phase {ε : ℝ} (he : 0 < ε) {b : ℝ} (hb : 0 < b) :
    ∃ d > 0, ∀ {X : Type} [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m], ∀ Y : Set X, b ≤ m.real Y → ∀ f : X → ℂ, (∀ x, ‖f x‖ = 1) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ d ≤ m.real (Y ∩ {x | ‖f x-c‖ < ε}) := by
  obtain ⟨s,hs⟩ := phase_net he
  refine ⟨b/((s.card:ℝ)+1),by positivity,?_⟩
  intro X _ m _ Y hY f hf
  let E (c : UnitPhases) := Y ∩ {x | ‖f x-c.val‖ < ε}
  have hu : Y ⊆ ⋃ c ∈ s, E c := by
    intro x hx
    obtain ⟨c,hc,h⟩ := hs (f x) (hf x)
    exact mem_iUnion₂.mpr ⟨c,hc,hx,h⟩
  have ht := (measureReal_mono (μ:=m) hu (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  have h₀ := hY.trans ht
  by_contra hn
  have hz (c : UnitPhases) (_ : c ∈ s) : m.real (E c) ≤ b/((s.card:ℝ)+1) :=
    le_of_not_gt fun h ↦ hn ⟨c.val,by simp,h.le⟩
  have hl := h₀.trans (Finset.sum_le_sum hz)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (by positivity)] at hl
  linarith

end PMix.Twist
