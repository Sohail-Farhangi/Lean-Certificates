module

public import PMix.OrbitMeet
public import PMix.CutComplex

/-! # Finite nets for unit phases and a uniform heavy ball -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


abbrev UnitPhases := Metric.sphere (0 : ℂ) 1

theorem phase_net {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset UnitPhases, ∀ z : ℂ, ‖z‖ = 1 →
      ∃ c ∈ s, ‖z-c.val‖ < ε := by
  have hh : UnitPhases ⊆ ⋃ c : UnitPhases, Metric.ball c.val ε :=
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self he⟩
  obtain ⟨s,hs⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover
    _ (fun _ ↦ Metric.isOpen_ball) hh
  refine ⟨s,?_⟩
  intro z hz
  obtain ⟨c,hc,h⟩ := mem_iUnion₂.mp (hs (by simp [hz] : z ∈ Metric.sphere (0:ℂ) 1))
  exact ⟨c,hc,by simpa only [Metric.mem_ball,dist_eq_norm] using h⟩

theorem heavy_phase [IsProbabilityMeasure m] {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ f : X → ℂ, (∀ x, ‖f x‖ = 1) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ d ≤ m.real {x | ‖f x-c‖ < ε} := by
  obtain ⟨s,hs⟩ := phase_net he
  refine ⟨1/((s.card:ℝ)+1),by positivity,?_⟩
  intro f hf
  let E (c : UnitPhases) := {x | ‖f x-c.val‖ < ε}
  have hu : univ ⊆ ⋃ c ∈ s, E c := by
    intro x _
    obtain ⟨c,hc,h⟩ := hs (f x) (hf x)
    exact mem_iUnion₂.mpr ⟨c,hc,h⟩
  have ht := (measureReal_mono (μ:=m) hu (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
  rw [probReal_univ] at ht
  by_contra hn
  have hz (c : UnitPhases) (_ : c ∈ s) : m.real (E c) ≤ 1/((s.card:ℝ)+1) :=
    le_of_not_gt fun h ↦ hn ⟨c.val,by simp,h.le⟩
  have hl := ht.trans (Finset.sum_le_sum hz)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at hl
  linarith

end PMix.Twist
