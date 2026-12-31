module

public import PMix.TubeSpill

/-! # Approximating by continuity sets under a finite marginal -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

open scoped ENNReal
variable {T : ℝ → X → X} {E : Set X}


variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [m.InnerRegularCompactLTTop]

theorem approx_open {S : Set X} (hs : MeasurableSet S) {ε : ℝ} (he : 0 < ε) :
    ∃ V : Set X, IsOpen V ∧ m (frontier V) = 0 ∧
      m.real (S \ V) < ε ∧ m.real (V \ S) < ε := by
  obtain ⟨K,hK,hc,h₁⟩ := hs.exists_isCompact_sdiff_lt (measure_ne_top m _)
    (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨U,hU,ho,_,h₂⟩ := hs.exists_isOpen_sdiff_lt (measure_ne_top m _)
    (ENNReal.ofReal_pos.mpr he).ne'
  obtain ⟨d,hd,hsub⟩ := hc.exists_thickening_subset_open ho (hK.trans hU)
  obtain ⟨r,hr,hf⟩ := exists_null_frontier_thickening m K hd
  refine ⟨_,Metric.isOpen_thickening,hf,?_,?_⟩
  · refine lt_of_le_of_lt (measureReal_mono (μ := m) (s₂ := S \ K) ?_) ?_
    · exact fun _ h ↦ ⟨h.1,fun h' ↦ h.2 (Metric.self_subset_thickening hr.1 K h')⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top m _)).mp h₁
  refine lt_of_le_of_lt (measureReal_mono (μ := m) (s₂ := U \ S) ?_) ?_
  · exact fun _ h ↦ ⟨hsub (Metric.thickening_mono hr.2.le K h.1),h.2⟩
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top m _)).mp h₂

end PMix.Isolation
