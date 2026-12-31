module

public import PMix.TubePayoff

/-! # Choosing a positive height gap on a large part of a source set -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

open scoped ENNReal
variable {T : ℝ → X → X} {E : Set X}


theorem rise_subset {Q : Set X} (hQ : MeasurableSet Q)
    (hf : Measurable f) (h : ∀ p ∈ Q, 0 < f p) {c : ℝ} (hc : c < m.real Q) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ B ⊆ Q, MeasurableSet B ∧ c < m.real B ∧ ∀ p ∈ B, γ < f p := by
  let d := fun j : ℕ ↦ 1 / ((j:ℝ)+1)
  let G := fun j ↦ Q ∩ {p | d j < f p}
  have hG : Monotone G := by
    intro i j hij p hp
    have hd : d j ≤ d i := by unfold d; gcongr
    exact ⟨hp.1,hd.trans_lt hp.2⟩
  have he : Q ⊆ ⋃ i, G i := by
    intro p hp
    have ht : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds (h p hp))).exists
    exact mem_iUnion.mpr ⟨i,hp,hi⟩
  have ht := (ENNReal.tendsto_toReal (measure_ne_top m _)).comp
    (tendsto_measure_iUnion_atTop (μ := m) hG)
  obtain ⟨i,hi⟩ := (ht.eventually (lt_mem_nhds (hc.trans_le (measureReal_mono he)))).exists
  exact ⟨d i,by unfold d; positivity,G i,inter_subset_left,
    hQ.inter (measurableSet_lt measurable_const hf),hi,fun _ hp ↦ hp.2⟩

end PMix.Isolation
