module

public import PMix.TubeReal

/-! # The return cost on a subset controls the global clash mass -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

open scoped ENNReal
variable {T : ℝ → X → X} {E : Set X}


variable {Q B : Set X} {L k : ℝ}

theorem payable (ht : Measurable (fun q : X × ℝ ↦ T q.2 q.1))
    (hQ : MeasurableSet Q) (hB : MeasurableSet B) (he : MeasurableSet E) (hs : B ⊆ Q)
    (hk : 0 < k) (hu : ∀ p ∈ B, k ≤ bill T E L p) :
    k * m.real B ≤ (m.prod volume).real (Prod.fst ⁻¹' Q ∩ tube T E L) := by
  let Z := Prod.fst ⁻¹' Q ∩ tube T E L
  have hz : MeasurableSet Z := (hQ.preimage measurable_fst).inter (tube_meas ht he L)
  have hf : m.prod volume Z ≠ ⊤ := ne_top_of_le_ne_top
    (tube_finite m T E L) (measure_mono inter_subset_right)
  have hn : ENNReal.ofReal k * m B ≤ m.prod volume Z := by
    rw [Measure.prod_apply hz,← lintegral_indicator_const hB]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have heq : Prod.mk x ⁻¹' Z = Prod.mk x ⁻¹' tube T E L :=
        Set.ext fun _ ↦ and_iff_right (hs hx)
      dsimp only
      rw [heq]
      exact ENNReal.ofReal_le_of_le_toReal (hu x hx)
    rw [indicator_of_notMem hx]
    exact zero_le
  have ht' := ENNReal.toReal_mono hf hn
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hk.le] at ht'
  exact ht'

end PMix.Isolation
