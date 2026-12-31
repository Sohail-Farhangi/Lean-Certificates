module

public import PMix.TubePay

/-! # Integrating local displacement over a subset of the source -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

open scoped ENNReal
variable {T : ℝ → X → X} {E : Set X}


variable {Q B : Set X} {L k : ℝ}

theorem bill_bound_subset (ht : Measurable (fun q : X × ℝ ↦ T q.2 q.1))
    (hv : ∀ t, MeasurePreserving (T t) m m) (hQ : MeasurableSet Q)
    (hB : MeasurableSet B) (he : MeasurableSet E) (hs : B ⊆ Q) (hl : 0 < L) (hk : 0 < k)
    (hu : ∀ p ∈ B, k ≤ bill T E L p) :
    k * m.real B ≤ m.real (Q ∩ E) * L + (m.prod volume).real (spill T Q L) := by
  have ha : Prod.fst ⁻¹' Q ∩ tube T E L ⊆ tube T (Q ∩ E) L ∪ spill T Q L := by
    rintro p ⟨hp,h₁,h₂⟩
    by_cases h : T p.2 p.1 ∈ Q
    · exact .inl ⟨h₁,h,h₂⟩
    exact .inr ⟨hp,h₁,h⟩
  have hf := ne_top_of_le_ne_top (tube_finite m T Qᶜ L)
    (measure_mono (show spill T Q L ⊆ _ from inter_subset_right))
  rw [← tube_real ht hv (hQ.inter he) hl]
  exact (payable ht hQ hB he hs hk hu).trans ((measureReal_mono ha
    (measure_union_ne_top (tube_finite m _ _ _) hf)).trans (measureReal_union_le _ _))

end PMix.Isolation
