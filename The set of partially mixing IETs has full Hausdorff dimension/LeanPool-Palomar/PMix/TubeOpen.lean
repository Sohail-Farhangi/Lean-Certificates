module

public import PMix.TubeReal
public import PMix.ChartDominated

/-! # Movement out of an open neighborhood vanishes in mean -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

open scoped ENNReal
variable {T : ℝ → X → X} {E : Set X}


open PMix.Reversal
variable {Q : Set X} {L ε : ℝ} {S : ℕ → ℝ → X → X}
  {π : X → (ℝ × ℝ)}

theorem spill_open (ht : ∀ i, Measurable (fun q : X × ℝ ↦ S i q.2 q.1))
    (hp : Measurable π) (hs : ∀ x s, 0 ≤ s → Tendsto (fun i ↦ π (S i s x)) atTop (𝓝 (π x)))
    (hQ : MeasurableSet Q) {U : Set (ℝ × ℝ)} (ho : IsOpen U) (hu : π '' Q ⊆ U) (L : ℝ) :
    Tendsto (fun i ↦ (m.prod volume).real (Prod.fst ⁻¹' Q ∩ tube (S i) (π ⁻¹' U)ᶜ L))
      atTop (𝓝 0) := by
  rw [← measureReal_empty (μ := m.prod (volume : Measure ℝ))]
  apply area_limit (MeasurableSet.univ.prod measurableSet_Ico) (cylinder_finite m L)
    (fun i ↦ (hQ.preimage measurable_fst).inter
      (tube_meas (ht i) (ho.measurableSet.preimage hp).compl _))
    MeasurableSet.empty (fun i ↦ inter_subset_right.trans (tube_subset _ _ _))
  refine .of_forall fun p ↦ ?_
  simp only [iff_false,mem_empty_iff_false]
  by_cases h : p.1 ∈ Q ∧ p.2 ∈ Ico (0:ℝ) L
  · filter_upwards [(hs p.1 p.2 h.2.1).eventually (ho.eventually_mem (hu ⟨p.1,h.1,rfl⟩))]
      with i hi using fun he ↦ he.2.2 hi
  exact .of_forall fun _ h' ↦ h ⟨h'.1,h'.2.1⟩

end PMix.Isolation
