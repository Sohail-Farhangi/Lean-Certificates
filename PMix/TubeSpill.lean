module

public import PMix.TubeOpen

/-! # Small positive shifts lose arbitrarily little area from a fixed source set -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

open scoped ENNReal
variable {T : ℝ → X → X} {E : Set X}


variable {Q : Set X} {L ε : ℝ} {S : ℕ → ℝ → X → X}
  {π : X → ℝ × ℝ}

theorem spill_small (ht : ∀ i, Measurable (fun q : X × ℝ ↦ S i q.2 q.1))
    (hv : ∀ i s, MeasurePreserving (S i s) m m)
    (hp : MeasurableEmbedding π)
    (hs : ∀ x s, 0 ≤ s → Tendsto (fun i ↦ π (S i s x)) atTop (𝓝 (π x)))
    (hQ : MeasurableSet Q) (hl : 0 < L) (he : 0 < ε) :
    ∀ᶠ i in atTop, (m.prod volume).real (spill (S i) Q L) < ε := by
  let ν := m.map π
  have hπ : MeasurePreserving π m ν := ⟨hp.measurable,rfl⟩
  have hq := hp.measurableSet_image' hQ
  have he' := half_pos he
  obtain ⟨U,hU,ho,_,hu⟩ := hq.exists_isOpen_sdiff_lt (measure_ne_top ν _)
    (ENNReal.ofReal_pos.mpr (div_pos he' hl)).ne'
  let V := π ⁻¹' (U \ π '' Q)
  have hb := ho.measurableSet.diff hq
  have hf : m.real V * L < ε/2 := by
    rw [← lt_div_iff₀ hl]
    unfold V
    rw [hπ.measureReal_preimage hb.nullMeasurableSet]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν _)).mp hu
  filter_upwards [(spill_open (m := m) ht hp.measurable hs hQ ho hU L).eventually
    (gt_mem_nhds he')] with i hi
  let F := Prod.fst ⁻¹' Q ∩ tube (S i) (π ⁻¹' U)ᶜ L
  have ha : spill (S i) Q L ⊆ F ∪ tube (S i) V L := by
    rintro p ⟨hp',h₁,h₂⟩
    by_cases h : π (S i p.2 p.1) ∈ U
    · exact .inr ⟨h₁,h,fun h' ↦ h₂ (by obtain ⟨x,hx,heq⟩ := h'; exact hp.injective heq ▸ hx)⟩
    exact .inl ⟨hp',h₁,h⟩
  have hu' := ne_top_of_le_ne_top (tube_finite m (S i) (π ⁻¹' U)ᶜ L)
    (measure_mono (show F ⊆ _ from inter_subset_right))
  refine ((measureReal_mono ha (measure_union_ne_top hu' (tube_finite m _ _ _))).trans
    (measureReal_union_le _ _)).trans_lt ?_
  rw [tube_real (ht i) (hv i) (show MeasurableSet V from hb.preimage hp.measurable) hl]
  exact (add_lt_add hi hf).trans_eq (add_halves ε)

end PMix.Isolation
