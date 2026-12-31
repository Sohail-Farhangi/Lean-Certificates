module

public import PMix.VariationPair

/-! # Recurrence of bounded observations on a stationary space -/
@[expose] public section
noncomputable section
namespace PMix.Observation
open Set Filter MeasureTheory MeasurableSpace
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ] {T : Ω → Ω}

theorem visit (h : MeasurePreserving T ρ ρ) {s : Set Ω} (hs : MeasurableSet s) :
    ∀ᵐ x ∂ρ, x ∈ s → ∃ᶠ n in atTop, T^[n] x ∈ s := by
  let A := ⋃ i : ℕ, T^[i] ⁻¹' s
  have ha : MeasurableSet A := MeasurableSet.iUnion fun i ↦ hs.preimage (h.iterate i).measurable
  have hi (k : ℕ) : T^[k] ⁻¹' A ⊆ A := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show T^[k] x ∈ A from hx)
    exact mem_iUnion.mpr ⟨i+k,by rw [mem_preimage,Function.iterate_add_apply]; exact hi⟩
  have he (k : ℕ) : T^[k] ⁻¹' A =ᵐ[ρ] A :=
    ae_eq_of_subset_of_measure_ge (hi k)
      ((h.iterate k).measure_preimage ha.nullMeasurableSet).ge
      (ha.preimage (h.iterate k).measurable).nullMeasurableSet (measure_ne_top _ _)
  filter_upwards [ae_all_iff.mpr he] with x hx hx'
  rw [frequently_atTop]
  intro k
  have h0 : x ∈ A := mem_iUnion.mpr ⟨0,hx'⟩
  have hk : T^[k] x ∈ A := (iff_of_eq (hx k)).mpr h0
  obtain ⟨i,hi⟩ := mem_iUnion.mp hk
  exact ⟨i+k,Nat.le_add_left k i,by rw [Function.iterate_add_apply]; exact hi⟩

end PMix.Observation
