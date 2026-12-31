module

public import PMix.Alignment
public import PMix.TrailRead

/-! # Transferring an eventual pointwise inclusion to attainable mass -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

theorem near_of_inclusion {T : ℝ → ℝ} {S : Set Plane}
    (hs : volume S ≠ ⊤) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (E : ℝ → ℕ → Set Plane)
    (he : ∀ ε j, volume (E ε j) = μ (nearSet T (k j) ε))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᵐ p : Plane, p ∈ S → ∀ᶠ j in atTop, p ∈ E ε j) :
    AttainsNear T (volume.real S) := by
  intro b hb ε hε N
  by_cases hn : b < 0
  · exact ⟨N, le_rfl, hn.trans_le measureReal_nonneg⟩
  let F : ℕ → Set Plane := fun i ↦ {p | ∀ j ≥ i, p ∈ E ε j}
  have hm : Monotone F := fun _ _ hi _ hp j hj ↦ hp j (hi.trans hj)
  have hS : volume S ≤ volume (⋃ i, F i) := by
    apply measure_mono_ae
    filter_upwards [h ε hε] with p hp hs'
    exact mem_iUnion.mpr (eventually_atTop.1 (hp hs'))
  have hh : ENNReal.ofReal b < volume S := by
    rwa [ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt hn) hs]
  obtain ⟨j,hj,hj'⟩ := ((hk.eventually (eventually_ge_atTop N)).and
    ((tendsto_measure_iUnion_atTop (μ := volume) hm).eventually (lt_mem_nhds
      (hh.trans_le hS)))).exists
  have hx : volume (F j) ≤ μ (nearSet T (k j) ε) := by
    rw [← he ε j]
    exact measure_mono fun _ hp ↦ hp j le_rfl
  exact ⟨k j,hj,(ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt hn) (measure_ne_top _ _)).mp
    (lt_of_lt_of_le hj' hx)⟩

end PMix.Reversal
