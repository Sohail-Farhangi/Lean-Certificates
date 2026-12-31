module

public import PCoeff.CompletedLevels

/-! # Theorem C in the form (1.1), with the two error functions displayed -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lebesgue

theorem expansion_error {F : ℝ → ℝ≥0∞} {k : ℕ} {c : ℝ}
    (h : Fixed.Expansion k F c) :
    ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
      ∀ u ∈ Ioo (0:ℝ) 1, (F u).toReal =
        (↑(k-1 : ℕ) : ℝ) - (c + e u) * (u^(k-1) * Real.log (1/u)) := by
  refine ⟨fun u ↦ (Fixed.ambient k - (F u).toReal) / Fixed.scale k u - c, ?_, ?_⟩
  · simpa using (show Tendsto (fun u ↦ (Fixed.ambient k - (F u).toReal) /
      Fixed.scale k u) (𝓝[>] 0) (𝓝 c) from h).sub_const c
  intro u hu
  change _ = Fixed.ambient k - (c + (_ - c)) * Fixed.scale k u
  rw [add_comm c, sub_add_cancel, div_mul_cancel₀ _ (Fixed.scale_pos k hu).ne', sub_sub_cancel]

/-- A single positive finite real constant works for all four expansions.
The two remainders are allowed to depend on the cut convention. -/
theorem theoremC_completed (k : ℕ) (hk : 4 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : Bool, ∃ eP eD : ℝ → ℝ,
      Tendsto eP (𝓝[>] 0) (𝓝 0) ∧ Tendsto eD (𝓝[>] 0) (𝓝 0) ∧
      ∀ u ∈ Ioo (0:ℝ) 1,
        (Pdim k g u).toReal =
          (↑(k-1 : ℕ) : ℝ) - (c + eP u) * (u^(k-1) * Real.log (1/u)) ∧
        (Ddim k g u).toReal =
          (↑(k-1 : ℕ) : ℝ) - (c + eD u) * (u^(k-1) * Real.log (1/u)) := by
  obtain ⟨c,hc,h⟩ := Fixed.theoremC k hk
  refine ⟨c,hc,fun g ↦ ?_⟩
  obtain ⟨eP,hP,hP'⟩ := expansion_error (h g).1
  obtain ⟨eD,hD,hD'⟩ := expansion_error (h g).2
  rw [Pdim_eq, Ddim_eq]
  exact ⟨eP,eD,hP,hD,fun u hu ↦ ⟨hP' u hu,hD' u hu⟩⟩

end PMix.Lebesgue
