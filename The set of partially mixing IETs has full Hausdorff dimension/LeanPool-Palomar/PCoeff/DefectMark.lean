module

public import PCoeff.DefectClash

/-! # Tracking a patch by the cost of leaving it -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

variable {W : Axes μ} {d M a b η : ℝ}

variable {R L : ℝ}


/-- A diagnostic set is almost preserved by any vertical move which is
close to a horizontal move. -/
structure Mark (W : Axes μ) (E : Set X) (K : ℝ) : Prop where
  m : MeasurableSet E
  pos : 0 ≤ K
  exits : ∀ s t : ℝ, μ.real (E \ (W.V.move t ⁻¹' E)) ≤ K * error W s t

omit [MeasurableEq X] in
theorem Mark.survive (h : Mark W E K) (s t : ℝ) :
    μ.real E ≤ μ.real (E ∩ (W.V.move t ⁻¹' E)) + K * error W s t := by
  have h₁ : E ⊆ (E ∩ (W.V.move t ⁻¹' E)) ∪ (E \ (W.V.move t ⁻¹' E)) := by
    intro p hp
    by_cases he : p ∈ W.V.move t ⁻¹' E
    · exact Or.inl ⟨hp,he⟩
    exact Or.inr ⟨hp,he⟩
  exact (measureReal_mono h₁).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (h.exits s t)))


omit [MeasurableEq X] in
theorem Mark.inter (h : Mark W E K) (h' : Mark W F R) : Mark W (E ∩ F) (K+R) where
  m := h.m.inter h'.m
  pos := add_nonneg h.pos h'.pos
  exits s t := by
    have h₁ : ((E ∩ F) \ (W.V.move t ⁻¹' (E ∩ F))) ⊆
        (E \ (W.V.move t ⁻¹' E)) ∪ (F \ (W.V.move t ⁻¹' F)) := by
      rintro p ⟨⟨he,hf⟩,hn⟩
      by_cases hi : W.V.move t p ∈ E
      · exact Or.inr ⟨hf,fun hj ↦ hn ⟨hi,hj⟩⟩
      exact Or.inl ⟨he,hi⟩
    rw [add_mul]
    exact (measureReal_mono h₁).trans
      ((measureReal_union_le _ _).trans (add_le_add (h.exits s t) (h'.exits s t)))

end Defect

end PMix.Fixed
