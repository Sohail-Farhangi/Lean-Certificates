module

public import PCoeff.DefectMark

/-! # Transporting diagnostic tests by the two actions -/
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


omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem Mark.vertical (h : Mark W E K) (b : ℝ) :
    Mark W (W.V.move b ⁻¹' E) K where
  m := h.m.preimage (W.ver b).measurable
  pos := h.pos
  exits s t := by
    have he : (W.V.move b ⁻¹' E \ W.V.move t ⁻¹' (W.V.move b ⁻¹' E)) =
        W.V.move b ⁻¹' (E \ W.V.move t ⁻¹' E) := by
      ext p
      simp only [Set.mem_sdiff,mem_preimage,← W.V.add,add_comm t b]
    rw [he,(W.ver b).measureReal_preimage
        (h.m.diff (h.m.preimage (W.ver t).measurable)).nullMeasurableSet]
    exact h.exits s t

theorem Mark.parallel (h : Mark W E K) (a : ℝ) :
    Mark W (W.H.move a ⁻¹' E) (K+2) where
  m := h.m.preimage (W.hor a).measurable
  pos := add_nonneg h.pos (by norm_num)
  exits s t := by
    have hi : (W.H.move a ⁻¹' E \ W.V.move t ⁻¹' (W.H.move a ⁻¹' E)) ⊆
        W.H.move a ⁻¹' (E \ W.V.move t ⁻¹' E) ∪ clash W a t := by
      rintro p ⟨hp,he⟩
      by_cases h' : p ∈ clash W a t
      · exact Or.inr h'
      refine Or.inl ⟨hp,?_⟩
      change W.V.move t (W.H.move a p) ∉ E
      rw [Classical.not_not.mp (show ¬ W.V.move t (W.H.move a p) ≠ W.H.move a
        (W.V.move t p) from h')]
      exact he
    refine (measureReal_mono hi).trans ((measureReal_union_le _ _).trans ?_)
    rw [(W.hor a).measureReal_preimage
        (h.m.diff (h.m.preimage (W.ver t).measurable)).nullMeasurableSet,add_mul]
    exact add_le_add (h.exits s t) (control W a t s)

end Defect

end PMix.Fixed
