module

public import PCoeff.DefectCount

/-! # Splitting a comparison at its intermediate horizontal endpoint -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

variable (W : Axes μ)


omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem cover_miss (s t x y : ℝ) :
    miss W x (t-y) ∪ W.H.move x ⁻¹' miss W (s-x) y ⊆ miss W s t ∪
      (miss W x (t-y) ∩ (W.H.move x ⁻¹' miss W (s-x) y)) := by
  intro p hp
  by_cases h : W.H.move s p = W.V.move t p
  · have he : p ∈ W.H.move x ⁻¹' miss W (s-x) y ↔ p ∈ miss W x (t-y) := by
      change (W.H.move (s-x) (W.H.move x p) ≠ W.V.move y (W.H.move x p)) ↔
        W.H.move x p ≠ W.V.move (t-y) p
      rw [← W.H.add,show x+(s-x) = s by ring,h,← show W.V.move y (W.V.move (t-y) p) = W.V.move t p by
        rw [← W.V.add,sub_add_cancel],ne_comm,Ne, (W.V.move y).injective.eq_iff]
    exact Or.inr (hp.elim (fun h ↦ ⟨h,he.mpr h⟩) (fun h ↦ ⟨he.mp h,h⟩))
  exact Or.inl h


theorem split (s t x y : ℝ) :
    error W x (t-y) + error W (s-x) y ≤ error W s t +
      2 * μ.real (miss W (-x) (-(t-y)) ∩ miss W (s-x) y) := by
  have h := cover (μ:=μ) ((measurable W (s-x) y).preimage (W.hor x).measurable)
    (cover_miss W s t x y)
  unfold error
  rw [← (W.hor x).measureReal_preimage ((measurable W _ _).inter
    (measurable W _ _)).nullMeasurableSet,preimage_inter,mirror]
  rwa [(W.hor x).measureReal_preimage (measurable W _ _).nullMeasurableSet] at h

end Defect

end PMix.Fixed
