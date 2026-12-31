module

public import PCoeff.FlowRealize
public import PCoeff.DefectRecordExists

/-! # Seeing the full agreement set in the starting section -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


omit [MeasurableEq X] [IsFiniteMeasure μ]


theorem exact_zone (h : Room m x z d g) (Z : Floor W p x z d P)
    (hm : Measurable (Function.uncurry P)) (hs : |s| ≤ d)
    (he : Edge.Separated p (height p z)) (ht : 0 < t)
    (hw : cost (height p z) w = t) (i : Fin k) :
    (cell Z hm i).pull (seek W s t) =
      zone (Edge.good p x (vector w) s) (L p x i) (x i) 0 (L p z i) ∪
      zone (Edge.good p x (vector w) s) (R p x i) (x i) (L p z i) (roof p z i) := by
  apply Set.Subset.antisymm _ (by rw [← hw]; exact recover Z hm hs h.wide _ _)
  rintro ⟨u,y⟩ ⟨⟨hu,hy⟩,hq⟩
  change u ∈ Ico 0 (x i) at hu
  change y ∈ Ico 0 (height p z i) at hy
  change P (L p x i+u) y ∈ seek W s t at hq
  rw [height_roof] at hy
  rcases lt_or_ge y (L p z i) with hy'|hy'
  · obtain ⟨v,hv⟩ := h.read_low Z hs ht hu ⟨hy.1,hy'⟩ hq
    exact Or.inl (zone_mem hu ⟨hy.1,hy'⟩ (hv.good he hw))
  obtain ⟨v,hv⟩ := h.read_high Z hs ht hu ⟨hy',hy.2⟩ hq
  exact Or.inr (zone_mem hu ⟨hy',hy.2⟩ (hv.good he hw))

end Defect

end PMix.Fixed
