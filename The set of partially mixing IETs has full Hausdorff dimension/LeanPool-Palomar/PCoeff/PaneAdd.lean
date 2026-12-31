module

public import PCoeff.PaneBlock

/-! # Additivity of chart readings in either direction -/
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


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Stamp

open Prism.Hinge.Strand Prism.Hinge.Thread
variable {l : List (Arrow (Fin k))} {p₁ : Rows (Fin k)}

namespace Pane
variable {I J : Set (ℝ × ℝ)} {r₁ t₁ r₂ t₂ : ℝ}


theorem add (h : MeasurableSet I)
    (hu : block r t a b = block r₁ t₁ u v ∪ block r₂ t₂ s y)
    (hd : Disjoint (block r₁ t₁ u v) (block r₂ t₂ s y)) :
    extent I r t a b = extent I r₁ t₁ u v + extent I r₂ t₂ s y := by
  rw [extent,hu,union_inter_distrib_right,
    measureReal_union (hd.mono inter_subset_left inter_subset_left)
      ((measurable _ _ _ _).inter h)
      (measure_ne_top_of_subset inter_subset_left (finite _ _ _ _))
      (measure_ne_top_of_subset inter_subset_left (finite _ _ _ _))]
  try rfl

theorem across (h : MeasurableSet I) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    extent I r t (a+b) u = extent I r t a u + extent I (r+a) t b u := by
  apply add h
  · rw [block,block,block,← Set.union_prod,Ico_union_Ico_eq_Ico
      (le_add_of_nonneg_right ha) (le_add_of_nonneg_right hb),add_assoc]
  exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.1.2.not_ge h₂.1.1

theorem upward (h : MeasurableSet I) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    extent I r t u (a+b) = extent I r t u a + extent I r (t+a) u b := by
  apply add h
  · rw [block,block,block,← Set.prod_union,Ico_union_Ico_eq_Ico
      (le_add_of_nonneg_right ha) (le_add_of_nonneg_right hb),add_assoc]
  exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2.2.not_ge h₂.2.1

end Pane

end Stamp

end Defect

end PMix.Fixed
