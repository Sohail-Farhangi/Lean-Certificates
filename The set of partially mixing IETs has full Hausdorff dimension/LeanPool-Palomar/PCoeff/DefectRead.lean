module

public import PCoeff.DefectRecord

/-! # Recording the two pieces of a cell on opposite rows -/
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

variable (h : Room m x z d g) (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
namespace Room
include h Z


theorem read_low (hs : |s| ≤ d) (ht : 0 < t) (hu : u ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (L p z i)) (he : P (L p x i+u) y ∈ seek W s t) :
    ∃ w, records p x z s t (L p x i+u) w := by
  have hi : i ≠ m.a := by
    intro hek
    rw [hek,show L p z m.a = 0 by simp [L,m.axis.2.2.1,position]] at hy
    exact (lt_irrefl _) (hy.1.trans_lt hy.2)
  apply h.record Z hs ht _ ((h.left _ hi).trans (le_add_of_nonneg_right hu.1))
    (fun a ha ↦ Z.shift_low ha (h.wide i) hu hy) he
  exact piece_subset_base Z.valid.1 (fun j ↦ (Z.valid.2.2 j).1) Z.widths i
    ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩

theorem read_high (hs : |s| ≤ d) (ht : 0 < t) (hu : u ∈ Ico 0 (x i))
    (hy : y ∈ Ico (L p z i) (roof p z i)) (he : P (L p x i+u) y ∈ seek W s t) :
    ∃ w, records p x z s t (R p x i+u) w := by
  have hi : i ≠ m.b := by
    intro hek
    rw [hek,roof,show R p z m.b = 0 by simp [R,m.axis.2.2.2,position],sub_zero] at hy
    exact (lt_irrefl _) (hy.1.trans_lt hy.2)
  apply h.record Z hs ht _ ((h.right _ hi).trans (le_add_of_nonneg_right hu.1))
    (fun a ha ↦ Z.shift_high ha (h.wide i) hu hy) he
  exact piece_subset_base Z.valid.2.1 (fun j ↦ (Z.valid.2.2 j).2) Z.widths i
    ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩

end Room

end Defect

end PMix.Fixed
