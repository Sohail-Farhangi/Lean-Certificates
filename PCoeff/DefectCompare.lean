module

public import PCoeff.DefectWestAll
public import PCoeff.DefectSeek
public import PCoeff.EdgeGood

/-! # Reading small displacement from the right endpoint -/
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

variable (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
include Z


theorem Floor.compare {q : X}
    (hs : |s| ≤ d)
    (h : ∀ r ∈ Icc 0 d, W.H.move (-r) q = P (a-r) y) :
    q ∈ seek W s t ↔ P (first s a) t = P (last s a) 0 := by
  have h₁ : max s 0 ∈ Icc 0 d :=
    ⟨le_max_right _ _,max_le ((le_abs_self s).trans hs) ((abs_nonneg s).trans hs)⟩
  have h₂ : max (-s) 0 ∈ Icc 0 d :=
    ⟨le_max_right _ _,max_le ((neg_le_abs s).trans hs) ((abs_nonneg s).trans hs)⟩
  rw [seek_iff,h _ h₁,h _ h₂,Z.up,add_comm y]
  have H (x r : ℝ) : P x (r+y) = W.V.move y (P x r) := (Z.up _ _ _).symm
  rw [H,show P (a-max (-s) 0) y = W.V.move y (P (a-max (-s) 0) 0) by rw [Z.up,zero_add],
    (W.V.move y).injective.eq_iff]
  rfl

end Defect

end PMix.Fixed
