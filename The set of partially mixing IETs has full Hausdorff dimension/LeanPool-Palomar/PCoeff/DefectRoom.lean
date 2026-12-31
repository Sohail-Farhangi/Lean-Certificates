module

public import PCoeff.OrderMarks
public import PCoeff.DefectLine
public import PCoeff.DefectWest

/-! # A standard section with uniform upper and lower flag lengths -/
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


/-- The interior seams lie in a single horizontal band. -/
structure Room (m : Marks p) (x z : Fin k → ℝ) (d g : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ g
  wide : ∀ i, d ≤ x i
  high : ∀ i, i ≠ m.a → L p z i ∈ Icc (4*g) (5*g)
  deep : ∀ i, i ≠ m.b → 4*g ≤ -R p z i

variable (h : Room m x z d g)

namespace Room
include h
theorem good : 0 < g := h.pos.trans_le h.small

theorem tall (i : Fin k) : 4*g ≤ roof p z i := by
  rw [roof]
  by_cases ha : i = m.a
  · subst i
    rw [show L p z m.a = 0 by simp [L,m.axis.2.2.1,position],zero_sub]
    exact h.deep _ m.axis.2.1
  have h₁ := (h.high _ ha).1
  by_cases hb : i = m.b
  · subst i
    rw [show R p z m.b = 0 by simp [R,m.axis.2.2.2,position],sub_zero]
    exact h₁
  linarith only [h₁,h.deep _ hb,h.good]

theorem left (i : Fin k) (hi : i ≠ m.a) : d ≤ L p x i := by
  rw [L,m.axis.2.2.1,position,ite_eq_right hi]
  exact (h.wide _).trans (le_add_of_nonneg_right
    (position_nonneg _ _ (fun j ↦ h.pos.trans_le (h.wide j))))

theorem right (i : Fin k) (hi : i ≠ m.b) : d ≤ R p x i := by
  rw [R,m.axis.2.2.2,position,ite_eq_right hi]
  exact (h.wide _).trans (le_add_of_nonneg_right
    (position_nonneg _ _ (fun j ↦ h.pos.trans_le (h.wide j))))

end Room

end Defect

end PMix.Fixed
