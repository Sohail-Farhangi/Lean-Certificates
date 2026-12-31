module

public import PCoeff.DefectRoom

/-! # Isolating a single horizontal difference of cut coordinates -/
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

variable {v' : ℝ}


def reach (m : Marks p) (x : Fin k → ℝ) := L p x m.r - L p x m.l

structure Apart (m : Marks p) (x : Fin k → ℝ) (d : ℝ) : Prop where
  min : d ≤ reach m x
  last : reach m x + d ≤ x m.b
  unique : ∀ i j, |L p x i + reach m x - L p x j| < d → i = m.l ∧ j = m.r

variable (h : Room m x z d g) (D : Apart m x d)
include h

theorem Room.left_margin (hi : i ≠ m.a) : x m.a ≤ L p x i := by
  rw [L,m.axis.2.2.1,position,ite_eq_right hi]
  exact le_add_of_nonneg_right
    (position_nonneg _ _ (fun j ↦ h.pos.trans_le (h.wide j)))

theorem Room.right_margin (hi : i ≠ m.b) :
    L p x i + x m.b ≤ ∑ j, x j := by
  have hp := m.axis.1
  have hx : ∀ i, 0 < x i := fun i ↦ h.pos.trans_le (h.wide _)
  have hh : i ∈ m.a::m.A := by
    have h' := (hp.2.2 i).1
    simpa [m.axis.2.2.1,hi] using h'
  have he : position (m.a::m.A) x i ≤ spanLen (m.a::m.A) x := by
    obtain ⟨U,V,he,hn⟩ := List.eq_append_cons_of_mem hh
    rw [he,position_at _ _ hn,spanLen_append]
    exact le_add_of_nonneg_right (spanLen_nonneg _ hx)
  rw [← spanLen_full hp.1 (fun j ↦ (hp.2.2 j).1),L,m.axis.2.2.1,
    show m.a :: (m.A ++ [m.b]) = (m.a :: m.A) ++ [m.b] from rfl,
    position_in _ _ hh,spanLen_append,show spanLen [m.b] x = x m.b by simp [spanLen]]
  exact add_le_add_left he _

include D in
theorem Room.target (hi : i ≠ m.b) (hu : u ∈ Ico 0 d) :
    L p x i+u+reach m x ∈ base x := by
  have ho := position_nonneg p.top i (fun j ↦ h.pos.trans_le (h.wide j))
  change 0 ≤ L p x i at ho
  exact ⟨by linarith only [ho,hu.1,h.pos,D.min],
    by linarith only [h.right_margin hi,hu.2,D.last]⟩

end Defect

end PMix.Fixed
