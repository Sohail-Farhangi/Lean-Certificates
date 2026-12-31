module

public import PCoeff.DefectApart
public import PCoeff.DefectHigh

/-! # Transporting every corner through the common strip -/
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

variable (D : Apart m x d)
include D


/-- Lower the test to the base band, shift, then raise. -/
def second (W : Axes μ) (m : Marks p) (x z : Fin k → ℝ) (g : ℝ) (q : X) :=
  W.V.move (3*g + reach m z) (W.H.move (reach m x) (W.V.move (-(3*g)) q))

theorem transport (hi : i ≠ m.b) (hu : u ∈ Ico 0 d) (hy : y ∈ Ico 0 d) :
    second W m x z g (P (L p x i+u) (L p z i+y)) =
      P (L p x i+u+reach m x) (L p z i+y+reach m z) := by
  have ht := h.target D hi hu
  have ha : L p x i + u ∈ base x :=
    piece_subset_base Z.valid.1 (fun j ↦ (Z.valid.2.2 j).1) Z.widths i
      ⟨le_add_of_nonneg_right hu.1,add_lt_add_right (hu.2.trans_le (h.wide i)) _⟩
  have h₀ : L p z i + y + -(3*g) ∈ Ico (-(4*g)) (4*g) := by
    by_cases hh : i = m.a
    · rw [hh,show L p z m.a = 0 by simp [L,m.axis.2.2.1,position]]
      constructor <;> linarith only [hy.1,hy.2,h.small,h.good]
    constructor <;> linarith only [hy.1,hy.2,h.small,h.good,(h.high i hh).1,(h.high i hh).2]
  have hh := h.trace Z h₀ _ ha _ ht
  rw [add_sub_cancel_left] at hh
  rw [second,Z.up,hh,Z.up]
  congr 1
  ring

omit Z D in
theorem rise : reach m z ∈ Icc (-g) g := by
  have hl := h.high m.l (m.axis.mid m.hl).1
  have hr := h.high m.r (m.axis.mid m.hr).1
  unfold reach
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]

end Room

end Defect

end PMix.Fixed
