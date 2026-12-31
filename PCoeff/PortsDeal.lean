module

public import PCoeff.PortsLoss

/-! # Affordable primitive tables -/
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

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}


structure Deal (p : Rows (Fin k)) (x z : Fin k → ℝ) (i : Fin k) (B C : List (Fin k))
    (ε : ℝ) : Prop where
  last : End p i B C
  pos : ∀ l, 0 < x l
  room : z ∈ cone p
  wide : spanLen C x ≤ x i
  cost : loss p x z i C ≤ ε

variable (T : Deal p x z i B C ε)

include T

theorem Deal.fees (j : Fin k) :
    burden p i x z j + fee p x z i j C ≤ ε :=
  expense T.last.valid T.pos T.room T.cost j

theorem Deal.due (j : Fin k) : burden p i x z j ≤ ε :=
  (le_add_of_nonneg_right (fee_nn T.room x i j C)).trans (T.fees j)

theorem Deal.positive : 0 ≤ ε :=
  (burden_pos T.room x i i).trans (T.due i)

theorem Deal.up (j : Fin k) :
    burden p i x z j + alpha p x i j * (L p z i - high p z i j C) ≤ ε :=
  (add_le_add le_rfl (le_add_of_nonneg_right
    (mul_nonneg measureReal_nonneg (sub_nonneg.mpr (low_cap T.room i j))))).trans (T.fees j)

theorem Deal.down (j : Fin k) :
    burden p i x z j + beta p x i j * (-R p z j - low p z i j C) ≤ ε :=
  (add_le_add le_rfl (le_add_of_nonneg_left
    (mul_nonneg measureReal_nonneg (sub_nonneg.mpr (high_cap T.room j))))).trans (T.fees j)

theorem Deal.winner : -R p z i * spanLen C x ≤ ε :=
  (T.last.winner T.pos T.wide z).symm.le.trans (T.due i)

theorem Deal.top (hj : j ≠ i) : L p z j * x j ≤ ε := by
  have h := T.due j
  rw [burden,full_loss _ T.pos (T.last.top_tip T.pos hj)] at h
  exact (le_add_of_nonneg_right (mul_nonneg (T.room.2 _) measureReal_nonneg)).trans h

end Ports

end Riding

end Defect

end PMix.Fixed
