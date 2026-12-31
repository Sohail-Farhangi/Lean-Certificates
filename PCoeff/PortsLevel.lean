module

public import PCoeff.PortsContour

/-! # Loss paid for heights above the level left by the terminal shear -/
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

variable (T : Deal p x z i B C ε)

include T

theorem Deal.signed_level (hf : Solitary p) (hj : j ∈ C) :
    low p z i j C ≤ max 0 (height p z i - ∑ l, z l) := by
  apply low_le (le_max_left ..)
  intro y hy
  have hv := (Cord.lower_bound hf T.last hj hy.2).1
  have hs : L p z i + z i = ∑ l, z l :=
    (show Terminal p.top i from T.last.top).total T.last.valid.1 (fun l ↦ (T.last.valid.2.2 l).1) z
  have hr := le_max_right (0:ℝ) (height p z i - ∑ l, z l)
  rw [height_roof,roof] at hr ⊢
  linarith only [hv,hs,hr]

theorem Deal.shear (hf : Solitary p) (hj : j ∈ C) :
    (height p z j - max 0 (height p z i - ∑ l, z l)) * x j ≤ ε :=
  (mul_le_mul_of_nonneg_right (sub_le_sub_left (T.signed_level hf hj) _)
    (T.pos j).le).trans (T.suffix_loss hj)

end Ports

end Riding

end Defect

end PMix.Fixed
