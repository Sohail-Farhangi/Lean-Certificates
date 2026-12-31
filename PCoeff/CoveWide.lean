module

public import PCoeff.CoveHeights

/-! # All three horizontal margins from a single width test -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}

namespace Rails
variable (L₀ : Rails p i j U V B)
include L₀


theorem wide (hx : ∀ m, 0 ≤ x m) (hτ : 0 ≤ τ) (hw : Wide x s u τ i j B) :
    Wide x s u τ j i U ∧ Wide x s u τ i i (V++U) := by
  have he : spanLen (V++U) x = spanLen B x := by
    rw [spanLen_append,L₀.span,add_comm]
  have hu := Shape.span0 U hx
  have hv := Shape.span0 V hx
  have hu' : spanLen U x ≤ spanLen B x := by rw [L₀.span]; linarith
  exact ⟨⟨hw.right,hw.left,⟨hu,hu'.trans hw.width.2⟩,
    hw.price.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left hu' _) hτ)⟩,
    ⟨hw.left,hw.left,he.symm ▸ hw.width,by rw [he]; exact hw.price⟩⟩

end Rails

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
