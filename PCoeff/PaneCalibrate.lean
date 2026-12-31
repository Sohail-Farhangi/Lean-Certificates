module

public import PCoeff.PaneTravel

/-! # Calibrating a shortened suspension floor -/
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


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem calibrate {Z : Floor W p x (product ℝ l *ᵥ z) d P}
    (hc : Calibrated Z hm t) (h : Walk p l r₀) (hw : Widths l x a₀)
    (hd : ∀ j, d ≤ a₀ j) (hK : 0 < K) (hh : ∀ i, K ≤ height p (product ℝ l *ᵥ z) i) :
    Calibrated (shorten Z h hw hd hK hh) hm t := by
  intro A hA
  rw [hc _ hA]
  simp only [read_eq]
  exact travel h Z.valid hw hd Z.toChart hm hA

end Pane

end Stamp

end Defect

end PMix.Fixed
