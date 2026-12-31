module

public import PCoeff.StampNext

/-! # Transport of the support of agreement through an entire induction path -/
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


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem travel (h : Walk p l r₀) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x a₀) (hj : r₀.jump a₀ i = -s)
    (hs : 0 < s) (hl : 2*s < a₀ i) (hd : ∀ j, d ≤ a₀ j)
    (Z : PMix.Zip.Chart W.H P d p x (product ℝ l *ᵥ z))
    (ho : Seen P A (Edge.good p x (pole l i) (-s)) p x (product ℝ l *ᵥ z)) :
    Seen P A (Edge.good r₀ a₀ (Pi.single i 1) (-s)) r₀ a₀ z := by
  induction h generalizing x with
  | nil =>
    rw [hw.2] at ho
    simpa only [pole,show product ℝ ([] : List (Arrow (Fin k))) = 1 from rfl,
      Matrix.one_mulVec] using ho
  | @cons p q r f l he h ih =>
    obtain ⟨y,hy,hw⟩ := hw
    rw [show product ℝ (f::l) = f.matrix ℝ * product ℝ l by rfl,← Matrix.mulVec_mulVec] at Z ho
    have hv := (hd f.winner).trans (Edge.width_mono hw _)
    have H := copies he h hp hf hy hw hj hs hl
    refine ih (he.valid hp) (hf.after (.cons he (.nil _))) hw hj
      (Z.step he hp hy (subt he _) hv) ?_
    exact ho.next Z he hp hy hv (fun a ha ↦ (cross_cut he hp hy i l (-s) a ha).mp) H

end Stamp

end Defect

end PMix.Fixed
