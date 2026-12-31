module

public import PCoeff.BarrierLocal
public import PCoeff.BarrierShrink

/-! # The primitive score is independent of the induction history -/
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

omit [IsFiniteMeasure μ]

namespace Barrier
open Prism.Shape
variable {l h : Fin k}

open Stamp Stamp.Pane
variable {I J : Set (ℝ × ℝ)}


theorem formula {l₀ : List (Arrow (Fin k))} {Z : Floor W p x (product ℝ l₀ *ᵥ z) d P}
    (h : Walk p l₀ r₀) (hf : Prism.Hinge.Thread.Start p) (hw : Widths l₀ x a₀)
    (hr : Room m x (product ℝ l₀ *ᵥ z) d g)
    (he : Edge.Separated p (height p (product ℝ l₀ *ᵥ z)))
    (hI : End r₀ i B C) (hz : 0 ≤ ∑ l, z l) (hx : Independent a₀)
    (hs : 0 < spanLen C a₀) (hl : 2*spanLen C a₀ < a₀ i) (hd : spanLen C a₀ ≤ d)
    (hp : ∀ j, 0 < height r₀ z j)
    (hc : Calibrated Z hm (height p (product ℝ l₀ *ᵥ z) ⬝ᵥ x)) :
    Edge.value p x (product ℝ l₀ *ᵥ z) (pole l₀ i) (-spanLen C a₀) =
      tableScore r₀ a₀ z i C := by
  have ⟨ho,hv⟩ := located h hf hw hr he (hI.jump a₀) hs hl hd hp hI.top hc
  obtain ⟨t,ht,Z',hc'⟩ := shrink Z hc h hw hr.pos i
  exact hv.trans (local_table Z' ht hz hx hI hs (by linarith only [hl,hs]) ho hc')

end Barrier

end Riding

end Defect

end PMix.Fixed
