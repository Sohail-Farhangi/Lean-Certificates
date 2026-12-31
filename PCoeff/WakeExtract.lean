module

public import PCoeff.WakeRecover
public import PCoeff.WakeFit

/-! # Uniform primitive extraction at a wide column with bounded horizontal drift -/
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


namespace Wake
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Prism.Shape Traverse.Region Return
variable {M₀ : List (Arrow (Fin k))} {J D n₁ : ℕ}


open Thread Mosaic

theorem extract (hR : Room m x z d g) (ha : 0 < height p z ⬝ᵥ x)
    (hsep : Edge.Separated p (height p z))
    (hs' : |p.jump x ⬝ᵥ f| ≤ d) (hv : Above p x z f (1-u))
    (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀) (hx : Independent a₀)
    (hf : Grid (height r₀ (undo M₀ f))) (hl : height r₀ (undo M₀ f) l ≠ 0)
    (hcone : z ∈ cone p) (hr : Start p) (ht : Ends r₀ l i)
    (hz : ∀ j, 0 < height r₀ (undo M₀ z) j)
    (hg : |r₀.jump a₀ l| ≤ a₀ l) (hs : |p.jump x ⬝ᵥ f| ≤ a₀ l)
    (hm : Fit k J D n₁ (a₀ l) (r₀.jump a₀ l) (height r₀ (undo M₀ z) l)
      |p.jump x ⬝ᵥ f| (height p z ⬝ᵥ f) τ)
    (hn : 0 < n₁) (hd : |n₁*r₀.jump a₀ l| ≤ d)
    (hb : 2*|n₁*r₀.jump a₀ l| < a₀ l) :
    Above p x z (pole M₀ l) (1-charge J D*u) := by
  let B := Fabric.make hR
  have := B.std
  have he := Defect.realize hR B.calibrated ha B.unit hs' hv.2
  refine recover hR B.calibrated ha B.unit hsep h hw hn hd ?_ hcone hr ht hz hb
  refine (carry B.floor B.calibrated hR.pos ha h hw hx hf hl hg hs hm).trans ?_
  exact mul_le_mul_of_nonneg_left he (by unfold charge; positivity)

end Wake
end Riding
end Defect
end PMix.Fixed
