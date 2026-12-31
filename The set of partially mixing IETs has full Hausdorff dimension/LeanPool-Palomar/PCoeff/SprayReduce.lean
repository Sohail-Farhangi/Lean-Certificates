module

public import PCoeff.SprayTransfer

/-! # Reducing a long comparison at any qualifying tower cut -/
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


namespace Spray
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake Prism.Shape Traverse.Region Return
variable {J D n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

theorem via_towers (Z : Floor W p x z d P) (hc : Calibrated Z hm K)
    (hd : 0 < d) (hK : 0 < K)
    (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (hr : Fit k J D n₁ (a₀ l) (r₀.jump a₀ l) (height r₀ (undo M₀ z) l)
      |s| r τ) (R : ℝ)
    (hu : error W s t ≤ u) (hb : Thin r₀ a₀ (undo M₀ z) l r (K * (R*u))) :
    error W (n₁*r₀.jump a₀ l) (n₁*height r₀ (undo M₀ z) l) ≤
      budget R J D * u := by
  have Z' : Floor W p x (product ℝ M₀ *ᵥ undo M₀ z) d P := by rw [cancel h]; exact Z
  have hc' : Calibrated Z' hm K := by
    revert Z'
    rw [cancel h]
    intro Z'
    exact hc
  obtain ⟨c,hc₀,Z₀,hc₁⟩ := Barrier.shrink Z' hc' h hw hd l
  exact Spray.transfer Z₀ hc₁ hc₀ hK R hr hu hb

open Thread Mosaic

theorem reduce (hR : Room m x z d g) (ha : 0 < height p z ⬝ᵥ x)
    (hsep : Edge.Separated p (height p z))
    (hs' : |p.jump x ⬝ᵥ f| ≤ d) (hv : Above p x z f (1-u))
    (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (hcone : z ∈ cone p) (hr : Start p) (ht : Ends r₀ l i)
    (hz : ∀ j, 0 < height r₀ (undo M₀ z) j)
    (hm : Fit k J D n₁ (a₀ l) (r₀.jump a₀ l) (height r₀ (undo M₀ z) l)
      |p.jump x ⬝ᵥ f| r τ) (R : ℝ)
    (hD : Thin r₀ a₀ (undo M₀ z) l r ((height p z ⬝ᵥ x) * (R*u)))
    (hn : 0 < n₁) (hd : |n₁*r₀.jump a₀ l| ≤ d)
    (hb : 2*|n₁*r₀.jump a₀ l| < a₀ l) :
    Above p x z (pole M₀ l) (1-budget R J D*u) := by
  let B := Fabric.make hR
  have := B.std
  have he := Defect.realize hR B.calibrated ha B.unit hs' hv.2
  refine Wake.recover hR B.calibrated ha B.unit hsep h hw hn hd ?_ hcone hr ht hz hb
  exact Spray.via_towers B.floor B.calibrated hR.pos ha h hw hm R he hD

end Spray
end Riding
end Defect
end PMix.Fixed
