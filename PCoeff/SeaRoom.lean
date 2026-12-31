module

public import PCoeff.SeaWalk
public import PCoeff.FabricMake
public import PCoeff.FlowRealize

/-! # Passage estimate on a suspended chart with a marked entrance -/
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


theorem room (hR : Room m x z d g)
    (ha : 0 < height p z ⬝ᵥ x) (hb : height p z ⬝ᵥ x ≤ 1)
    (hs : |s| ≤ d)
    (hv : (1-u)*(height p z ⬝ᵥ x) ≤ value p x z f s)
    {M : List (Arrow (Fin k))} (h : Walk p M r₀) (hw : Widths M x a₀)
    (hz : 0 ≤ ∑ i, undo M z i) (hx : Independent a₀) :
    Uniform r₀ a₀ (undo M z) s u := by
  let B := Fabric.make hR
  have := B.std
  have he := Defect.realize hR B.calibrated ha B.unit hs hv
  refine walk B.floor B.calibrated hR.pos (t:=height p z ⬝ᵥ f) ?_ h hw hz hx
  exact (mul_le_of_le_one_left measureReal_nonneg hb).trans he

end Sea
end Riding
end Defect
end PMix.Fixed
