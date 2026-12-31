module

public import PCoeff.KeelCarry
public import PCoeff.SeaRoom
public import PCoeff.StrandPole
public import PCoeff.TraversePair
public import PCoeff.ArcValue

/-! # Bringing an induced comparison back to the original winning-value inequality -/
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


namespace Keel
variable {l : Fin k} {N : ℕ}

open Prism.Shape Traverse.Region
variable {β : Bool} {A₀ B₀ w₀ : ℝ}


open PMix.Fixed.Return
variable {M₀ : List (Arrow (Fin k))} {N₀ : ℕ}

theorem recover (hR : Room m x z d g) (hc : Calibrated Z hm (height p z ⬝ᵥ x))
    (ha : 0 < height p z ⬝ᵥ x) (hμ : μ.real Set.univ = 1)
    (hs : Edge.Separated p (height p z)) (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (hl : |r₀.jump a₀ l| ≤ d) (hp : 0 < height r₀ (undo M₀ z) l)
    (he : error W (r₀.jump a₀ l) (height r₀ (undo M₀ z) l) ≤ u) :
    Above p x z (pole M₀ l) (1-u) := by
  have hv := exact_value hR hc hl hs hp (Traverse.cost_label h Z.valid z l)
  rw [transported,vector_one] at hv
  rw [Above,pole_jump h Z.valid hw,pole,hv,seek_mass W hμ,mul_comm (1-u)]
  exact ⟨fun j ↦ hl.trans (hR.wide j),mul_le_mul_of_nonneg_left (sub_le_sub_left he _) ha.le⟩

end Keel
end Riding
end Defect
end PMix.Fixed
