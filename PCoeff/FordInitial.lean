module

public import PCoeff.FordTotal
public import PCoeff.SprayReduce

/-! # The total fresh width in an initial comparison -/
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


namespace Ford
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}

open Glen
variable {D : Set ℝ} {m₂ : ℕ}

open Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}

theorem initial (hR : Room m x z d g) (ha : 0 < height p z ⬝ᵥ x)
    (hs' : |p.jump x ⬝ᵥ f| ≤ d) (hv : Above p x z f (1-u))
    (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (hs : Simple r₀) (hx : Independent a₀)
    (hi : Terminal r₀.top l ∨ Terminal r₀.bottom l)
    (hk : k < N) (he : 0 < |p.jump x ⬝ᵥ f|) (hg : 0 < |r₀.jump a₀ l|)
    (hl : |r₀.jump a₀ l| ≤ N*|p.jump x ⬝ᵥ f|)
    (h₁ : 4*|r₀.jump a₀ l| ≤ a₀ l) (h₂ : 4*(need N*|p.jump x ⬝ᵥ f|) ≤ a₀ l)
    (h' : Walk r₀ M₃ r₁) (hw' : Widths M₃ a₀ b₀) (hi' : l ∉ itinerary M₃ i)
    (hg' : 0 < |r₁.jump b₀ i|) (hb' : 8*|r₁.jump b₀ i| ≤ b₀ i)
    (he' : 8*((N+1)*|p.jump x ⬝ᵥ f|) ≤ b₀ i)
    (hD : MeasurableSet D) :
    volume.real (Entries r₀ a₀ l D (L r₁ b₀ i) (b₀ i) (r₁.jump b₀ i)) ≤
      levy (height p z ⬝ᵥ x) N u (r₀.jump a₀ l) (a₀ l*height r₀ (undo M₀ z) l) +
      levy (height p z ⬝ᵥ x) N u (r₁.jump b₀ i) (b₀ i*height r₁ (undo (M₀++M₃) z) i) := by
  let B := Fabric.make hR
  have := B.std
  have hE := Defect.realize hR B.calibrated ha B.unit hs' hv.2
  have Z' : Floor B.axes p x (product ℝ M₀ *ᵥ undo M₀ z) d B.put := by
    rw [cancel h]; exact B.floor
  have hc' : Calibrated Z' B.mput (height p z ⬝ᵥ x) := by
    revert Z'
    rw [cancel h]
    intro Z'
    exact B.calibrated
  obtain ⟨c,hc₀,Z₀,hc₁⟩ := Barrier.shrink Z' hc' h hw hR.pos l
  rw [undo_append h h']
  exact Ford.total Z₀ hc₀ hc₁ ha.le hs hx hi hk he hg hl h₁ h₂ h' hw' hi' hg' hb' he' hE hD

end Ford
end Riding
end Defect
end PMix.Fixed
