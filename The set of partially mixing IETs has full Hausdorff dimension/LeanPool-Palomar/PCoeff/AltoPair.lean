module

public import PCoeff.AltoReady

/-! # Inverse time lower bound at a pair of induced columns -/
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


namespace Alto
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}


theorem pair [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) (hd : 0 < d) (hc : Calibrated Z hm K) (hk : 0 < K)
    (h : Walk p J r₀) (hw : Widths J x a₀) (hn : l ∉ itinerary J j)
    (h₁ : Ready p x z f s u K l)
    (h₂ : Ready r₀ a₀ (undo J z) (undo J f) s u K j)
    (hs : p.jump x ⬝ᵥ f = s) (ht : 0 < t) (hE : error W s t ≤ u) (hu : u ≤ 1/20) :
    K ≤ 40*t*volume.real (Ford.Passage J l j r₀ a₀) := by
  have Z' : Floor W p x (product ℝ J *ᵥ undo J z) d P := by rw [cancel h]; exact Z
  have hc' : Calibrated Z' hm K := by
    revert Z'
    rw [cancel h]
    intro Z'
    exact hc
  obtain ⟨c,hc₀,Z₀,hc₁⟩ := Barrier.shrink Z' hc' h hw hd j
  have he := transport_jump h Z.valid a₀ (undo J f)
  rw [← (h.width_iff.mp hw).2,cancel h,Arc.dual (h.valid Z.valid),dotProduct_comm _ a₀] at he
  have hs' : x ⬝ᵥ height p f = s := by rwa [Arc.dual Z.valid,dotProduct_comm _ x] at hs
  have hA := h₁.use Z hd hc hk hs' ht hE hu
  have hB := h₂.use Z₀ hc₀ hc₁ hk (he.symm.trans hs) ht hE hu
  exact forced Z Z₀ hc₁ hk h hw hn ht (hE.trans hu) h₂.gap hB.1 hA.2
    (mul_pos (Z.widths _) (Z.high _)) hB.2 (mul_pos (Z₀.widths _) (Z₀.high _))

end Alto
end Riding
end Defect
end PMix.Fixed
