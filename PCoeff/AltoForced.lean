module

public import PCoeff.AltoLow
public import PCoeff.AltoHeight

/-! # Flux forced by two sampled columns -/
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


theorem forced [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) {d₁ : ℝ} (Z₁ : Floor W r₀ a₀ (undo J z) d₁ P)
    (hc : Calibrated Z₁ hm K) (hk : 0 < K) (h : Walk p J r₀) (hw : Widths J x a₀)
    (hn : l ∉ itinerary J j) (ht : 0 < t) (hE : error W s t ≤ 1/20)
    (hg : 4*|r₀.jump a₀ j| ≤ a₀ j) (hL : K ≤ 8*(t*|r₀.jump a₀ j|))
    (h₁ : Plentiful W (inside P p x z l (Ico 0 (x l))) (5*s) (5*t) a K) (ha : 0 < a)
    (h₂ : Plentiful W (inside P r₀ a₀ (undo J z) j (Ico 0 (a₀ j))) (5*s) (5*t) b K) (hb : 0 < b) :
    K ≤ 40*t*volume.real (Ford.Passage J l j r₀ a₀) := by
  have h₀ := repeat_cost W s t 5
  norm_num at h₀
  have hh := pipeline Z Z₁ hc hk h hw hn h₁ ha h₂ hb
  have h₃ := low Z₁ hc hk (height_le Z₁ hc hk ht.le hg hL)
    (show error W (5*s) (5*t) ≤ 1/4 by linarith only [h₀,hE])
    (Ford.passage_meas Z₁.valid Z₁.widths J l j) (fun _ hv ↦ hv.1) hh
  linarith only [h₃]

end Alto
end Riding
end Defect
end PMix.Fixed
