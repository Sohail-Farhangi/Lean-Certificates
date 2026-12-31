module

public import PCoeff.AltoReach
public import PCoeff.AltoFive

/-! # Both estimates at an arbitrary induced cut -/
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

theorem carry [StandardBorelSpace X] [IsProbabilityMeasure μ] (Z : Floor W p x z d P) (hc : Calibrated Z hm K)
    (hd : 0 < d) (hK : 0 < K)
    (h : Walk p J r₀) (hw : Widths J x a₀) (hx : Independent a₀)
    (hf : Grid (height r₀ (undo J f))) 
    (hg : 4*|r₀.jump a₀ l| ≤ a₀ l) (hs : 5*|p.jump x ⬝ᵥ f| ≤ a₀ l)
    (ht : 0 < t) (hb : 10*K*error W (p.jump x ⬝ᵥ f) t < a₀ l*height r₀ (undo J z) l)
    (hl : |p.jump x ⬝ᵥ f| * height r₀ (undo J z) l < t*|r₀.jump a₀ l|)
    (hS : error W (p.jump x ⬝ᵥ f) t ≤ 1/20) :
    K ≤ 8*(t*|r₀.jump a₀ l|) ∧
    Plentiful W (inside P r₀ a₀ (undo J z) l (Ico 0 (a₀ l)))
      (5*(p.jump x ⬝ᵥ f)) (5*t) (a₀ l*height r₀ (undo J z) l) K := by
  have Z' : Floor W p x (product ℝ J *ᵥ undo J z) d P := by rw [cancel h]; exact Z
  have hc' : Calibrated Z' hm K := by
    revert Z'
    rw [cancel h]
    intro Z'
    exact hc
  obtain ⟨c,hc₀,Z₀,hc₁⟩ := Barrier.shrink Z' hc' h hw hd l
  have he := transport_jump h Z.valid a₀ (undo J f)
  rw [← (h.width_iff.mp hw).2,cancel h,Arc.dual (h.valid Z.valid),dotProduct_comm _ a₀] at he
  exact ⟨Alto.reach Z₀ hc₀ hc₁ hK hx hf he.symm hs hg ht hb hl hS,
    five Z₀ hc₀ hc₁ hK hx hf he.symm hs hg ht hb hl⟩


end Alto
end Riding
end Defect
end PMix.Fixed
