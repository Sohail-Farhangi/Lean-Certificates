module

public import PCoeff.DuneSpan
public import PCoeff.DuneStop

/-! # One terminal sweep and a competing large column -/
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


namespace Dune
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}

open Ria Fjord

open Weir
variable {ε : ℝ}


theorem pair (Z : Floor W p x z d P) (hd : 0 < d) (hc : Calibrated Z hm K) (hk : 0 < K)
    (h : Walk p J r₀) (hw : Widths J x a₀) (hn : l ∉ itinerary J j)
    (h₁ : continued r₀ a₀ b)
    (hf : ∃ U, Traverse.Bank.facing p l U)
    (hx : Independent x) (hy : Independent a₀)
    (hp : 0 < |p.jump x l|) (hp' : 0 < |r₀.jump a₀ j|)
    (hF : Bower.FreePair |p.jump x l| |r₀.jump a₀ j|)
    (hg : |p.jump x l| ≤ N*|s|)
    (hb : 16*(span k N*|s|) ≤ x l) (hb' : 16*(span k N*|s|) ≤ a₀ j)
    (hE : error W s t ≤ u)
    (ha : weight b K (span k N)*u ≤ x l*height p z l)
    (ha' : 32*K*span k N*u ≤ a₀ j*height r₀ (undo J z) j) : False := by
  have Z' : Floor W p x (product ℝ J *ᵥ undo J z) d P := by rw [cancel h]; exact Z
  have hc' : Calibrated Z' hm K := by
    revert Z'
    rw [cancel h]
    intro Z'
    exact hc
  obtain ⟨c,hc₀,Z₀,hc₁⟩ := Barrier.shrink Z' hc' h hw hd j
  obtain ⟨U,hu⟩ := hf
  obtain ⟨β,H⟩ := setup Z h hw hu hx hy hp hp' hF hg hb hb'
  exact stop H Z₀ hn h₁ hu hc hc₁ hk.le hE ha hb' ha'

end Dune
end Riding
end Defect
end PMix.Fixed
