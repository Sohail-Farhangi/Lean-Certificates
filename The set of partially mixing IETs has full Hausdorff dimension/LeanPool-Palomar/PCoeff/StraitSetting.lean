module

public import PCoeff.FjordLimit
public import PCoeff.FerryTrapped
public import PCoeff.StraitSpan

/-! # Assumptions for comparing two separated columns -/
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


namespace Strait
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


structure Setting (Z : Floor W p x z d P) (J : List (Arrow (Fin k)))
    (r₀ : Rows (Fin k)) (a₀ : Fin k → ℝ) (l j : Fin k) (β γ : Bool)
    (s : ℝ) (N M₁ : ℕ) : Prop where
  walk : Walk p J r₀
  widths : Widths J x a₀
  avoid : l ∉ itinerary J j
  facing : ∃ U, Traverse.Bank.facing p l U
  small : |p.jump x l| < a₀ j
  broad : 4*|p.jump x l| ≤ x l
  broad' : 4*|r₀.jump a₀ j| ≤ a₀ j
  room : 4*(N*|s|) ≤ x l
  room' : 4*(N*|s|) ≤ a₀ j
  pos : 0 < |p.jump x l|
  pos' : 0 < |r₀.jump a₀ j|
  free : Bower.FreePair |p.jump x l| |r₀.jump a₀ j|
  width : |p.jump x l| ≤ M₁*|s|
  cover : (k*(0+2)+2)*M₁ ≤ N
  long : 16*|p.jump x l| ≤ N*|s|
  long' : 16*|r₀.jump a₀ j| ≤ N*|s|
  independent : Independent x
  independent' : Independent a₀
  side : Facing β (L p x l) (R p x l)
  side' : Facing γ (L r₀ a₀ j) (R r₀ a₀ j)

def clear (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (l : Fin k) (s t : ℝ) (N : ℕ) :=
  lane p x l \ Gust.lanes W P p x l s t (x l/4) N

end Strait
end Riding
end Defect
end PMix.Fixed
