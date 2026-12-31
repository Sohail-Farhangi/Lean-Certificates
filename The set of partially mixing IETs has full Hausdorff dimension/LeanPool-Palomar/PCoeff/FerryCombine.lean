module

public import PCoeff.FerryLink

/-! # Reversing and composing paired flights -/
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


namespace Ferry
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


theorem Link.reverse (h : Link W P p x z l β r₀ a₀ z₀ j γ q₁ q₂ r c₁ c₂) :
    Link W P p x z l β r₀ a₀ z₀ j γ q₂ q₁ (-r) (-c₁) (-c₂) := by
  refine ⟨?_,h.2.1.flip,h.2.2.flip⟩
  rw [← h.1,← W.V.add,add_neg_cancel,W.V.zero]

theorem Link.join (h : Link W P p x z l β r₀ a₀ z₀ j γ q₁ q₂ r c₁ c₂)
    (Z : Floor W p x z d P) (Z₁ : Floor W r₀ a₀ z₀ d₀ P)
    (h' : Link W P p x z l β r₀ a₀ z₀ j γ q₂ q₃ t b₁ b₂) :
    Link W P p x z l β r₀ a₀ z₀ j γ q₁ q₃ (r+t) (c₁+b₁) (c₂+b₂) :=
  ⟨by rw [W.V.add,h.1,h'.1],h.2.1.join Z h'.2.1,h.2.2.join Z₁ h'.2.2⟩

end Ferry
end Riding
end Defect
end PMix.Fixed
