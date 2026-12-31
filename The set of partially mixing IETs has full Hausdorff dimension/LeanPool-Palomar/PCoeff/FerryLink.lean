module

public import PCoeff.FerryVertical
public import PCoeff.FerryChain
public import PCoeff.FerryBack
public import PCoeff.ChimeTransfer

/-! # Paired counters for a vertical flight -/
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


def Link (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (l : Fin k) (β : Bool) (r₀ : Rows (Fin k)) (a₀ z₀ : Fin k → ℝ) (j : Fin k)
    (γ : Bool) (q₁ q₂ : X) (r c₁ c₂ : ℝ) :=
  W.V.move r q₁ = q₂ ∧ Ledger P p x z l β q₁ q₂ c₁ ∧ Ledger P r₀ a₀ z₀ j γ q₁ q₂ c₂

theorem Link.transfer (h : Link W P p x z l β r₀ a₀ z₀ j γ q₁ q₂ r c₁ c₂)
    (Z : Floor W p x z d P) (Z₁ : Floor W r₀ a₀ z₀ d₀ P)
    (ha : Slide P p x z l s q₁ q₃) (hb : Slide P p x z l s q₂ q₄)
    (ha' : Slide P r₀ a₀ z₀ j s q₁ q₃) (hb' : Slide P r₀ a₀ z₀ j s q₂ q₄)
    (hu : W.V.move t q₁ = q₃) (hv : W.V.move t q₂ = q₄) :
    Link W P p x z l β r₀ a₀ z₀ j γ q₃ q₄ r c₁ c₂ := by
  refine ⟨?_,h.2.1.slide Z ha hb,h.2.2.slide Z₁ ha' hb'⟩
  rw [← hu,← hv,← W.V.add,add_comm,W.V.add,h.1]

end Ferry
end Riding
end Defect
end PMix.Fixed
