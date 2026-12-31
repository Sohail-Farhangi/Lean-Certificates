module

public import PCoeff.FerryLink

/-! # The partner at a common transverse displacement -/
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


theorem base (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i)) :
    Place P p x z (P (L p x i+u) 0) i u := ⟨hu,0,⟨le_rfl,Z.high i⟩,rfl⟩

theorem partner (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (ha : u ∈ Ico 0 (x l)) (hb : v ∈ Ico 0 (a₀ j))
    (ha' : u+s ∈ Ico 0 (x l)) (hb' : v+s ∈ Ico 0 (a₀ j))
    (hu : Chime.Echo W P p x l s t u) (hv : Chime.Echo W P r₀ a₀ j s t v)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) r c₁ c₂) :
    Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+(u+s)) 0) (P (L r₀ a₀ j+(v+s)) 0) r c₁ c₂ :=
  hc.transfer Z Z₁ (Ferry.self (base Z ha) (base Z ha') _)
    (back Z h hw hb hb' ⟨le_rfl,Z₁.high j⟩ l)
    (onward Z h hw hl (base Z ha) (base Z ha'))
    (Ferry.self (base Z₁ hb) (base Z₁ hb') _) hu hv

end Ferry
end Riding
end Defect
end PMix.Fixed
