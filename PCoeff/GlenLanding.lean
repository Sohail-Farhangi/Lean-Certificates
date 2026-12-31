module

public import PCoeff.GlenDifferent

/-! # Interval version of the cross-column band -/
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


namespace Glen
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}


theorem landing (hp : p.Valid) (h : Walk p M₀ r₀) (hw : Widths M₀ x a₀)
    (hx : ∀ i, 0 < a₀ i) (hj : j ≠ i) (hl : l ∈ unfoldPath M₀ (U++[j]))
    (hF : MeasurableSet F) (hs : F ⊆ Ico 0 (a₀ i))
    (ha : ∀ v ∈ F, ∃ a, follows r₀ a₀ (U++[j]) a (L r₀ a₀ i+v)) :
    Band p x l r₀ a₀ i F := by
  refine ⟨hF,?_,_,hl,?_⟩
  · intro v hv
    obtain ⟨a,h₁⟩ := ha v hv
    exact different (h.valid hp) hx hj (hs hv) h₁
  intro v hv
  obtain ⟨a,h₁⟩ := ha v hv
  exact ⟨a,Edge.lift h hp hw h₁⟩

end Glen
end Riding
end Defect
end PMix.Fixed
