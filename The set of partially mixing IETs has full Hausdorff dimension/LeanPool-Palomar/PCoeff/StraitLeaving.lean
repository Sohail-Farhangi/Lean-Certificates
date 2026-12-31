module

public import PCoeff.StraitArriving

/-! # A label cannot be left with a pending strip visit -/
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


theorem leaving (hp : p.Valid) (hx : ∀ i, 0 < x i) (hg : 4*|p.jump x l| ≤ x l)
    (hj : j ≠ l) (hu : u ∈ Ico 0 (x l)) (hv : v ∈ Ico 0 (x j))
    (he : R p x l+u = L p x j+v) : waiting p x l l u = 0 := by
  have h : u+p.jump x l ∉ Ico 0 (x l) := by
    intro ha
    have hb : L p x j+v ∈ piece p.top x l := by
      rw [← he,show R p x l+u = L p x l+(u+p.jump x l) by unfold L R Rows.jump; ring]
      exact cell_piece ha
    exact hj (piece_unique hx (cell_piece hv) hb (hp.2.2 j).1 (hp.2.2 l).1)
  rw [waiting,ite_eq_right]
  rintro ⟨_,h₁⟩
  split at h₁
  next h₀ =>
    rw [abs_of_nonneg h₀] at hg
    exact h ⟨by linarith only [hu.1,h₀],by linarith only [hg,h₁,hx l]⟩
  next h₀ =>
    rw [abs_of_nonpos (not_le.mp h₀).le] at h₁
    exact h ⟨by linarith only [h₁,hx l],by linarith only [hu.2,h₀]⟩

end Strait
end Riding
end Defect
end PMix.Fixed
