module

public import PCoeff.StraitScreen

/-! # Measuring one turn by the width of a single strip -/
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


theorem turn_span (hx : ∀ i, 0 < x i) (hg : 4*|p.jump x l| ≤ x l)
    (hG : MeasurableSet G) :
    ∃ u ∈ Ico 0 (x l), ∃ v ∈ Ico 0 (x l), v = u+p.jump x l ∧
      |lengthTo G (L p x l+v)-lengthTo G (L p x l+u)| = share G (strip p x l) := by
  let b := x l/4
  let a := b+|p.jump x l|
  have hb : b ∈ Ico 0 (x l) := by unfold b; constructor <;> linarith only [hx l]
  have ha : a ∈ Ico 0 (x l) := by
    unfold a b
    constructor <;> linarith only [abs_nonneg (p.jump x l),hx l,hg]
  have ht : |lengthTo G (L p x l+a)-lengthTo G (L p x l+b)| = share G (strip p x l) := by
    unfold a b
    rw [← add_assoc,interval hG (add_nonneg (position_nonneg _ _ hx) hb.1)
      (le_add_of_nonneg_right (abs_nonneg _)),add_sub_cancel_left]
    exact abs_of_nonneg (show 0 ≤ share G (strip p x l) from measureReal_nonneg)
  rcases le_total 0 (p.jump x l) with h|h
  · exact ⟨b,hb,a,ha,by unfold a; rw [abs_of_nonneg h],ht⟩
  exact ⟨a,ha,b,hb,by unfold a; rw [abs_of_nonpos h]; ring,by rw [abs_sub_comm]; exact ht⟩

end Strait
end Riding
end Defect
end PMix.Fixed
