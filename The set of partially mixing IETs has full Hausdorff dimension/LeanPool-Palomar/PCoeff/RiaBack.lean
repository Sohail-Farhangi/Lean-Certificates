module

public import PCoeff.RiaTransfer

/-! # Lower bounds pass to earlier columns and terminal gaps -/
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


namespace Ria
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

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}


theorem back (h : ∀ i, x i ≤ c*f i) (J : List (Arrow (Fin k))) (i : Fin k) :
    (product ℝ J *ᵥ x) i ≤ c*(product ℝ J *ᵥ f) i := by
  induction J generalizing i with
  | nil => simpa [product] using h i
  | cons e J ih =>
    change ((e.matrix ℝ * product ℝ J) *ᵥ x) i ≤ c*((e.matrix ℝ * product ℝ J) *ᵥ f) i
    rw [← mulVec_mulVec,← mulVec_mulVec]
    rcases eq_or_ne i e.winner with rfl|hi
    · rw [e.mul_winner,e.mul_winner,mul_add]
      exact add_le_add (ih _) (ih _)
    rw [e.mul_other _ hi,e.mul_other _ hi]
    exact ih i

theorem gap_back (hp : p.Valid) (hx : ∀ i, 0 < x i) (hc : 0 < c)
    (hf : facing p l U) (h : ∀ i, x i ≤ c*f i) :
    |p.jump x l| ≤ c*|p.jump f l| := by
  have hh : ∀ i, 0 < f i := fun i ↦ pos_of_mul_pos_right ((hx i).trans_le (h i)) hc.le
  rw [hf.distance hp hx,hf.distance hp hh]
  clear hf
  induction U with
  | nil => simp [spanLen]
  | cons i U ih =>
    change x i + spanLen U x ≤ c*(f i + spanLen U f)
    rw [mul_add]
    exact add_le_add (h i) ih

end Ria
end Riding
end Defect
end PMix.Fixed
