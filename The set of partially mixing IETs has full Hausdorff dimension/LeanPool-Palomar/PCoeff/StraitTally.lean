module

public import PCoeff.StraitSetting
public import PCoeff.MosaicPreserves

/-! # Counting exceptional visits before the next cut -/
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


open scoped Classical

def tally (T : ℝ → ℝ) (I E : Set ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | n+1 => fun a ↦ E.indicator (fun _ ↦ (1:ℝ)) (T a) + Iᶜ.indicator (tally T I E n) (T a)

theorem tally_nn (T : ℝ → ℝ) (I E : Set ℝ) (n : ℕ) (a : ℝ) :
    0 ≤ tally T I E n a := by
  induction n generalizing a with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (Set.indicator_nonneg (fun x _ ↦ ih x) _)

theorem taller (T : ℝ → ℝ) (I E : Set ℝ) (a : ℝ) : Monotone (fun n ↦ tally T I E n a) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing a with
  | zero => exact tally_nn T I E 1 a
  | succ n ih =>
    simp only [tally]
    apply add_le_add le_rfl
    by_cases h : T a ∈ Iᶜ
    · rw [indicator_of_mem h,indicator_of_mem h]
      exact ih _
    rw [indicator_of_notMem h,indicator_of_notMem h]

end Strait
end Riding
end Defect
end PMix.Fixed
