module

public import PCoeff.RiaTransfer

/-! # Uniform comparison at a positive matrix -/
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


def uniform (M : Matrix (Fin k) (Fin k) ℝ) (b : ℝ) :=
  1 ≤ b ∧ ∀ i j o, M i o ≤ b*M j o

theorem uniform_exists {M : Matrix (Fin k) (Fin k) ℝ} (h : ∀ i j, 0 < M i j) :
    ∃ b, uniform M b := by
  let g (a : Fin k × Fin k × Fin k) := M a.1 a.2.2 / M a.2.1 a.2.2
  obtain ⟨b,hb⟩ := (Set.finite_range g).bddAbove
  exact ⟨max 1 b,le_max_left ..,fun i j o ↦ (div_le_iff₀ (h j o)).mp
    ((hb (mem_range_self (f:=g) (i,j,o))).trans (le_max_right ..))⟩

theorem uniform.comp {M : Matrix (Fin k) (Fin k) ℝ} (h : uniform M b)
    (hx : ∀ i, 0 ≤ x i) (i j : Fin k) :
    (M *ᵥ x) i ≤ b*(M *ᵥ x) j := by
  simp only [mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_le_sum fun o _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.2 i j o) (hx o)

def factor (x f : Fin k → ℝ) (c : ℝ) :=
  (∃ j, x j ≤ 2*f j) → ∀ i, x i ≤ c*f i

theorem uniform.factor {M : Matrix (Fin k) (Fin k) ℝ} (h : uniform M b)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 ≤ f i) :
    factor (M *ᵥ x) (M *ᵥ f) (2*b*b) := by
  rintro ⟨j,hj⟩ i
  have hb := zero_le_one.trans h.1
  linarith only [h.comp hx i j,mul_le_mul_of_nonneg_left hj hb,
    mul_le_mul_of_nonneg_left (h.comp hf j i) hb]

end Ria
end Riding
end Defect
end PMix.Fixed
