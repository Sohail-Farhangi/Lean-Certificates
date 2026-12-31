module

public import PCoeff.FerryProject

/-! # The displacements attainable at a pair of fixed counts -/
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

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}


def disps (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (l : Fin k) (β : Bool) (r₀ : Rows (Fin k)) (a₀ z₀ : Fin k → ℝ)
    (j : Fin k) (γ : Bool) (c₁ c₂ : ℝ) :=
  {b : ℝ | ∃ u ∈ lane p x l, ∃ v ∈ lane r₀ a₀ j, v-u = b ∧ ∃ r,
    Link W P p x z l β r₀ a₀ z₀ j γ (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) r c₁ c₂}

theorem spacing (ha : a ≤ M₁*|s|) (hm : n₀ < m₀) :
    a ≤ |↑(n₀*M₁:ℕ)*s-↑(m₀*M₁:ℕ)*s| := by
  rw [Nat.cast_mul,Nat.cast_mul,← sub_mul,← sub_mul,abs_mul,abs_mul,Nat.abs_cast,
    abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hm.le : (n₀:ℝ) ≤ m₀)),neg_sub]
  have h : 1 ≤ (m₀:ℝ)-n₀ := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hm
  exact ha.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (Nat.cast_nonneg _) h) (abs_nonneg _))

end Ferry
end Riding
end Defect
end PMix.Fixed
