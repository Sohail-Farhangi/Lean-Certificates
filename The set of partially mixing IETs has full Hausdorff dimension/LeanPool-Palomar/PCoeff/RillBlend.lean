module

public import PCoeff.RillCode

/-! # A finite signed combination of two comparisons -/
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


namespace Rill
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}



open Prism.Shape Traverse.Region Return
variable {M₀ : List (Arrow (Fin k))} {J D n₁ : ℕ}

variable {v₁ v₂ : Fin k → ℝ} {m₀ : ℕ}


def Blend (m n : ℕ) (f v w : Fin k → ℝ) :=
  w = (m:ℝ) • f + (n:ℝ) • v ∨ w = (m:ℝ) • f - (n:ℝ) • v

theorem Blend.code (h : Blend m₀ n₁ f v₁ v₂) (hf : Coded p f) (hv : Coded p v₁) :
    Coded p v₂ := by
  rcases h with rfl|rfl
  · exact (hf.mul m₀).plus (hv.mul n₁)
  rw [sub_eq_add_neg]
  exact (hf.mul m₀).plus (hv.mul n₁).neg

theorem Blend.linear (h : Blend m₀ n₁ f v₁ v₂) (x : Fin k → ℝ) :
    x ⬝ᵥ v₂ = m₀*(x ⬝ᵥ f) + n₁*(x ⬝ᵥ v₁) ∨
    x ⬝ᵥ v₂ = m₀*(x ⬝ᵥ f) - n₁*(x ⬝ᵥ v₁) := by
  rcases h with rfl|rfl
  · left; rw [dotProduct_add,dotProduct_smul,dotProduct_smul]; rfl
  right; rw [dotProduct_sub,dotProduct_smul,dotProduct_smul]; rfl

theorem Blend.charge (h : Blend m₀ n₁ f v₁ v₂) (W : Axes μ) (x z : Fin k → ℝ) :
    error W (x ⬝ᵥ v₂) (z ⬝ᵥ v₂) ≤
    m₀ * error W (x ⬝ᵥ f) (z ⬝ᵥ f) + n₁ * error W (x ⬝ᵥ v₁) (z ⬝ᵥ v₁) := by
  rcases h with rfl|rfl
  · simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact (plus W _ _ _ _).trans (add_le_add (copies ..) (copies ..))
  simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  exact (minus W _ _ _ _).trans (add_le_add (copies ..) (copies ..))

end Rill
end Riding
end Defect
end PMix.Fixed
