module

public import PCoeff.PatrolCarry
public import PCoeff.PatrolLaunch

/-! # Amplification of the integral return coordinate -/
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


namespace Alto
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


theorem scale (hf : Grid f) (hs : x ⬝ᵥ f = s) (hl : f l ≠ 0) (N : ℕ) :
    ∃ r : Fin k → ℝ, Grid r ∧ x ⬝ᵥ r = N*s ∧ (N:ℝ) ≤ |r l| := by
  obtain ⟨a,rfl⟩ := hf
  have hl' : 1 ≤ |integerRow a l| := by
    have h : a l ≠ 0 := by simpa [integerRow] using hl
    have h₀ : 1 ≤ |a l| := by
      have h₁ := abs_pos.mpr h
      omega
    unfold integerRow
    exact_mod_cast h₀
  refine ⟨(N:ℝ) • integerRow a,⟨fun i ↦ N*a i,?_⟩,?_,?_⟩
  · ext i
    simp [integerRow]
  · rw [dotProduct_smul,smul_eq_mul,hs]
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,Nat.abs_cast]
  exact le_mul_of_one_le_right (by positivity) hl'

end Alto
end Riding
end Defect
end PMix.Fixed
