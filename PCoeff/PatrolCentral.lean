module

public import PCoeff.PatrolClean

/-! # Centering every hit by one of two fixed vertical translations -/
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


namespace Patrol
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


theorem central (he : 0 < e) (hg : 0 < |g|) (hh : |g| ≤ e) (hb : 8*e ≤ b) :
    ∃ n : ℕ, ∀ u ∈ Ico 0 b, room b e (u+n*g) ∨ room b e (u+(-(n:ℝ))*g) := by
  let n := ⌈e/|g|⌉₊
  have h₁ : e ≤ |(n:ℝ)*g| := by
    rw [abs_mul,Nat.abs_cast]
    exact (div_le_iff₀ hg).mp (Nat.le_ceil _)
  have h₂ : |(n:ℝ)*g| ≤ 2*e := by
    rw [abs_mul,Nat.abs_cast]
    have h : (n:ℝ)-1 < e/|g| := by
      have h' : (n:ℝ) < e/|g|+1 := Nat.ceil_lt_add_one (by positivity)
      linarith only [h']
    linarith only [(lt_div_iff₀ hg).mp h,hh]
  refine ⟨n,fun u hu ↦ ?_⟩
  rw [neg_mul]
  rw [le_abs] at h₁
  rw [abs_le] at h₂
  rw [Set.mem_Ico] at hu
  unfold room
  grind

end Patrol
end Riding
end Defect
end PMix.Fixed
