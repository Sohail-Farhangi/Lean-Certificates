module

public import PCoeff.AltoActive

/-! # Uniform sampling without a long-time assumption -/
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


theorem steps (ha : 0 < a) (hk : a ≤ K) (ht : 0 < t) (hg : 0 < g)
    (hb : t*g ≤ 4*K*(b+3)) (hl : 5 ≤ b) :
    ∃ N : ℕ, ∃ τ : ℝ, 0 < N ∧ 0 ≤ τ ∧ N*τ = t ∧
      2*(τ*g) ≤ a ∧ N*a ≤ 24*K*(b-2) := by
  let N := ⌈2*(t*g)/a⌉₊
  have hn : 2*(t*g) ≤ N*a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have h₁ : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨N,t/N,hN,by positivity,mul_div_cancel₀ _ h₁.ne',?_,?_⟩
  · apply le_of_mul_le_mul_left _ h₁
    rwa [show (N:ℝ)*(2*(t/N*g)) = 2*(t*g) by field_simp]
  have h₂ : (N:ℝ) < 2*(t*g)/a+1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ := (lt_div_iff₀ ha).mp (show (N:ℝ)-1 < 2*(t*g)/a by linarith only [h₂])
  linarith only [hb,h₃,ha,hk,mul_le_mul_of_nonneg_left hl (ha.le.trans hk)]

end Alto
end Riding
end Defect
end PMix.Fixed
