module

public import PCoeff.SpindleFit

/-! # Reserving the outermost turn while charging the interior length -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Spindle
open Prism

open Harbor Tide Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


variable {g : ℝ} {A₀ B₀ F : Set ℝ} {m₁ m₂ : ℕ}


theorem room (hg : 0 < g) (hb : 3*g ≤ b) :
    ∃ n : ℕ, b ≤ 3*g*n ∧ g+n*g ≤ b := by
  have h₀ : 0 < 3*g := by positivity
  let n := ⌈b / (3*g)⌉₊
  have hn : (n:ℝ) < b / (3*g) + 1 := Nat.ceil_lt_add_one
    (div_nonneg (h₀.le.trans hb) h₀.le)
  refine ⟨n,(div_le_iff₀' h₀).mp (Nat.le_ceil _),?_⟩
  have hs := mul_lt_mul_of_pos_right hn h₀
  rw [add_mul,div_mul_cancel₀ _ h₀.ne',one_mul] at hs
  linarith only [hs,hb]

end Spindle
end RankBand
end PMix.Fixed
