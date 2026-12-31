module

public import PCoeff.SpindleShift

/-! # All heads lying in a common safe interval admit the full string -/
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


theorem fit (hg : 0 < g) (hd₀ : 0 ≤ d) (hj : 0 < y j) (hd : q.jump y i = -g)
    (hu : y j + position q.top y j ≤ position q.top y i)
    (hl : position q.top y i + d ≤ position q.top y j + g)
    (hb : d + n*g ≤ y i)
    (w : Fin k) (hw : w = i ∨ w = j) (a : ℝ) (ha : a ∈ frontPart q.top y w d) :
    position q.top y j ≤ a ∧ a < position q.top y j + g ∧ StringAt q y i g a n := by
  have h₁ := ha.1.1
  have h₂ : a < position q.top y w + y w := ha.1.2
  have h₃ : a < position q.top y w + d := ha.2
  have h₀ : position q.top y j ≤ a ∧ a < position q.top y i + d := by
    rcases hw with rfl|rfl
    · exact ⟨by linarith only [hu,h₁,hl,h₃,hj],h₃⟩
    exact ⟨h₁,by linarith only [hu,h₁,h₂,h₃]⟩
  refine ⟨h₀.1,h₀.2.trans_le hl,hd,?_⟩
  intro o ho hon
  have hl' : 1 ≤ (o:ℝ) := by exact_mod_cast ho
  have hn' : (o:ℝ) ≤ n := by exact_mod_cast hon
  exact ⟨by linarith only [hl,h₀.1,le_mul_of_one_le_left hg.le hl',hd₀],
    by linarith only [h₀.2,hb,mul_le_mul_of_nonneg_right hn' hg.le]⟩

end Spindle
end RankBand
end PMix.Fixed
