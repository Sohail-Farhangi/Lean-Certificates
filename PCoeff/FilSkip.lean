module

public import PCoeff.FilWin
public import PCoeff.FilRule
public import PCoeff.FilFront

/-! # Noncritical steps are free -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}


theorem skip_cost (h : Walk r l q) (hw : Widths l Y X)
    (hb : ∀ m, m ≠ j → X i ≤ X m)
    (hh : e.winner ≠ j ∨ ∃ f ∈ l, f.winner = j) (z : Fin k → ℝ) (G : Set ℝ) :
    cutPrice r e Y z (X i) G = 0 := by
  have hm : X i ≤ Y e.winner := by
    by_cases he : e.winner = j
    · rw [he]
      exact gained h hw hb (hh.resolve_left (not_not.mpr he))
    exact (hb _ he).trans (width_mono hw _)
  rw [cutPrice,empty_mass (sub_nonpos.mpr hm),mul_zero]

theorem billed_none (h : ∀ f ∈ l, f.winner ≠ j) : ¬ billed l i j w := by
  rintro ⟨M,e,N,rfl,he,_⟩
  exact h e (by simp) he

end Strand

end Hinge

end Prism
end PMix.Fixed
