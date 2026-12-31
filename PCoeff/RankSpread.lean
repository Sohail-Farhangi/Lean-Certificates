module

public import PCoeff.RankRoll

/-! # Monotone offsets and their total range -/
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

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}


theorem shifts (h : March T P d) (hr : ∀ i, T (R i) ≤ R (finRotate _ i))
    (he : ∀ i, T (R i) - T (P i) = R i - P i) :
    ∀ i j, (R i - P i) - (R j - P j) ≤ d := by
  have hm : Monotone (fun i ↦ R i - P i) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have hh := hr i.castSucc
    rw [following] at hh
    have hy := he i.castSucc
    rw [h.1] at hy
    linarith only [hh,hy]
  have hx := he (Fin.last n)
  have hy := hr (Fin.last n)
  rw [wrapping] at hy
  rw [h.2] at hx
  intro i j
  have h₁ : R i - P i ≤ R (Fin.last n) - P (Fin.last n) := hm (Fin.le_last _)
  have h₂ : R 0 - P 0 ≤ R j - P j := hm (Fin.zero_le _)
  linarith only [hx,hy,h₁,h₂]

theorem disperse (hg : Gap P a) (he : ∀ i j, R i - P i - (R j - P j) ≤ d) :
    Gap R (a-d) := by
  intro i j hij
  rcases le_abs.mp (hg i j hij) with h|h
  · exact le_trans (by linarith only [h,he j i]) (le_abs_self _)
  exact le_trans (by linarith only [h,he i j]) (neg_le_abs _)

end Rank

end Hinge

end Prism
end PMix.Fixed
