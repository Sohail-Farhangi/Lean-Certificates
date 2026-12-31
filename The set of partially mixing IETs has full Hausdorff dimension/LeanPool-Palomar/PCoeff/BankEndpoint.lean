module

public import PCoeff.BankPurse

/-! # Endpoint costs in the area estimate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


def entrance (k : ℕ) (D T : ℝ) := (k:ℝ) * ((D + 2*room k D)*T)

theorem init_le (hd : 0 < D) (ht : 0 < T)
    (hh : ∀ i, 0 < h i) (hc : ∀ i, h i ≤ T) :
    x ⬝ᵥ h ≤ purse D T x h + entrance k D T := by
  have he : entrance k D T = ∑ _i : Fin k, (D + 2*room k D)*T := by simp [entrance]
  rw [he,dotProduct,purse,← Finset.sum_add_distrib]
  have hK : 0 ≤ room k D := by unfold room; positivity
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [coin]
  split
  · linarith only [mul_le_mul_of_nonneg_left (hc i) hd.le,mul_nonneg hK (hh i).le]
  next h =>
    have hi := mul_le_mul (not_lt.mp h) (hc i) (hh i).le hd.le
    linarith only [hi,mul_nonneg hK ht.le]

theorem last_zero (T : ℝ) (h : Fin k → ℝ) (hx : ∀ i, x i ≤ D) :
    purse D T x h = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by rw [coin,ite_eq_right (not_lt.mpr (hx _))]

end Bank

end Traverse
end PMix.Fixed
