module

public import PCoeff.TroveChoose

/-! # All the area not yet charged to a sweep remains on wide labels -/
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


namespace Trove
variable {F₀ : Fin k → ℝ}


def little (D : ℝ) (x h : Fin k → ℝ) :=
  ∑ i, if x i ≤ D then x i*h i else 0

theorem split (hd : 0 < D) (ht : 0 < T) (hs : Safe D T x h) :
    purse D T x h + little D x h ≤ x ⬝ᵥ h := by
  rw [purse,little,← Finset.sum_add_distrib,dotProduct]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hm := hs.1 i
  by_cases hh : D < x i
  · rw [coin,ite_eq_left hh,ite_eq_right hh.not_ge,add_zero]
    have hr : 0 ≤ room k D := by unfold room; positivity
    refine (sub_le_self _ (mul_nonneg hr ?_)).trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ hd.le) hm.le)
    linarith only [ht,hs.2 i hh]
  rw [coin,ite_eq_right hh,ite_eq_left (not_lt.mp hh),zero_add]

end Trove
end Bank
end Traverse
end PMix.Fixed
