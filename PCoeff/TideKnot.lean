module

public import PCoeff.TideCollection

/-! # Linear interpolation of an integer boundary budget -/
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


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


theorem knot (n m : ℕ) (ha : (n:ℝ) ≤ a) (hb : a ≤ n+1) :
    min (m:ℝ) a =
      ((n:ℝ)+1-a)*(min m n : ℕ) + (a-n)*(min m (n+1) : ℕ) := by
  rcases Nat.lt_or_ge n m with h|h
  · rw [min_eq_right (hb.trans (by exact_mod_cast (show n+1 ≤ m from h) : (n:ℝ)+1 ≤ m)),
      min_eq_right h.le,min_eq_right (show n+1 ≤ m from h),Nat.cast_add,Nat.cast_one]
    ring
  rw [min_eq_left (le_trans (Nat.cast_le.mpr h) ha),min_eq_left h,
    min_eq_left (h.trans (Nat.le_succ _))]
  ring

theorem interpolate (I : Finset (Fin k)) (g : Fin k → ℕ) (w : Fin k → ℝ)
    (h : ∀ n : ℕ, ∑ i ∈ I, (min (g i) n : ℕ) * w i ≤ c+n*d)
    (ha : 0 ≤ a) :
    ∑ i ∈ I, min (g i : ℝ) a * w i ≤ c+a*d := by
  let n := ⌊a⌋₊
  have h₀ : (n:ℝ) ≤ a := Nat.floor_le ha
  have h₁ : a ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one a).le
  simp_rw [fun i ↦ knot n (g i) h₀ h₁]
  simp only [add_mul ( _ * _ ) (_ * _), mul_assoc]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left (h n) (sub_nonneg.mpr h₁))
    (mul_le_mul_of_nonneg_left (h (n+1)) (sub_nonneg.mpr h₀))
  refine h₂.trans_eq ?_
  push_cast
  ring

end Tide
end RankBand
end PMix.Fixed
