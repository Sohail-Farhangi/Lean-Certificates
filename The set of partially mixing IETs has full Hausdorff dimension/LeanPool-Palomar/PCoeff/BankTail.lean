module

public import PCoeff.BankPurse

/-! # The consecutive narrow tail of a row -/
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


def thin (D : ℝ) (x : Fin k → ℝ) (A : List (Fin k)) := ∀ i ∈ A, x i ≤ D

def tail (D : ℝ) (x : Fin k → ℝ) (A : List (Fin k)) :=
  spanLen (A.reverse.takeWhile (fun i ↦ decide (x i ≤ D))) x

theorem tail_zero (h : D < x i) (A : List (Fin k)) : tail D x (A++[i]) = 0 := by
  simp [tail,not_le.mpr h,spanLen]

theorem tail_add (h : x i ≤ D) (A : List (Fin k)) :
    tail D x (A++[i]) = x i + tail D x A := by
  simp [tail,h,spanLen]

theorem thin_last : thin D x (A++[i]) ↔ thin D x A ∧ x i ≤ D := by
  simp [thin]
  grind

theorem tail_ge (hx : ∀ i, 0 < x i) (D : ℝ) (A : List (Fin k)) :
    0 ≤ tail D x A := spanLen_nonneg _ hx

theorem tail_length (hd : 0 < D) (x : Fin k → ℝ) (A : List (Fin k)) :
    tail D x A ≤ (A.length:ℝ)*D := by
  induction A using List.reverseRecOn with
  | nil => simp [tail,spanLen]
  | append_singleton A j ih =>
    simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
    rcases le_or_gt (x j) D with h|h
    · rw [tail_add h]; linarith
    rw [tail_zero h]; positivity

theorem tail_small (hd : 0 < D) (x : Fin k → ℝ) (hn : A.Nodup) :
    tail D x A ≤ k*D := by
  refine (tail_length hd x A).trans (mul_le_mul_of_nonneg_right ?_ hd.le)
  exact_mod_cast (show A.length ≤ k from by
    rw [← List.toFinset_card_of_nodup hn]
    simpa using (Finset.card_le_univ A.toFinset))

end Bank

end Traverse
end PMix.Fixed
