module

public import PCoeff.TraversePolynomial

/-! # Uniform comparison with an integer failure count -/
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


def strikes (p : Rows (Fin k)) (f : Fin k → ℝ) (l : List (Arrow (Fin k)))
    (w : Fin k) := ∑ i, ∑ j, if i = w ∨ j = w then costCount p f l i j else 0

theorem widths (h : Wide p w x d) (hy : Normalized x) (i j : Fin k)
    (ha : i = w ∨ j = w) : d ≤ edgeWidth w x i j ∧ edgeWidth w x i j ≤ 1 := by
  rw [← h.price]
  refine ⟨h.bound ha,?_⟩
  exact (measureReal_mono inter_subset_left (by simp [piece])).trans
    ((part_length _ h.pos i).le.trans
      ((Finset.single_le_sum (fun j _ ↦ (h.pos j).le) (Finset.mem_univ i)).trans_eq hy.2))

theorem between (H : Wide r w x d) (hx : Normalized x)
    (p : Rows (Fin k)) (f : Fin k → ℝ) (l : List (Arrow (Fin k))) :
    d * strikes p f l w ≤ tallyCost p f l w x ∧
    tallyCost p f l w x ≤ strikes p f l w := by
  simp only [strikes,Nat.cast_sum,tallyCost,Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  · by_cases he : i = w ∨ j = w
    · rw [ite_eq_left he,mul_comm d]
      exact mul_le_mul_of_nonneg_left (widths H hx _ _ he).1 (Nat.cast_nonneg _)
    rcases not_or.mp he with ⟨hi,hj⟩
    simp [edgeWidth,hi,hj]
  by_cases he : i = w ∨ j = w
  · rw [ite_eq_left he]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (widths H hx _ _ he).2
  rcases not_or.mp he with ⟨hi,hj⟩
  simp [edgeWidth,hi,hj]

end Traverse
end PMix.Fixed
