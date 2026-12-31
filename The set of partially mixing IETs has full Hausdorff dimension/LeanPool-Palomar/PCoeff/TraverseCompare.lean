module

public import PCoeff.TraverseCost

/-! # Uniform comparison from a finite transition alphabet -/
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


theorem comparison {x' y' : Fin k → ℝ} {d' : ℝ}
    (h : Walk p l r) (hp : p.Valid) (hw : Widths l y x) (hw' : Widths l y' x')
    (hy : Normalized y) (hy' : Normalized y') (H : Wide r w x d)
    (H' : Wide r w x' d') (hf : Rapid p r l f) (hc : ∀ i, x' i ≤ c) :
    d * missed p y' f ≤ c * missed p y f := by
  rw [count h hp hw' hy',count h hp hw hy]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun n hn ↦ ?_
  have hu := (width_cost H'.pos p r y' f i n).trans (hc i)
  have ht := measureReal_nonneg.trans hu
  rcases (bad p r y' x' f i n).eq_empty_or_nonempty with he|he
  · rw [he,measureReal_empty,mul_zero]
    exact mul_nonneg ht measureReal_nonneg
  rw [mul_comm d]
  exact mul_le_mul hu (bad_large h hp hw hw' H H' hf (Finset.mem_range.mp hn) he)
    H.fee.le ht

end Traverse
end PMix.Fixed
