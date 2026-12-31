module

public import PCoeff.TraverseStrikes

/-! # Approaching boundary rays from the positive transition cone -/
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


theorem Wide.perturb (H : Wide r w y d) (hx : ∀ i, 0 ≤ x i)
    (ht : ∑ i, x i ≤ 2*x w) (ha : 0 < a) :
    Wide r w (x + a • y) (a*d) := by
  refine ⟨H.rail,fun i ↦ add_pos_of_nonneg_of_pos (hx i) (mul_pos ha (H.pos i)),
    fun i ↦ le_add_of_nonneg_of_le (hx i) (mul_le_mul_of_nonneg_left (H.lower i) ha.le),
    ?_,mul_pos ha H.fee⟩
  have hj := H.rail.last_eq (x+a • y)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hj ⊢
  have hv : (∑ i, y i) + d ≤ 2*y w := by linarith only [H.rail.last_eq y,H.room]
  linarith only [hj,ht,mul_le_mul_of_nonneg_left hv ha.le]

theorem cont_tally (p : Rows (Fin k)) (f : Fin k → ℝ) (l : List (Arrow (Fin k))) (w : Fin k) :
    Continuous (tallyCost p f l w) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  apply continuous_const.mul
  simp only [edgeWidth]
  split_ifs <;> fun_prop

end Traverse
end PMix.Fixed
