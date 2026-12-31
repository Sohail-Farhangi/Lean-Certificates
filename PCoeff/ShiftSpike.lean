module

public import PCoeff.TraverseStrikes

/-! # Diagonal and two-label evaluations of the discrepancy polynomial -/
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


def spike (i : Fin k) : Fin k → ℝ := fun j ↦ if j = i then 1 else 0

theorem center_cost (p : Rows (Fin k)) (f : Fin k → ℝ)
    (l : List (Arrow (Fin k))) (w : Fin k) :
    tallyCost p f l w (spike w) = costCount p f l w w := by
  have he (i j) : edgeWidth w (spike w) i j = if i = w then
      if j = w then 1 else 0 else 0 := by
    simp only [edgeWidth,spike,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    split_ifs <;> norm_num
  simp [tallyCost,he]

theorem pair_cost (p : Rows (Fin k)) (f : Fin k → ℝ)
    (l : List (Arrow (Fin k))) (hi : i ≠ w) :
    tallyCost p f l w (spike w + spike i) =
      (costCount p f l w i : ℝ) + costCount p f l i w := by
  have he (a b) : edgeWidth w (spike w + spike i) a b =
      (if a = w then if b = i then 1 else 0 else 0) +
        (if a = i then if b = w then 1 else 0 else 0) := by
    simp only [edgeWidth,Pi.add_apply,spike,Finset.sum_add_distrib,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true,ite_eq_right (Ne.symm hi)]
    split_ifs <;> first | norm_num; done | grind
  simp [tallyCost,he,mul_add,Finset.sum_add_distrib]

end Traverse
end PMix.Fixed
