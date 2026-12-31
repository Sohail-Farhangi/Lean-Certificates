module

public import PCoeff.ShiftSpike
public import PCoeff.ShiftClosed

/-! # Counting all incident edges only once -/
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


theorem star (p : Rows (Fin k)) (f : Fin k → ℝ) (l : List (Arrow (Fin k)))
    (w : Fin k) :
    strikes p f l w = ∑ i, if i = w then costCount p f l w w else
      costCount p f l w i + costCount p f l i w := by
  have he (i j) :
      (if i = w ∨ j = w then costCount p f l i j else 0) =
        (if i = w then costCount p f l w j else 0) +
          (if j = w then (if i = w then 0 else costCount p f l i w) else 0) := by
    split_ifs <;> grind
  rw [strikes]
  simp_rw [he,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : i = w <;> simp [h]

def tone (p : Rows (Fin k)) (l : List (Arrow (Fin k))) (f : Fin k → ℝ)
    (w i : Fin k) := displacement p l f (if i = w then spike w else spike w + spike i)

theorem shift_sum (h : Walk p l r) (hp : p.Valid)
    (H : Wide r w y d) (hf : Rapid p r l f) (ha : Alive p l w f) :
    (∑ i, |tone p l f w i|) ≤ strikes p f l w := by
  rw [star,Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have he (i : Fin k) : ∑ j, spike i j = 1 := by simp [spike]
  have hx (i j : Fin k) : 0 ≤ spike i j := by unfold spike; split <;> norm_num
  unfold tone
  split
  next hi =>
    rw [← center_cost]
    apply closed_bound h hp H hf ha (hx w)
    rw [he]
    norm_num [spike]
  next hi =>
    rw [Nat.cast_add,← pair_cost _ _ _ hi]
    apply closed_bound h hp H hf ha (fun j ↦ add_nonneg (hx w j) (hx i j))
    simp only [Finset.sum_add_distrib,he]
    norm_num [spike,Ne.symm hi]

end Traverse
end PMix.Fixed
