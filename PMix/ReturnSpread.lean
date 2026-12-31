module

public import PMix.MarkedRatios
public import PMix.Admissible

/-! # Integrality and uniform growth of positive returns -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix
namespace PMix.Rauzy

variable {k : ℕ} {l : List (Arrow (Fin k))}

theorem cast_arrow (e : Arrow (Fin k)) (i j : Fin k) :
    (e.matrix ℤ i j : ℝ) = e.matrix ℝ i j := by
  simp only [Arrow.matrix,Matrix.transvection,Matrix.add_apply,Matrix.one_apply,Matrix.single_apply]
  split_ifs <;> norm_num

theorem cast_product (l : List (Arrow (Fin k))) (i j : Fin k) :
    (product ℤ l i j : ℝ) = product ℝ l i j := by
  induction l generalizing i j with
  | nil =>
    simp [product,Matrix.one_apply]
  | cons e l ih =>
    change (((e.matrix ℤ * product ℤ l) i j : ℤ) : ℝ) = (e.matrix ℝ * product ℝ l) i j
    simp only [Matrix.mul_apply,Int.cast_sum,Int.cast_mul,cast_arrow,ih]

theorem one_le_product {i j : Fin k} (h : 0 < product ℝ l i j) :
    1 ≤ product ℝ l i j := by
  rw [← cast_product] at *
  have hh : 0 < product ℤ l i j := by exact_mod_cast h
  exact_mod_cast (show (1:ℤ) ≤ product ℤ l i j from hh)

end PMix.Rauzy

namespace PMix.Reversal.Marking
open PMix.Rauzy PMix.Wedge

variable {n d : ℕ} (P : Marking n)

theorem entry_lower (i : P.Letter) (j t : Fin (n+1)) : 1 ≤ P.matrix i j t := by
  apply one_le_product
  unfold Rauzy.segment
  rw [product_append]
  exact (P.right.append i.property.1).product_pos (y := fun a ↦ product ℝ P.A a t)
    (fun a ↦ P.posA a t) j

theorem row_lower (i : P.Letter) (j : Fin (n+1)) : ((n+1 : ℕ) : ℝ) ≤ total ((P.matrix i).row j) := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,total,Matrix.row_apply]
    using sum_le_sum (s := univ) (fun t _ ↦ P.entry_lower i j t)

theorem spread_exists :
    ∃ δ : ℝ, 0 < δ ∧ δ * (n+1 : ℕ) ≤ 1 ∧ ∀ i, Admissible δ (P.matrix i) := by
  obtain ⟨_,c,_,h⟩ := return_constants P.left P.right P.posA P.posB
  have hp : 0 < ((n+1:ℕ) : ℝ) := by positivity
  have he : c / (n+1:ℕ) * (n+1:ℕ) = c := div_mul_cancel₀ _ hp.ne'
  refine ⟨_,div_pos h.pos hp,he.trans_le h.lt.le,fun i ↦
    Admissible.of_ratio (h.nonneg i) ?_ (P.unit_matrix i) ?_⟩
  · intro j
    exact le_trans (by simp) (P.row_lower i j)
  · rw [he]
    exact h.ratio i

end PMix.Reversal.Marking
