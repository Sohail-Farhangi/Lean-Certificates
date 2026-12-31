module

public import PMix.RauzyWidths

/-! # Nonnegative products dominate subproducts entrywise -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}


theorem entry_grow (l : List (Arrow (Fin k))) (i j : Fin k) :
    0 ≤ product ℝ l i j ∧ (i = j → 1 ≤ product ℝ l i j) := by
  induction l generalizing i with
  | nil =>
    simp only [product,List.map_nil,List.prod_nil,Matrix.one_apply]
    split <;> simp_all
  | cons e l ih =>
    have hh : product ℝ l i j ≤ product ℝ (e::l) i j := by
      change _ ≤ (e.matrix ℝ *ᵥ fun u ↦ product ℝ l u j) i
      by_cases he : i = e.winner
      · rw [he,Arrow.mul_winner]
        exact le_add_of_nonneg_right (ih _).1
      rw [Arrow.mul_other _ _ he]
    exact ⟨(ih i).1.trans hh,fun h ↦ ((ih i).2 h).trans hh⟩

theorem entry_join (l v : List (Arrow (Fin k))) (i j a : Fin k) :
    product ℝ l i a * product ℝ v a j ≤ product ℝ (l++v) i j := by
  rw [product_append,Matrix.mul_apply]
  exact single_le_sum (fun u _ ↦ mul_nonneg (entry_grow l i u).1 (entry_grow v u j).1)
    (mem_univ a)

theorem entry_left (l v : List (Arrow (Fin k))) (i j : Fin k) :
    product ℝ l i j ≤ product ℝ (l++v) i j :=
  (le_mul_of_one_le_right (entry_grow l i j).1 ((entry_grow v j j).2 rfl)).trans
    (entry_join _ _ _ _ _)

theorem entry_right (l v : List (Arrow (Fin k))) (i j : Fin k) :
    product ℝ v i j ≤ product ℝ (l++v) i j :=
  (le_mul_of_one_le_left (entry_grow v i j).1 ((entry_grow l i i).2 rfl)).trans
    (entry_join _ _ _ _ _)

theorem winning (e : Arrow (Fin k)) :
    0 < product ℝ [e] e.winner e.loser := by
  simp only [product,List.map_cons,List.map_nil,List.prod_nil,List.prod_cons,mul_one,
    Arrow.matrix,Matrix.transvection,Matrix.add_apply,Matrix.single_apply,Matrix.one_apply]
  split_ifs <;> simp_all

end Order

end PMix.Fixed
