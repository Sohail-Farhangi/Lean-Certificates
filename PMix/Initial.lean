module

public import PMix.EvenStart
public import PMix.RauzyNormalized
public import PMix.MatrixAction

/-! # Explicit access from the genuine-cut order to the reversal section -/
@[expose] public section
noncomputable section
open PMix.SectionMap Finset Set
namespace PMix.Rauzy

variable {d : ℕ} {p q : Rows (Fin d)} {l : List (Arrow (Fin d))}

theorem Walk.positiveColumns (h : Walk p l q) : PositiveColumns (product ℝ l) := by
  induction h with
  | nil => exact PositiveColumns.one
  | @cons p q r e l he _ ih =>
    have hnn (i j : Fin d) : 0 ≤ e.matrix ℝ i j := by
      simp only [Arrow.matrix,Matrix.transvection,Matrix.add_apply,
        Matrix.one_apply,Matrix.single_apply]
      split_ifs <;> norm_num
    have hp (j : Fin d) : 0 < e.matrix ℝ j j := by
      simp only [Arrow.matrix,Matrix.transvection,Matrix.add_apply,
        Matrix.one_apply,Matrix.single_apply,ite_true]
      split_ifs <;> norm_num
    apply PositiveColumns.mul (A := e.matrix ℝ) _ ih
    exact ⟨hnn, fun j ↦ sum_pos' (fun i _ ↦ hnn i j) ⟨j,mem_univ _,hp j⟩,
      by rw [Arrow.matrix,Matrix.det_transvection_of_ne _ _ he.1,abs_one]⟩

end PMix.Rauzy

namespace PMix.Reversal
open PMix.Rauzy

variable {n : ℕ} {i : Fin (n+2)} {y : Fin (n+2) → ℝ}
    {l : List (Arrow (Fin (n+2)))} {t : ℝ}

def start (n : ℕ) := arrows .top (Fin.last (n+1)) (after (second n))

theorem initial_data (h : Walk (evenRows n) l (reversal (n+1))) :
    IsUnit (product ℝ l) ∧ (∀ j, 0 < ∑ i, product ℝ l i j) ∧
    ∀ x, Normalized x → Normalized (project (product ℝ l) x) :=
  ⟨h.product_isUnit ℝ, h.positiveColumns.col, fun _ hx ↦ (h.branch_iff.mpr ⟨hx,rfl⟩).1⟩

/-- A full loop may follow the fixed initial path. The return time
counts steps of the genuine-cut exchange, not of its induced map. -/
theorem even_first_return (h : Walk (reversal (n+1)) l (reversal (n+1)))
    (hy : Normalized y) (ht : t ∈ src y i) :
    let w := start n ++ l
    let x := project (product ℝ w) y
    let r := (mass (product ℝ w) y)⁻¹
    FirstReturn (exchange (evenOrder n) x) (Ico 0 r) (r*t)
      (∑ j, product ℤ w j i).toNat (r * exchange Fin.revPerm y t) := by
  rw [← reversal_piece] at ht
  simpa only [start,even_iet,reversal_iet] using
    ((even_to_reversal n).append h).project_return (even_valid n) hy ht

end PMix.Reversal
