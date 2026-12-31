module

public import PCoeff.ConeOperator
public import PCoeff.Undo
public import PCoeff.ColumnLength
public import PMix.Slice

/-! # Uniform control of inverse Rauzy matrices without a genus restriction -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}


theorem total_bound (h : Walk p l q) (hp : p.Valid) (hx : x ∈ cone p) :
    total q (undo l x) ≤ Speed.length l * total p x := by
  rw [total_eq,undo_height h hp,Speed.length_eq,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [vecMul,dotProduct,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (height_le hx i) (h.positiveColumns.nonneg _ _)

theorem Standard.inverse_bound (hp : Standard p) :
    ∃ C : ℝ, 0 < C ∧ ∀ l, Walk p l p → ∀ x,
      ‖(product ℝ l)⁻¹ *ᵥ x‖ ≤ C * Speed.length l * ‖x‖ := by
  obtain ⟨C,hC,h⟩ := hp.operator
  refine ⟨C,hC,fun l hl ↦ h (undo l) _ ((Nat.cast_nonneg _).trans
    (Speed.length_ge l)) ?_⟩
  intro y hy
  exact (hp.norm (undo_cone hl hp.1 hy)).trans (total_bound hl hp.1 hy)

theorem height_mono (h : Walk p l q) (hp : p.Valid) (hx : x ∈ cone p) :
    height p x ≤ height q (undo l x) := by
  have h₀ : ∀ y : Fin k → ℝ, (∀ i, 0 ≤ y i) → y ≤ y ᵥ* product ℝ l := by
    clear hp hx
    induction h with
    | nil => simp [product]
    | @cons p r q e l _ _ ih =>
      intro y hy
      have hh : y ≤ y ᵥ* e.matrix ℝ := by
        rw [gain_matrix]
        intro i
        by_cases hi : i = e.loser
        · subst i
          rw [gain_self]
          linarith only [hy e.winner]
        rw [gain_other _ _ hi]
      rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l from rfl,← vecMul_vecMul]
      exact hh.trans (ih _ (fun i ↦ (hy i).trans (hh i)))
  rw [undo_height h hp]
  exact h₀ _ (height_nn hx)

end Suspend

end PMix.Fixed
