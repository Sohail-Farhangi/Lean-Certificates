module

public import PCoeff.LineAdd

/-! # Summing a bounded collection of linear pieces -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}


variable {α : Type} {E : Finset α}

theorem line_sum (R : α → (Fin k → ℝ) → ℝ) (h : ∀ i ∈ E, Line m (R i)) :
    Line (E.card*m) (fun x ↦ ∑ i ∈ E, R i x) := by
  induction E using Finset.induction_on with
  | empty => simpa using zero_line k
  | @insert i E hi ih =>
    have h₁ := h i (mem_insert_self i E)
    have h₂ := ih (fun j hj ↦ h j (mem_insert_of_mem hj))
    simp only [card_insert_of_notMem hi,Nat.succ_mul,sum_insert hi]
    rw [add_comm]
    exact h₁.add h₂

theorem line_total (R : α → (Fin k → ℝ) → ℝ) (h : ∀ i ∈ E, Line m (R i))
    (he : E.card ≤ N) :
    Line (N*m) (fun x ↦ ∑ i ∈ E, R i x) :=
  (line_sum R h).mono (Nat.mul_le_mul_right _ he)

end Pencil

end PMix.Fixed
