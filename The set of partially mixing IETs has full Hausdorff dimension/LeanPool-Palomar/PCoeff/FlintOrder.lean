module

public import PCoeff.FlintDirect

/-! # End-to-end monotonicity within a directed word -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Flint
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem ascend (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (hf : follows p x U a b) (h : ∀ j ∈ U, 0 ≤ p.jump x j) : a ≤ b := by
  induction U generalizing a with
  | nil => exact le_of_eq hf
  | cons i U ih =>
    rw [follows] at hf
    apply le_trans _ (ih hf.2 (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)))
    rw [hp.iet_apply hx hf.1]
    exact le_add_of_nonneg_right (h _ List.mem_cons_self)

theorem descend_word (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (hf : follows p x U a b) (h : ∀ j ∈ U, p.jump x j ≤ 0) : b ≤ a := by
  induction U generalizing a with
  | nil => exact le_of_eq (Eq.symm hf)
  | cons i U ih =>
    rw [follows] at hf
    apply le_trans (ih hf.2 (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)))
    rw [hp.iet_apply hx hf.1]
    exact add_le_of_nonpos_right (h _ List.mem_cons_self)

end Flint
end Harbor
end RankBand
end PMix.Fixed
