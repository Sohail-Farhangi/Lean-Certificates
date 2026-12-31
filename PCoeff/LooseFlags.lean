module

public import PCoeff.ConeAct

/-! # Control of flags for vectors with nonnegative heights -/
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

variable {A J : List (Arrow (Fin k))}

variable {D L U R c η : ℝ}


structure Loose (p : Rows (Fin k)) (x : Fin k → ℝ) (D : ℝ) : Prop where
  nn : ∀ i, 0 ≤ height p x i
  top : ∀ i, -D ≤ up p x i
  bot : ∀ i, -D ≤ dn p x i

theorem Loose.step (hx : Loose p x D) (h : Cuts p q e x y) : Loose q y D := by
  constructor
  · intro i
    rw [height_step h,gain_matrix]
    by_cases hi : i = e.loser
    · subst i
      rw [gain_self]
      exact add_nonneg (hx.nn _) (hx.nn _)
    rw [gain_other _ _ hi]
    exact hx.nn _
  · intro i
    rw [(flag_step h i).1]
    exact (hx.top i).trans (le_add_of_nonneg_right (ite_nonneg (hx.nn _) le_rfl))
  intro i
  rw [(flag_step h i).2]
  exact (hx.bot i).trans (le_add_of_nonneg_right (ite_nonneg (hx.nn _) le_rfl))

theorem Loose.walk (h : Walk p l q) (hp : p.Valid) (hx : Loose p (product ℝ l *ᵥ y) D) :
    Loose q y D := by
  induction h with
  | nil => simpa [product] using hx
  | @cons p r q e l he _ ih =>
    change Loose p ((e.matrix ℝ * product ℝ l) *ᵥ y) D at hx
    rw [← mulVec_mulVec] at hx
    exact ih (he.valid hp) (hx.step (signed he hp _))

theorem Loose.pass (hx : Loose p x D) (h : Walk p l q) (hp : p.Valid) :
    Loose q (undo l x) D :=
  Loose.walk h hp (by rw [cancel h]; exact hx)

theorem Loose.total_nn (hx : Loose p x D) : 0 ≤ total p x := by
  rw [total_eq]
  exact sum_nonneg fun i _ ↦ hx.nn i

theorem Loose.height_le (hx : Loose p x D) (i : Fin k) : height p x i ≤ total p x := by
  rw [total_eq]
  exact single_le_sum (fun j _ ↦ hx.nn j) (mem_univ i)

end Suspend

end PMix.Fixed
