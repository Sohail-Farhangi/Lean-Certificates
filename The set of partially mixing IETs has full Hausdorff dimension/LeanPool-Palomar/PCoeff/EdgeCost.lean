module

public import PCoeff.EdgeJump
public import PCoeff.EdgePeel

/-! # Strict growth of a positive roof along prefixes -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}

variable {s : ℝ} {L : List (Fin k)}


def cost (z : Fin k → ℝ) (u : List (Fin k)) := z ⬝ᵥ vector u

theorem cost_add (z : Fin k → ℝ) (u w : List (Fin k)) :
    cost z (u++w) = cost z u + cost z w := by
  rw [cost,append_vector,dotProduct_add]; rfl

theorem cost_one (z : Fin k → ℝ) (i : Fin k) : cost z [i] = z i := by
  simp [cost,dotProduct,vector,visits]

theorem cost_nn (hz : ∀ i, 0 < z i) (u : List (Fin k)) : 0 ≤ cost z u :=
  by
    induction u with
    | nil => simp [cost,dotProduct,vector,visits]
    | cons i u ih =>
      rw [show i::u = [i]++u from rfl,cost_add,cost_one]
      exact add_nonneg (hz i).le ih

theorem cost_zero (hz : ∀ i, 0 < z i) (hu : cost z u = 0) : u = [] := by
  cases u with
  | nil => rfl
  | cons i u =>
    have hh := cost_nn hz u
    rw [show i::u = [i]++u from rfl,cost_add,cost_one] at hu
    linarith only [hu,hh,hz i]

end Edge

end PMix.Fixed
