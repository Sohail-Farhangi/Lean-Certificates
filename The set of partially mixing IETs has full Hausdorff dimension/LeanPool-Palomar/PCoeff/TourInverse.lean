module

public import PCoeff.TourPowers

/-! # The inverse of the repeated winner action -/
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

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}


variable {n : ℕ}

theorem growsAt.inv (h : growsAt p a A n l) (ha : a ∉ A) (x : Fin k → ℝ) :
    undo l x = x + (-(n * spanLen A x)) • atom a := by
  let y := x + (-(n * spanLen A x)) • atom a
  have he : spanLen A y = spanLen A x := by
    apply spanLen_congr
    intro j hj
    have ht : j ≠ a := fun e ↦ ha (e ▸ hj)
    simp [y,atom,ht]
  have ht := h.2 y
  rw [he] at ht
  have hz : product ℝ l *ᵥ y = x := by
    rw [ht]
    simp [y,add_assoc]
  exact (congrArg (undo l) hz).symm.trans (cancel' h.1 y)

end Order

end PMix.Fixed
