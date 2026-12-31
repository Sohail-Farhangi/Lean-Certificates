module

public import PCoeff.AbsoluteShear

/-! # Stability under a sum of paired directions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

open PMix.Wedge
variable {J : Square k} {u : Row k} {U : Submodule ℝ (Blade k)}


def Along (J : Square k) (U : Submodule ℝ (Blade k)) (u : Row k) :=
  ∀ t, Holds U (bend J u t)

theorem Along.combine (h : Jᵀ = -J) (hx : Along J U x) (hy : Along J U y)
    (he : pair J x y ≠ 0) (t : ℝ) : Along J U (y + t • x) := by
  intro v
  let r := t / pair J x y
  have hh := ((hx r).mul (hy v)).mul (hx (-r))
  rw [bend_conjugate (bend_symp h x r),Matrix.mul_assoc,bend_add h,add_neg_cancel,
    bend_zero,Matrix.mul_one,Order.bend_column,show r * pair J x y = t from
      div_mul_cancel₀ _ he] at hh
  exact hh

theorem Along.plus (h : Jᵀ = -J) (hx : Along J U x) (hy : Along J U y)
    (he : pair J x y ≠ 0) : Along J U (x + y) := by
  simpa only [one_smul,add_comm] using hx.combine h hy he 1

end Absolute

end PMix.Fixed
