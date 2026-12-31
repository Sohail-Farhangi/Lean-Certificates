module

public import PCoeff.AbsoluteIntegral
public import PCoeff.AbsoluteMorphism

/-! # The quotient representation remains unimodular -/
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

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

variable {M N : Matrix (Fin k) (Fin k) ℝ}


theorem down_unit (h : Descends p M) (hu : IsUnit M) : IsUnit (B.down M) := by
  apply IsUnit.of_mul_eq_one (B.down M⁻¹)
  rw [← B.down_mul h,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),B.down_one]

theorem down_lattice (hp : p.Valid) (h : Descends p M) (hg : LatticeAction M) :
    LatticeAction (B.down M) := by
  intro v
  rw [← B.grid_lift hp (v ᵥ* B.down M),vecMul_vecMul,B.intertwine h,← vecMul_vecMul,hg,
    B.grid_lift hp]

theorem walk_lattice (hp : p.Valid) (h : Walk p l p) :
    LatticeAction (B.down (product ℝ l)) :=
  B.down_lattice hp (descends_walk hp h) h.lattice

end Frame

end Absolute

end PMix.Fixed
