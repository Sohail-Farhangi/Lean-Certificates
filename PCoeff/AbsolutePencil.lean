module

public import PCoeff.AbsoluteAffine
public import PCoeff.AbsoluteShear

/-! # Two orthogonal transvections yield a matrix pencil -/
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


def slope (J : Square k) (u v : Row k) :=
  vecMulVec u (u ᵥ* J) + vecMulVec v (v ᵥ* J)

theorem pencil (h : pair J x y = 0) (t : ℝ) :
    bend J x t * bend J y t = 1 + t • slope J x y := by
  have hz : (x ᵥ* J) ⬝ᵥ y = 0 := h
  have h₀ : vecMulVec x (0 : Row k) = 0 := by ext; simp
  simp only [bend,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,vecMulVec_mul_vecMulVec,hz,zero_smul,h₀,
    smul_zero,add_zero,slope,smul_add]
  ac_rfl

theorem slope_eval (J : Square k) (x y z : Row k) :
    slope J x y *ᵥ z = pair J x z • x + pair J y z • y := by
  rw [slope,add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec]
  ext i
  simp [pair,mul_comm]

end Absolute

end PMix.Fixed
