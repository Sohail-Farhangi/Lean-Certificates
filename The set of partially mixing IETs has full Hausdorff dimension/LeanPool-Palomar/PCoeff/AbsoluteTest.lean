module

public import PCoeff.AbsolutePencil

/-! # Two independent first-order growth directions -/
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


theorem slope_test {w : Row k} (hx : pair J x z ≠ 0) (hy : pair J y z = 0)
    (hw : pair J y w ≠ 0) :
    cross (slope J x y *ᵥ z) (slope J x y *ᵥ w) ≠ 0 := by
  intro he
  have ht := congrArg (test (J *ᵥ z) (J *ᵥ w)) he
  rw [map_zero,test_cross,slope_eval,slope_eval,hy,zero_smul,add_zero] at ht
  simp only [smul_vecMul,add_vecMul,add_dotProduct,smul_dotProduct,smul_eq_mul,Matrix.dotProduct_mulVec] at ht
  unfold pair at *
  rw [hy] at ht
  apply pow_ne_zero 2 (mul_ne_zero hx hw)
  linear_combination ht

end Absolute

end PMix.Fixed
