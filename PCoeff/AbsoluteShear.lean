module

public import PCoeff.TourShear
public import PMix.AffineShear

/-! # Symplectic shears for a general alternating form -/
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


theorem reverse_pair (h : Jᵀ = - J) (x y : Row k) : pair J x y = -pair J y x := by
  rw [pair,← Matrix.dotProduct_mulVec,dotProduct_comm,← Matrix.vecMul_transpose J,h,
    vecMul_neg,neg_dotProduct]
  rfl

theorem bend_symp (h : Jᵀ = -J) (u : Row k) (t : ℝ) :
    (bend J u t)ᵀ * J * bend J u t = J := by
  apply Frame.cols_ext
  intro x
  rw [← mulVec_mulVec,← mulVec_mulVec,mulVec_transpose,bend_vec,Order.bend_column,
    mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (J *ᵥ u),Matrix.dotProduct_mulVec]
  have hz : (u ᵥ* J) ⬝ᵥ u = 0 := pair_diag h u
  have he : (J *ᵥ x) ⬝ᵥ u = pair J u x := by
    rw [dotProduct_comm,Matrix.dotProduct_mulVec]; rfl
  rw [hz,mul_zero,add_zero,he,add_assoc,← smul_add,← Matrix.mulVec_transpose J u,h,
    neg_mulVec,add_neg_cancel,smul_zero,add_zero]

end Absolute

end PMix.Fixed
