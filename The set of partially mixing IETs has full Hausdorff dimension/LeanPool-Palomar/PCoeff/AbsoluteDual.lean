module

public import PCoeff.AbsoluteNondegenerate
public import PMix.DualForm

/-! # The induced form on row directions -/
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

open PMix.Wedge


def dual := B.symp⁻¹

theorem unit_dual (hp : p.Valid) : IsUnit B.dual := by
  apply IsUnit.of_mul_eq_one B.symp
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (B.symp_unit hp))

theorem skew_dual (hp : p.Valid) : B.dualᵀ = -B.dual := by
  have hu := (isUnit_iff_isUnit_det _).mp (B.symp_unit hp)
  have ht := congrArg Matrix.transpose (Matrix.mul_nonsing_inv _ hu)
  rw [transpose_mul,B.skew_symp hp,Matrix.mul_neg,transpose_one] at ht
  apply (B.symp_unit hp).mul_left_inj.mp
  rw [neg_mul,dual,Matrix.nonsing_inv_mul _ hu]
  rw [← ht,neg_neg]

theorem dual_preserved (hp : p.Valid) (h : Walk p l p) :
    Preserves B.dual (B.down (product ℝ l)) := by
  let M := B.down (product ℝ l)
  have hs : Mᵀ * B.symp * M = B.symp := B.symp_down hp (walk_form hp h)
  have hM : IsUnit M := B.down_unit (descends_walk hp h) (h.product_isUnit ℝ)
  apply (B.symp_unit hp).mul_left_inj.mp
  apply hM.mul_left_inj.mp
  change M * B.symp⁻¹ * Mᵀ * B.symp * M = B.symp⁻¹ * B.symp * M
  rw [Matrix.mul_assoc (M * B.symp⁻¹),Matrix.mul_assoc (M * B.symp⁻¹),hs,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (B.symp_unit hp)),
    Matrix.one_mul,Matrix.mul_one]

end Frame

end Absolute

end PMix.Fixed
