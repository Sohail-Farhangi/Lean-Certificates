module

public import PCoeff.AngleWidth

/-! # Uniform contraction bound in reduced height coordinates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}

open PMix.Wedge
variable {q : Box S} {v₀ w₀ : Row S.base.dim} {j e : ℕ}


def coeff (S : Shining π) := ‖(Suspend.row S.row).toContinuousLinearMap‖ + 1

theorem coeff_pos (S : Shining π) : 0 < coeff S := by unfold coeff; positivity

theorem reduced_bound (hx : x ∈ slice S.R) : ‖reduced S x‖ ≤ coeff S := by
  have hh : ‖x‖ ≤ 1 := by
    apply bound_row zero_le_one
    intro i
    rw [abs_of_nonneg (hx.2.1 i)]
    exact simplex_le hx.2 i
  refine (S.base.inc_norm _).trans ?_
  let F := (Suspend.row S.row).toContinuousLinearMap
  exact (F.le_opNorm x).trans ((mul_le_of_le_one_right (norm_nonneg F) hh).trans
    (le_add_of_nonneg_right zero_le_one))

theorem width_bound (H : Block S.row S.L S.R j) (hx : x ∈ slice S.R) :
    ‖reduced S (widthMap H x) ᵥ* S.base.down (product ℝ (spell H))‖ ≤ coeff S := by
  rw [reduced_width,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (inv_nonneg.mpr (zero_le_one.trans (den_one H hx)))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (den_one _ hx))).trans
    (reduced_bound hx)

theorem reduced_scale (s : ℝ) (x : Space (p+2)) : reduced S (s • x) = s • reduced S x := by
  change Suspend.row S.row (s • x) ᵥ* S.base.inc = _
  rw [map_smul,smul_vecMul]
  rfl

end Bridge

end Mosaic

end PMix.Fixed
