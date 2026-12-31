module

public import PCoeff.ReturnBranch
public import PCoeff.Undo

/-! # Unimodular linear maps for both directions of a return -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}


open Suspend

theorem volume_linear {T : Space k →ₗ[ℝ] Space k} (h : LinearMap.det T = 1) :
    MeasurePreserving T volume volume := by
  have hm := T.continuous_of_finiteDimensional.measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.addHaar_preimage_linearMap _
    (show LinearMap.det T ≠ 0 by rw [h]; norm_num)]
  simp [h]

theorem volume_matrix (h : Walk p l r) :
    MeasurePreserving (Matrix.toLin' (product ℝ l)) volume volume := by
  apply volume_linear
  rw [LinearMap.det_toLin',h.det_product]

theorem volume_inverse (h : Walk p l r) :
    MeasurePreserving (undo l) volume volume := by
  apply volume_linear
  rw [undo,LinearMap.det_toLin',Matrix.det_nonsing_inv,h.det_product]
  simp

theorem bound_simplex (hx : x ∈ simplex k) : ‖x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (hx.1 i)]
  exact simplex_le hx i

theorem simp_normal : across (simplex k) k := by
  intro x hx y hy a b
  have he := Speed.total_diff (a • x - b • y)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum,
    hx.2,hy.2,mul_one] at he
  exact he

end Return

end PMix.Fixed
