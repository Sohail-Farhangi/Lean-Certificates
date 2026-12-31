module

public import PCoeff.ReversePlane

/-! # The chronological matrix contracts a reverse cylinder vector -/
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

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))


include C hs

theorem dual_floor (w : Block r A J n) (hx : x ∈ source r A) :
    (Speed.length A)⁻¹ * Speed.length (spell w) ≤
      total r (undo (spell w) x) := by
  rw [total_eq,undo_height (C.loop w) hs.1,Speed.length_eq (spell w),Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simp only [vecMul,dotProduct,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (source_floor C hs hx i)
    ((C.loop w).positiveColumns.nonneg i j)

theorem thin_reverse (w : Block r A J n) (x : Space k) (hx : x ∈ source r A) :
    ‖product ℝ (spell w) *ᵥ Suspend.act r (spell w) x‖ ≤
      Speed.length A * exp (-(gauge C M).roof n w) := by
  have : NeZero k := C.ne
  have ht := (mul_le_mul_of_nonneg_left (size_bounds C M w).1
    (C.pos_inv A).1.le).trans (dual_floor C hs w hx)
  have hp := mul_pos (C.pos_inv A).1 (exp_pos ((gauge C M).roof n w))
  have hh := one_div_le_one_div_of_le hp ht
  simp only [one_div,mul_inv,inv_inv] at hh
  rw [Suspend.act,unitVec,mulVec_smul,cancel (C.loop w),norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hp.trans_le ht)),exp_neg]
  exact (mul_le_of_le_one_right (inv_pos.mpr (hp.trans_le ht)).le
    (norm_of_base hs (source_base C hs hx))).trans hh

end Return

end PMix.Fixed
