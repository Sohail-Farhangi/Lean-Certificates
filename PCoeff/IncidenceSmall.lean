module

public import PCoeff.IncidenceRadial

/-! # Two geometric bounds for a radial fiber -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}


theorem small_base (ht : t ∈ Icc (1:ℝ) 2) (hx : t • x ∈ closedBall y r) :
    x ∈ closedBall (t⁻¹ • y) r := by
  have hp := zero_lt_one.trans_le ht.1
  rw [mem_closedBall,dist_eq_norm] at hx ⊢
  have he := le_mul_of_one_le_left (norm_nonneg (x - t⁻¹ • y)) ht.1
  refine he.trans ?_
  have hi := norm_smul t (x - t⁻¹ • y)
  rw [smul_sub,smul_inv_smul₀ hp.ne',Real.norm_eq_abs,abs_of_pos hp] at hi
  exact hi.ge.trans hx

theorem radial_small (hf : f x = 1) (hx : t • x ∈ closedBall y r) :
    t ∈ Icc (f y - ‖f‖*r) (f y + ‖f‖*r) := by
  rw [mem_closedBall,dist_eq_norm] at hx
  have hi := (f.le_opNorm (t • x - y)).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg f))
  rw [map_sub,map_smul,hf,smul_eq_mul,mul_one,Real.norm_eq_abs,abs_le] at hi
  constructor <;> linarith only [hi.1,hi.2]

theorem radial_volume (a : ℝ) (hr : 0 ≤ r) :
    radial.real (Icc (a-r) (a+r)) ≤ 2*r := by
  rw [measureReal_def,radial,Measure.restrict_apply measurableSet_Icc]
  refine (ENNReal.toReal_mono (by simp) (measure_mono
    (Set.inter_subset_left (s := Icc (a-r) (a+r)) (t := Icc (1:ℝ) 2)))).trans_eq ?_
  rw [Real.volume_Icc,show a+r-(a-r) = 2*r by ring,ENNReal.toReal_ofReal (by positivity)]

end Incidence

end PMix.Fixed
