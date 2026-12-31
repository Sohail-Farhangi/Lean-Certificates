module

public import PCoeff.FlagBracket

/-! # From flag slack to distance on the normalized slice -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {A J : List (Arrow (Fin k))}

variable {D L U R c η : ℝ}


theorem norm_cancel (hy : y ∈ cone p) (hp : Standard p) (ht : 0 < total p y)
    (hz : Loose p z D) (hD : 0 ≤ D) :
    ‖z - total p z • unitVec p y‖ ≤ 2 * (total p z + D) := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz.total_nn]
  have hh := norm_of_base hp (unit_base hy ht)
  exact (add_le_add (hz.norm hp hD) (mul_le_of_le_one_right hz.total_nn hh)).trans_eq (by ring)

theorem Near.bound (h : Near p x y η R) (hp : Standard p) (hη : 0 < η) :
    ‖unitVec p x-unitVec p y‖ ≤ 2*R/η := by
  obtain ⟨D,L,U,h,hL,hU⟩ := h
  have ht := h.pos
  have hD := h.slack
  have hlo := (mul_le_mul_of_nonneg_right hL ht.le).trans h.lower
  have hpos := (mul_pos hη ht).trans_le hlo
  have he : (x-L • y) - total p (x-L • y) • unitVec p y =
      total p x • (unitVec p x-unitVec p y) := by
    rw [map_sub,map_smul,smul_eq_mul,sub_smul,mul_smul,unit_rep ht,smul_sub,unit_rep hpos]
    abel
  have hh := norm_cancel h.right hp ht h.low (by positivity)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hpos] at hh
  rw [le_div_iff₀ hη]
  apply le_of_mul_le_mul_right _ ht
  rw [mul_assoc,mul_comm _ (η * _)]
  refine (mul_le_mul_of_nonneg_right hlo (norm_nonneg _)).trans (hh.trans ?_)
  have ha := h.bound_low
  have hb := mul_le_mul_of_nonneg_right hU ht.le
  linarith only [ha,hb,mul_nonneg (sub_nonneg.mpr h.le) ht.le]

end Suspend

end PMix.Fixed
