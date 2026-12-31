module

public import PCoeff.Fringe

/-! # Controlling the displaced grid in the normalized truncation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}

open Radial Radial.Upper Metric
variable {b t : ℝ}

open PMix.SectionMap
open scoped Pointwise


def stretch (k : ℕ) : ℝ := 1 + 6*k
def shift (b : ℝ) : Fin k → ℝ := fun _ ↦ 2*b
def missed (p r : Rows (Fin k)) (W : List (Arrow (Fin k))) :=
  simplex k \ seen r W p

theorem stretch_ge (k : ℕ) : 1 ≤ stretch k := le_add_of_nonneg_right (by positivity)
theorem stretch_pos (k : ℕ) : 0 < stretch k := zero_lt_one.trans_le (stretch_ge k)

theorem total_diff (x : Fin k → ℝ) : |∑ i, x i| ≤ (k:ℝ)*‖x‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Real.norm_eq_abs] using
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ norm_le_pi_norm x i)

theorem missed_normal (p r : Rows (Fin k)) (W : List (Arrow (Fin k))) :
    across (missed p r W) k := by
  intro x hx y hy a b
  have he := total_diff (a • x - b • y)
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum,
    hx.1.2,hy.1.2,mul_one] at he
  exact he

theorem shift_close (hb : 0 < b) (hd : ‖y-x‖ ≤ b) :
    ‖y + shift b - x‖ ≤ 3*b := by
  have hu : ‖(shift b : Fin k → ℝ)‖ ≤ 2*b := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [shift,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add hd hu).trans_eq (by ring))

theorem shift_cap (hx : x ∈ simplex k) (ht : t ∈ Icc (1:ℝ) (1+3*k)) (hb : 0 < b)
    (hb' : b ≤ 1) (hd : ‖y-t • x‖ ≤ b) :
    (stretch k)⁻¹ • (y + shift b) ∈ cap 1 := by
  have hc := stretch_pos k
  refine (cap_one _).mpr ⟨fun i ↦ ?_,?_⟩
  · have hu := (norm_le_pi_norm _ i).trans hd
    rw [Real.norm_eq_abs,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hu
    refine mul_pos (inv_pos.mpr hc) (show 0 < y i + 2*b from ?_)
    linarith only [(abs_le.mp hu).1,hb,mul_nonneg (zero_le_one.trans ht.1) (hx.1 i)]
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  rw [inv_mul_le_iff₀ hc,mul_one]
  have hu := (le_abs_self _).trans ((total_diff _).trans (mul_le_mul_of_nonneg_left
    (shift_close hb hd) (Nat.cast_nonneg _)))
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum,
    hx.2,mul_one] at hu
  unfold stretch
  linarith only [hu,ht.2,mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℝ) k)]

end Speed

end PMix.Fixed
