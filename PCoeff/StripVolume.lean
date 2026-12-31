module

public import PCoeff.InnerStrip

/-! # Volume of a strip by disjoint translates -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Upper
open Real Metric
open scoped Classical
variable {H C r b t : ℝ} {s : Set (Space d)} {ι : Type*} [Fintype ι]

variable {f : Space d →ₗ[ℝ] ℝ} {x y : Space d}


theorem slide_inside (hy : maximal f b y) (hb : 0 < b) :
    (⋃ i, slide f b y i) ⊆ closedBall 0 2 := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hz : ‖x + (i.val : ℝ) • y‖ ≤ 1 := hi.1
  have hc : (i.val:ℝ)*b ≤ 1 := (le_div_iff₀ hb).mp
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (by positivity)))
  rw [mem_closedBall,dist_zero_right]
  have he : ‖(i.val:ℝ) • y‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hy.1 (Nat.cast_nonneg _)).trans hc
  simpa only [add_sub_cancel_right,one_add_one_eq_two] using
    (norm_sub_le (x+(i.val:ℝ) • y) ((i.val:ℝ) • y)).trans (add_le_add hz he)

theorem strip_finite (f : Space d →ₗ[ℝ] ℝ) (b : ℝ) : volume (strip f b) ≠ ∞ :=
  measure_ne_top_of_subset (show strip f b ⊆ closedBall 0 1 from fun x hx ↦ by
    rw [mem_closedBall,dist_zero_right]; exact hx.1) (measure_closedBall_lt_top.ne)

theorem strip_le (f : Space d →ₗ[ℝ] ℝ) (hb : 0 < b) :
    volume.real (strip f b) ≤ 4^d*b := by
  obtain ⟨y,hy⟩ := maximal_exists f hb
  have hu := measureReal_mono (μ:=volume) (slide_inside hy hb)
    measure_closedBall_lt_top.ne
  rw [point_volume _ (by norm_num),measureReal_iUnion_fintype (slide_disjoint hy)
    (fun _ ↦ (strip_meas f hb).preimage (by fun_prop)) (fun _ ↦ by
      rw [slide,measure_preimage_add_right]; exact strip_finite _ _)] at hu
  have ha : (levels b:ℝ)*volume.real (strip f b) ≤ 4^d := by
    simpa only [measureReal_def,slide,measure_preimage_add_right,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,show (2:ℝ)*2 = 4 by norm_num] using hu
  refine (le_mul_of_one_le_left measureReal_nonneg (rich hb)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ha hb.le

end Upper

end Radial

end PMix.Fixed
