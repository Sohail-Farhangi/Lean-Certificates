module

public import PCoeff.Sheet
public import PCoeff.BoxCover

/-! # From volume savings along a grid to a covering-cost bound -/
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


variable {δ a L : ℝ}

theorem power_card (hb : 0 < b) (ha : 0 ≤ a) (hd : t+δ+1 = d)
    (h : a*levels b*(2*b)^d ≤ L*b^δ) : a*b^t ≤ L := by
  have he : b^t * b^δ * b = b^d := by
    rw [← Real.rpow_add hb,← Real.rpow_add_one hb.ne',hd,Real.rpow_natCast]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hb δ)
  calc
    a * b^t * b^δ ≤ a*b^t*b^δ*((levels b:ℝ)*b) :=
      le_mul_of_one_le_right (by positivity) (rich hb)
    _ = a*levels b*(b^t*b^δ*b) := by ring
    _ ≤ a*levels b*(2*b)^d := by
      rw [he]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (by linarith) _) (by positivity)
    _ ≤ _ := h

theorem power_sheet (hb : 0 < b) (ht : 0 ≤ t) (hd : t+δ+1 = d)
    (h : ∀ E : Finset (Space d), (E : Set _) ⊆ s → apart b E →
      (E.card:ℝ)*levels b*(2*b)^d ≤ L*b^δ) :
    Nonempty (Sheet s t (L*4^t) (4*b)) := by
  have hp := Real.rpow_pos_of_pos hb t
  obtain ⟨E,he,hc⟩ := select (s:=s) (t:=L/b^t) hb fun E he hp' ↦
    (le_div_iff₀ hp).mpr (power_card hb (Nat.cast_nonneg _) hd (h E he hp'))
  refine ⟨⟨E,fun x ↦ closedBall x.val (2*b),fun _ ↦ ball_diam _ _,hc,?_⟩⟩
  rw [tsum_fintype]
  refine (sumCost_le E hb ht).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [Real.mul_rpow (by norm_num) hb.le,← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp he) (by positivity)

end Upper

end Radial

end PMix.Fixed
