module

public import PCoeff.CoverExponent

/-! # A cover with cost proportional to the pressure weight -/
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


def budget (d : ℕ) (H C p : ℝ) := size H C ^ d * 4^(Section.rhs (k:=d) p)

theorem budget_nn (d : ℕ) (hH : 1 ≤ H) (hC : 0 < C) (p : ℝ) : 0 ≤ budget d H C p :=
  mul_nonneg (pow_nonneg (size_nn hH hC) _) (rpow_nonneg (by norm_num) _)

def sumCost (t : ℝ) (E : Finset (Space d)) (b : ℝ) :=
  ∑ x : E, ediam (closedBall x.val (2*b)) ^ t

theorem sumCost_le (E : Finset (Space d)) (hb : 0 < b) (ht : 0 ≤ t) :
    sumCost t E b ≤ ENNReal.ofReal (E.card * (4*b)^t) := by
  unfold sumCost
  refine (Finset.sum_le_sum (s:=Finset.univ)
    (fun x _ ↦ ENNReal.rpow_le_rpow (ball_diam x.val b) ht)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ht,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem Box.cover (Q : Box s H C r) (hd : 1 ≤ d)
    (hH : 1 ≤ H) (hC : 0 < C) {p : ℝ} (hp : 0 ≤ Section.rhs (k:=d) p) :
    ∃ E : Finset (Space d), s ⊆ ⋃ x : E, closedBall x.val (2*scale r) ∧
      sumCost (Section.rhs (k:=d) p) E (scale r) ≤
        ENNReal.ofReal (budget d H C p * exp (-p*r)) := by
  obtain ⟨E,he,hc⟩ := select (s:=s) (scale_pos r) (fun _ ↦ Q.count hH hC)
  refine ⟨E,hc,(sumCost_le E (scale_pos r) hp).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact (mul_le_mul_of_nonneg_right he (rpow_nonneg
    (mul_nonneg (by norm_num) (scale_pos _).le) _)).trans_eq (formula hd p r _)

end Upper

end Radial

end PMix.Fixed
