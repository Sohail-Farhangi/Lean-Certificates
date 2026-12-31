module

public import PCoeff.Budget

/-! # The pressure at the ambient exponent tends to zero -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Data
variable {ι X : Type*} {G : Gauge ι} {W : ℝ → Window ι X} (D : Data G W) {p q r u : ℝ}
include D


open Real

theorem ambient_pressure (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      log r ≤ pressure (G.Z (W u).safe) G.b ∧ pressure (G.Z (W u).safe) G.b ≤ 0 := by
  filter_upwards [D.estimates,D.lower hr hr'] with u he hl
  have hb := right_mem_Icc.mpr G.ab.le
  have h := he.estimate G.b hb
  have hh := h.growth.1
  have ht (x : ℝ) : Tendsto (fun n : ℕ ↦ x / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  constructor
  · have ho := (ht (log D.volume)).add_const (log r)
    rw [zero_add] at ho
    apply le_of_tendsto_of_tendsto ho hh
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h0 : 0 < (n:ℝ) := by positivity
    have hi := Real.log_le_log (mul_pos D.vpos (pow_pos hr n)) (hl n)
    rw [log_mul D.vpos.ne' (pow_pos hr n).ne',log_pow] at hi
    change log D.volume / (n:ℝ) + log r ≤ log (G.Z (W u).safe G.b n) / (n:ℝ)
    rw [le_div_iff₀ h0,add_mul,div_mul_cancel₀ _ h0.ne',mul_comm (log r)]
    exact hi
  refine le_of_tendsto_of_tendsto hh (ht (log D.ceiling)) (.of_forall fun n ↦ ?_)
  exact div_le_div_of_nonneg_right (log_le_log (h.pos n)
    ((G.mass_subset hb (Set.subset_univ _)).trans (D.bounded n))) (Nat.cast_nonneg n)

end Data
end Pressure
end PMix.Fixed
