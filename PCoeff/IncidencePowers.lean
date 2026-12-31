module

public import PCoeff.IncidenceDouble

/-! # The small-ball loss across twenty-four powers -/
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


theorem power_le (ha : a ∈ Ioc (0:ℝ) 1) {m n : ℕ} (hm : n ≤ m) :
    a^m ≤ a^n := pow_le_pow_of_le_one ha.1.le ha.2 hm

theorem Growth.at_power (h : Growth μ ε C) (hC : 0 ≤ C)
    (ha : a ∈ Ioc (0:ℝ) 1) {n : ℕ} (hn : n*ε ≤ 1) :
    Density μ (C/a) (a^n) := by
  have hp := ha.1
  have he : (a^n)^(-ε) ≤ a⁻¹ := by
    rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hp ha.2 (by linarith)
  intro y
  refine (h _ (pow_pos ha.1 _) (pow_le_one₀ hp.le ha.2) y).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC) (by positivity)

end Incidence

end PMix.Fixed
