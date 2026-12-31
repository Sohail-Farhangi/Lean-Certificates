module

public import PCoeff.HingeLog

/-! # A logarithmic number of opportunities survives the return tail -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

open Radial
variable {u δ : ℝ}


open Real
variable {σ c₀ D : ℝ}

theorem log_lower (k : ℕ) (hc : 0 < c₀) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), (c₀ / (4 * log 2)) * scale k u ≤
      c₀ * ((count u : ℝ) * u^(k-1)) := by
  filter_upwards [unit_small,count_lower] with u hu hh
  have hp := hu.1
  rw [show c₀ / (4 * log 2) * scale k u = c₀ * (size u / (4 * log 2) * u^(k-1)) by
    unfold size scale; ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) hc.le

theorem tail_loss (hk : 2 ≤ k) (hc : 0 < c₀) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), u^k * B ≤ offset u * (c₀ * scale k u) := by
  filter_upwards [unit_small,offset_top.eventually (eventually_ge_atTop 1),
    size_top.eventually (eventually_ge_atTop (B/c₀))] with u hu ho ht
  have hp := hu.1
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg hc.le (scale_pos k hu).le) ho)
  have h := (div_le_iff₀ hc).mp ht
  rw [show u^k = u^(k-1) * u by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]]
  change _ ≤ c₀ * (u^(k-1)*size u)
  linarith only [mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hB hu.2.le).trans h)
    (pow_nonneg hp.le (k-1))]

end Hinge

end Prism
end PMix.Fixed
