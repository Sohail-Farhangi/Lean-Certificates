module

public import PCoeff.HazardCaution
public import PCoeff.HingeLog

/-! # Logarithmic rate of the exceptional set -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


open Hinge Real
variable {Q : ℝ}

def rangeAt (Q u : ℝ) := exp (Q * size u)
def thin (u : ℝ) := (size u)⁻¹^2

theorem range_one (hQ : 0 < Q) (hu : u ∈ Ioo (0:ℝ) 1) : 1 ≤ rangeAt Q u :=
  one_le_exp_iff.mpr (mul_nonneg hQ.le (log_pos ((one_lt_div hu.1).mpr hu.2)).le)

theorem dcost_zero (k : ℕ) (Q : ℝ) :
    Tendsto (fun u ↦ thin u * tariff k (2/u) (rangeAt Q u)) (𝓝[>] 0) (𝓝 0) := by
  have ht := size_top.inv_tendsto_atTop
  have hh := (((ht.pow 2).mul_const (log 2)).add (ht.mul_const (1+Q))).const_mul (k:ℝ)
  simp at hh
  refine hh.congr' ?_

  filter_upwards [unit_small] with u hu
  have hp : 0 < size u := log_pos ((one_lt_div hu.1).mpr hu.2)
  have he : log (2/u) = log 2 + size u := by
    rw [log_div (by norm_num) hu.1.ne',Hinge.size,one_div,log_inv,sub_eq_add_neg]
  rw [thin,tariff,rangeAt,log_exp,he]
  field_simp
  ring

end Hazard
end Prism
end PMix.Fixed
