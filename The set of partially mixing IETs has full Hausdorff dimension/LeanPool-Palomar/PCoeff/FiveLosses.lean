module

public import PCoeff.StopScales

/-! # Combining all five losses in the collision exponent -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real
variable {C H U K p δ : ℝ}


def prefactor (d M : ℕ) (C H U K : ℝ) :=
  (M:ℝ) * pairCost d C H U 1 1 * K^5 * (2:ℝ)^(d-1)

theorem prefactor_nn (d M : ℕ) (hC : 0 < C) (hU : 0 ≤ U) (hK : 1 ≤ K) :
    0 ≤ prefactor d M C H U K := by
  have hp := pair_cost_nn (H := H) (A := 1) (B := 1) d hC hU
  have hk := zero_le_one.trans hK
  unfold prefactor
  positivity

theorem combine (d M n : ℕ) (C H U K δ p : ℝ) :
    overhead K δ n ^ 2 * ((((M*n:ℕ):ℝ)) * (prefixCost K δ p n *
      (pairCost d C H U 1 1*overhead K δ n*overhead K δ n *
        fsize n^d * bsize n^(d-1)))) =
    prefactor d M C H U K * n * exp (-floorDim d p δ * n) := by
  unfold overhead prefixCost prefactor fsize bsize floorDim
  unfold overhead
  rw [Nat.cast_mul,mul_pow (2:ℝ),← exp_nat_mul,← exp_nat_mul]
  rw [show -((((d-1:ℕ):ℝ) - ((d:ℝ)-p)/2 - 5*δ)) * n =
    (5:ℕ) * (δ*n) + (-p*n/2) + (d:ℝ)*(n/2) + ((d-1:ℕ):ℝ)*(-(n:ℝ)) by norm_num; ring]
  rw [exp_add,exp_add,exp_add,exp_nat_mul (δ*n) 5]
  ring

end Radial

end PMix.Fixed
