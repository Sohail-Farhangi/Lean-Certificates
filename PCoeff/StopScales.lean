module

public import PCoeff.PairCost

/-! # Normalizations for stopping at inverse square root scale -/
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


def bsize (n : ℕ) := 2*exp (-(n:ℝ))
def fsize (n : ℕ) := exp ((n:ℝ)/2)
def overhead (K δ : ℝ) (n : ℕ) := K*exp (δ*n)
def prefixCost (K δ p : ℝ) (n : ℕ) := overhead K δ n * exp (-p*(n:ℝ)/2)
def floorDim (d : ℕ) (p δ : ℝ) := ((d-1:ℕ):ℝ) - ((d:ℝ)-p)/2 - 5*δ

theorem bsize_mem {n : ℕ} (hn : 1 ≤ n) : bsize n ∈ Ioc (0:ℝ) 1 := by
  unfold bsize
  refine ⟨by positivity,?_⟩
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith [Real.add_one_le_exp n]


theorem log2_low : 1/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

theorem rad_formula (n : ℕ) : rad n = exp (-8 * log 2 * n) := by
  unfold rad mesh
  rw [show -8 * log 2 * (n:ℝ) = -((8:ℕ) * (n * log 2)) by norm_num; ring,
    Real.exp_neg,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),inv_pow]

theorem rad_exp (n : ℕ) : rad n ≤ exp (-(n:ℝ)) := by
  rw [rad_formula,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right log2_low (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    Nat.cast_nonneg (α:=ℝ) n]

theorem overhead_ge (hK : 1 ≤ K) (hδ : 0 ≤ δ) (n : ℕ) : 1 ≤ overhead K δ n :=
  one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp_iff.mpr (by positivity))

end Radial

end PMix.Fixed
