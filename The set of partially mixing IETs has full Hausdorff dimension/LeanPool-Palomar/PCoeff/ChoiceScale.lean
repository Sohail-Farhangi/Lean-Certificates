module

public import PCoeff.PackedRays

/-! # A choice of scale at which both contributions decay -/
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


def stepSize (k : ℕ) (D : ℝ) := (D^(k+1))⁻¹
def cost (k : ℕ) := total k + 1 + k*(4^k*3:ℝ)

theorem stepSize_mem (k : ℕ) (hD : 1 < D) :
    stepSize k D ∈ Ioo (0:ℝ) 1 := by
  have hh : 1 < D^(k+1) := one_lt_pow₀ hD (Nat.succ_ne_zero k)
  exact ⟨inv_pos.mpr (zero_lt_one.trans hh),inv_lt_one_of_one_lt₀ hh⟩

theorem cost_pos (k : ℕ) : 0 < cost k := by
  have h := total_nn k
  unfold cost
  positivity

theorem cost_bound (hW : Walk r W r) (hp : Reach r p)
    (hd : Decay r W D ρ) (n : ℕ) :
    volume.real (fringe p r W (3*stepSize k D^n)) ≤ cost k * (max ρ D⁻¹)^n := by
  have hb := (stepSize_mem k hd.growth).1
  have hD := zero_lt_one.trans hd.growth
  have h₁ := pow_le_pow_left₀ hd.ratio.1.le (le_max_left ρ D⁻¹) n
  have h₂ := pow_le_pow_left₀ (inv_pos.mpr hD).le (le_max_right ρ D⁻¹) n
  have he : (D^n)^k * (k*(4^k*(3*stepSize k D^n)):ℝ) = k*(4^k*3:ℝ)*(D⁻¹)^n := by
    rw [stepSize,inv_pow,inv_pow,pow_succ,mul_pow,pow_right_comm D k n]
    field_simp
  refine (fringe_bound hW hp hd n le_rfl (by positivity : 0 < 3*stepSize k D^n)).trans ?_
  rw [he,cost,add_mul,mul_comm (ρ^n)]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (add_nonneg (total_nn _) zero_le_one))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))

end Speed

end PMix.Fixed
