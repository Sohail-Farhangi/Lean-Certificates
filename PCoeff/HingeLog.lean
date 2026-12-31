module

public import PCoeff.HingeDyad
public import PCoeff.BulkScale

/-! # Basic cutoff estimates in logarithmic units -/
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
def size (u : ℝ) := log (1/u)
def offset (u : ℝ) := size u / 4
def cut (k : ℕ) (σ u : ℝ) := (4*k/σ)*offset u

theorem size_top : Tendsto size (𝓝[>] 0) atTop := by
  refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun u ↦ ?_
  simp [size]

theorem cost_small : Tendsto (fun u ↦ exp (offset u) * √u) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun u ↦ size u / 4) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using size_top.atTop_mul_const (by norm_num : (0:ℝ) < (4:ℝ)⁻¹)
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).congr' ?_
  filter_upwards [unit_small] with u hu
  rw [← exp_log (sqrt_pos_of_pos hu.1),← exp_add,log_sqrt hu.1.le]
  simp only [Function.comp_apply,offset,size,one_div,log_inv]
  congr 1
  ring

theorem offset_top : Tendsto offset (𝓝[>] 0) atTop := by
  unfold offset
  simpa only [div_eq_mul_inv] using size_top.atTop_mul_const
    (by norm_num : (0:ℝ) < (4:ℝ)⁻¹)

theorem cut_rate {σ : ℝ} (hσ : 0 < σ) (hu : 0 < u) (k : ℕ) :
    exp (-(σ * cut k σ u)) = u^k := by
  rw [cut,offset,size,one_div,log_inv,show -(σ * (4*k/σ * (-log u/4))) = k * log u by
    field_simp,← log_pow,exp_log (by positivity)]

theorem count_lower :
    ∀ᶠ u in 𝓝[>] (0:ℝ), size u / (4 * log 2) ≤ (count u:ℝ) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [size_top.eventually (eventually_ge_atTop (4*log 2))] with u hu
  have h : size u / 2 / log 2 < (count u:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hl] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

end Hinge

end Prism
end PMix.Fixed
