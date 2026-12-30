module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Uniform logarithmic errors -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

open Filter Topology

def logErr (n : ℕ) := (log ((n:ℝ)+1))^2 / n

theorem logErr_nonneg (n : ℕ) : 0 ≤ logErr n := by unfold logErr; positivity

theorem tendsto_succ_real : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem logErr_tendsto : Tendsto logErr atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log ((n:ℝ)+1)^2/((n:ℝ)+1)) atTop (𝓝 0) := by
    have e := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_two] using e.comp tendsto_succ_real
  have h' : Tendsto (fun n : ℕ => (1:ℝ) + 1 / (n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  apply Tendsto.congr' _ (by simpa only [zero_mul] using h.mul h' :
    Tendsto (fun n : ℕ => log ((n:ℝ)+1)^2/((n:ℝ)+1)*(1 + 1/(n:ℝ))) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold logErr
  field_simp

theorem large_n (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 ≤ log ((n:ℝ)+1) ∧
      2*(2/η * log ((n:ℝ)+1)) ≤ n := by
  have h : Tendsto (fun n => 4 / η * logErr n) atTop (𝓝 0) := by
    simpa using logErr_tendsto.const_mul (4 / η)
  filter_upwards [eventually_gt_atTop 0,
      (tendsto_log_atTop.comp tendsto_succ_real).eventually (eventually_ge_atTop 1),
      h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hl hh
  change 1 ≤ log ((n:ℝ)+1) at hl
  refine ⟨hn,hl,?_⟩
  change 4 / η * logErr n < 1 at hh
  unfold logErr at hh
  field_simp at hh ⊢
  nlinarith

theorem pow_decay {η x : ℝ} {k n : ℕ} (hn : 0 < n) (hη : 0 < η)
    (hx : 0 ≤ x) (hx' : x ≤ 1-η) (hk : 2/η * log ((n:ℝ)+1) ≤ k) :
    ((n:ℝ)+1) * x^k ≤ 1/n := by
  have ht : x ≤ exp (-η) := hx'.trans (by linarith [add_one_le_exp (-η)])
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx ht k) (by positivity :
    (0:ℝ) ≤ n+1)).trans ?_
  rw [← exp_nat_mul]
  have e : (k:ℝ) * (-η) ≤ -(2 * log ((n:ℝ)+1)) := by
    field_simp at hk
    linarith
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) (by positivity :
    (0:ℝ) ≤ n+1)).trans ?_
  rw [exp_neg, two_mul, exp_add, exp_log (by positivity)]
  field_simp
  linarith

end Sharp
