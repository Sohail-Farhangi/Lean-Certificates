module

public import PCoeff.ShiftCorr

/-! # The complementary mass bound for any fixed number of time offsets -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shift
open Finset
variable {T : ℝ → ℝ} {q : ℕ → ℕ} {δ : ℕ → ℝ} {α : ℝ} {A B : Set ℝ} {N : ℕ}

variable (hT : MeasurePreserving T μ μ) (hpm : PM T α)
  (hq : Tendsto q atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
variable (N : ℕ) (ha : 0 ≤ α)
include hT hpm hq hδ ha

theorem bound_depth (n : ℕ) (hA : MeasurableSet A) :
    limsup (mass N T q δ A) atTop ≤
      (1 - α) * μ.real A + (1 / 2 : ℝ) ^ n * α * (N:ℝ) * μ.real A * μ.real A := by
  induction n generalizing A with
  | zero =>
    rw [pow_zero, one_mul, limsup_le_iff
      (mass_below N T q δ A).isCoboundedUnder_le (mass_above N T q δ A)]
    intro b hb
    let e := (b - ((1 - α) * μ.real A + α * (N:ℝ) * μ.real A * μ.real A)) / 3
    have he : 0 < e := by dsimp [e]; linarith
    have hm := target_meas hT.measurable N hA
    have hpm' := hpm.subsequence hq hA hm.compl
    have ho := eventually_lt_of_lt_liminf
      ((sub_lt_self _ he).trans_le hpm')
      (isBoundedUnder_of_eventually_ge (.of_forall fun j ↦ corr_nonneg T A (target T N A)ᶜ (q j)))
    filter_upwards [mass_le_corr hT q N hδ hA he, ho] with j hj hj'
    rw [probReal_compl_eq_one_sub hm] at hj'
    dsimp [e] at hj hj'
    have hb' := mul_le_mul_of_nonneg_left (target_bound hT N hA)
      (mul_nonneg ha (measureReal_nonneg (μ:=μ) (s:=A)))
    linarith only [hb',corr_add_compl hT.measurable hA hm (q j), hj, hj', hb]
  | succ n ih =>
    obtain ⟨C,D,hC,hD,hCD,hu,hc,hd⟩ := bisect A hA
    have h := (limsup_add_le (mass_below N T q δ C) (mass_above N T q δ C)
      (mass_below N T q δ D).isCoboundedUnder_le (mass_above N T q δ D)).trans
      (add_le_add (ih hC) (ih hD))
    rw [← mass_union N hT.measurable q δ hD hCD, hu, hc, hd] at h
    rw [pow_succ]
    linarith only [h]

theorem bound (hA : MeasurableSet A) :
    limsup (mass N T q δ A) atTop ≤ (1 - α) * μ.real A := by
  have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht := ((((hp.mul_const α).mul_const (N:ℝ)).mul_const (μ.real A)).mul_const (μ.real A)).const_add
    ((1 - α) * μ.real A)
  simp only [zero_mul, add_zero] at ht
  exact ge_of_tendsto' ht (fun n ↦ bound_depth hT hpm hq hδ N ha n hA)


end Shift

end PMix.Fixed
