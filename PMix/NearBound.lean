module

public import PMix.Near
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The product part limits near returns

A PM bound acts on *every* source test, so even an extremizing sequence of
near returns can asymptotically use at most the complementary proportion
of each test. This replaces the compact graph limit in the last step of §15.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace PMix

variable {T : ℝ → ℝ} {q : ℕ → ℕ} {δ : ℕ → ℝ} {α : ℝ} {A : Set ℝ}
variable (hT : MeasurePreserving T μ μ) (hpm : PM T α)
  (hq : Tendsto q atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
include hT hpm hq hδ

theorem near_bound_depth (n : ℕ) (hA : MeasurableSet A) :
    limsup (nearMass T q δ A) atTop ≤
      (1 - α) * μ.real A + (1 / 2 : ℝ) ^ n * α * μ.real A * μ.real A := by
  induction n generalizing A with
  | zero =>
    rw [pow_zero, one_mul, limsup_le_iff
      (nearMass_below T q δ A).isCoboundedUnder_le (nearMass_above T q δ A)]
    intro b hb
    let e := (b - ((1 - α) * μ.real A + α * μ.real A * μ.real A)) / 3
    have he : 0 < e := by dsimp [e]; linarith
    have hpm' := hpm.subsequence hq hA hA.compl
    have ho := eventually_lt_of_lt_liminf
      ((sub_lt_self _ he).trans_le hpm')
      (isBoundedUnder_of_eventually_ge (.of_forall fun j ↦ corr_nonneg T A Aᶜ (q j)))
    filter_upwards [nearMass_le_corr hT q hδ hA he, ho] with j hj hj'
    rw [probReal_compl_eq_one_sub hA] at hj'
    dsimp [e] at hj hj'
    linarith only [corr_add_compl hT.measurable hA hA (q j), hj, hj', hb]
  | succ n ih =>
    obtain ⟨C,D,hC,hD,hCD,hu,hc,hd⟩ := bisect A hA
    have h := (limsup_add_le (nearMass_below T q δ C) (nearMass_above T q δ C)
      (nearMass_below T q δ D).isCoboundedUnder_le (nearMass_above T q δ D)).trans
      (add_le_add (ih hC) (ih hD))
    rw [← nearMass_union hT.measurable q δ hD hCD, hu, hc, hd] at h
    rw [pow_succ]
    linarith only [h]

theorem PM.near_bound (hA : MeasurableSet A) :
    limsup (nearMass T q δ A) atTop ≤ (1 - α) * μ.real A := by
  have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht := (((hp.mul_const α).mul_const (μ.real A)).mul_const (μ.real A)).const_add
    ((1 - α) * μ.real A)
  simp only [zero_mul, add_zero] at ht
  exact ge_of_tendsto' ht (fun n ↦ near_bound_depth hT hpm hq hδ n hA)

/-- Saturating the *total* diagonal bound gives partial rigidity along that
same sequence, simultaneously on all measurable tests. -/
theorem PM.pr_bound_of_near (hnear : 1 - α ≤ liminf (nearMass T q δ univ) atTop)
    (hA : MeasurableSet A) :
    (1 - α) * μ.real A ≤ liminf (fun j ↦ corr T A A (q j)) atTop := by
  refine (le_liminf_iff
    (isCoboundedUnder_ge_of_le _ fun j ↦ corr_le T A A (q j))
    (isBoundedUnder_of_eventually_ge (.of_forall fun j ↦ corr_nonneg T A A (q j)))).mpr ?_
  intro b hb
  let e := ((1 - α) * μ.real A - b) / 4
  have he : 0 < e := by dsimp [e]; linarith
  have hn := eventually_lt_of_lt_liminf ((sub_lt_self _ he).trans_le hnear)
    (nearMass_below T q δ univ)
  have hu := eventually_lt_of_limsup_lt
    ((hpm.near_bound hT hq hδ hA.compl).trans_lt (lt_add_of_pos_right _ he))
    (nearMass_above T q δ Aᶜ)
  have hs := nearMass_union hT.measurable q δ hA.compl
    (show Disjoint A Aᶜ from disjoint_compl_right)
  rw [union_compl_self] at hs
  filter_upwards [hn, hu, nearMass_le_corr hT q hδ hA he] with j hn' hu' hc
  rw [hs, Pi.add_apply] at hn'
  rw [probReal_compl_eq_one_sub hA] at hu'
  dsimp [e] at hn' hu' hc
  linarith only [hn', hu', hc, hb]

theorem PM.pr_of_near (hnear : 1 - α ≤ liminf (nearMass T q δ univ) atTop) :
    PR T (1 - α) :=
  ⟨q, hq, fun _ hA ↦ hpm.pr_bound_of_near hT hq hδ hnear hA⟩

end PMix
