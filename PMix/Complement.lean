module

public import PMix.Bisection
public import PMix.CorrAdd
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The complementary limit on the same sequence

Prove the rectangle formula in §1.2 directly. At depth n in a successive
bisection, only a fraction 2⁻ⁿ of the product contribution to a square
is still missing. PM supplies the cross terms between the two halves.
No compactness argument or change of subsequence is needed.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace PMix

variable {T : ℝ → ℝ} {α β : ℝ} {q : ℕ → ℕ} {A B : Set ℝ}

section
variable (hT : Measurable T) (hpm : PM T α) (hq : Tendsto q atTop atTop)
  (hr : ∀ A : Set ℝ, MeasurableSet A → β * μ.real A ≤ lowerCorr T q A A)
include hT hpm hq hr

theorem diagonal_depth (n : ℕ) (hA : MeasurableSet A) :
    β * μ.real A + (1 - (1 / 2 : ℝ) ^ n) * α * μ.real A * μ.real A ≤
      lowerCorr T q A A := by
  induction n generalizing A with
  | zero => simpa using hr A hA
  | succ n ih =>
    obtain ⟨C, D, hC, hD, hCD, hu, hc, hd⟩ := bisect A hA
    have e := lowerCorr_union_left hT q hA hD hCD
    rw [hu] at e
    have c := lowerCorr_union_right hT q hC hD hCD
    have d := lowerCorr_union_right hT q hD hD hCD
    rw [hu] at c d
    have hh := (add_le_add
      ((add_le_add (ih hC) (hpm.subsequence hq hC hD)).trans c)
      ((add_le_add (hpm.subsequence hq hD hC) (ih hD)).trans d)).trans e
    rw [hc, hd] at hh
    rw [pow_succ]
    linarith only [hh]

theorem diagonal_lower (hA : MeasurableSet A) :
    β * μ.real A + α * μ.real A * μ.real A ≤ lowerCorr T q A A := by
  have hp : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht := ((((hp.const_sub 1).mul_const α).mul_const (μ.real A)).mul_const
    (μ.real A)).const_add (β * μ.real A)
  simp only [sub_zero, one_mul] at ht
  exact le_of_tendsto' ht (fun n ↦ diagonal_depth hT hpm hq hr n hA)

/-- Split each test into its intersection with the other and its remainder. -/
theorem rectangle_lower (hA : MeasurableSet A) (hB : MeasurableSet B) :
    β * μ.real (A ∩ B) + α * μ.real A * μ.real B ≤ lowerCorr T q A B := by
  let C := A ∩ B
  have hC : MeasurableSet C := hA.inter hB
  have hCA : C ⊆ A := inter_subset_left
  have hCB : C ⊆ B := inter_subset_right
  have e := lowerCorr_union_left hT q hB (hA.diff hC)
    (show Disjoint C (A \ C) from disjoint_sdiff_right)
  have c := lowerCorr_union_right hT q hC (hB.diff hC)
    (show Disjoint C (B \ C) from disjoint_sdiff_right)
  rw [union_sdiff_cancel hCA] at e
  rw [union_sdiff_cancel hCB] at c
  have hh := (add_le_add
    ((add_le_add (diagonal_lower hT hpm hq hr hC)
      (hpm.subsequence hq hC (hB.diff hC))).trans c)
    (hpm.subsequence hq (hA.diff hC) hB)).trans e
  rw [measureReal_sdiff hCA hC, measureReal_sdiff hCB hC] at hh
  change β * μ.real C + _ ≤ _
  linarith only [hh]

end

/-- Any *given* complementary rigidity sequence has the full rectangle limit. -/
theorem PM.complementLimit (hpm : PM T α) (hT : Measurable T)
    (hq : Tendsto q atTop atTop)
    (hr : ∀ A : Set ℝ, MeasurableSet A → (1 - α) * μ.real A ≤ lowerCorr T q A A) :
    ComplementLimit T α q := by
  intro A B hA hB
  have lo (C : Set ℝ) (hC : MeasurableSet C) (b : ℝ)
      (hb : b < (1 - α) * μ.real (A ∩ C) + α * μ.real A * μ.real C) :
      ∀ᶠ j in atTop, b < corr T A C (q j) :=
    eventually_lt_of_lt_liminf (hb.trans_le (rectangle_lower hT hpm hq hr hA hC))
      (isBoundedUnder_of_eventually_ge (.of_forall fun j ↦ corr_nonneg T A C (q j)))
  refine tendsto_order.2 ⟨lo B hB, ?_⟩
  intro b hb
  have hbound : μ.real A - b <
      (1 - α) * μ.real (A ∩ Bᶜ) + α * μ.real A * μ.real Bᶜ := by
    have hD : μ.real (A ∩ Bᶜ) = μ.real A - μ.real (A ∩ B) :=
      eq_sub_of_add_eq' (measureReal_inter_add_sdiff hB)
    rw [probReal_compl_eq_one_sub hB, hD]
    linarith only [hb]
  filter_upwards [lo Bᶜ hB.compl (μ.real A - b) hbound] with j hj
  linarith only [hj, corr_add_compl hT hA hB (q j)]

theorem PM.pr_iff_complementLimit (hpm : PM T α) (hT : Measurable T) (ha : 0 ≤ α) :
    PR T (1 - α) ↔ ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧ ComplementLimit T α q := by
  constructor
  · rintro ⟨q, hq, hr⟩
    exact ⟨q, hq, hpm.complementLimit hT hq hr⟩
  · rintro ⟨q, hq, h⟩
    exact h.pr hq ha

/-- The product and diagonal lower bounds cannot together exceed total mass. -/
theorem PM.add_pr_le_one (hpm : PM T α) (hT : Measurable T) (hpr : PR T β) :
    α + β ≤ 1 := by
  obtain ⟨q, hq, hr⟩ := hpr
  have h := diagonal_lower (β := β) hT hpm hq hr MeasurableSet.univ
  simpa [lowerCorr, corr, probReal_univ, add_comm] using h

/-- No larger rigidity coefficient occurs, even using a different sequence. -/
theorem PM.bounds_pr (hpm : PM T α) (hT : Measurable T) (hpr : PR T β) :
    β ≤ 1 - α := by
  linarith [hpm.add_pr_le_one hT hpr]

/-- Partial rigidity alone gives the corresponding upper bound on PM. -/
theorem PR.bounds_pm (hpr : PR T (1 - α)) (hT : Measurable T) (hpm : PM T β) :
    β ≤ α := by
  linarith [hpm.add_pr_le_one hT hpr]

end PMix
