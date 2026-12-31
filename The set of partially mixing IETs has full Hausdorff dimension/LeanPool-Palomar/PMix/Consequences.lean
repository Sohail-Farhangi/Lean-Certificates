module

public import PMix.Dynamics
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Correlations along a common sequence and their consequences -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace PMix

instance mu_probability : IsProbabilityMeasure μ := by
  constructor
  simp [μ, Real.volume_Ico]

variable {T : ℝ → ℝ} {α β : ℝ} {q : ℕ → ℕ} {A B : Set ℝ}

theorem corr_nonneg (T : ℝ → ℝ) (A B : Set ℝ) (n : ℕ) :
    0 ≤ corr T A B n := measureReal_nonneg

theorem corr_le (T : ℝ → ℝ) (A B : Set ℝ) (n : ℕ) :
    corr T A B n ≤ μ.real A := measureReal_mono inter_subset_left

/-- A single sequence, independent of the two measurable tests. -/
def ComplementLimit (T : ℝ → ℝ) (α : ℝ) (q : ℕ → ℕ) : Prop :=
  ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
    Tendsto (fun j ↦ corr T A B (q j)) atTop
      (𝓝 ((1 - α) * μ.real (A ∩ B) + α * μ.real A * μ.real B))

theorem ComplementLimit.pr (h : ComplementLimit T α q)
    (hq : Tendsto q atTop atTop) (ha : 0 ≤ α) : PR T (1 - α) := by
  refine ⟨q, hq, ?_⟩
  intro A hA
  rw [(h A A hA hA).liminf_eq, inter_self]
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg ha measureReal_nonneg) measureReal_nonneg)

/-- The PM lower bound still holds along any escaping sequence. -/
theorem PM.subsequence (h : PM T α) (hq : Tendsto q atTop atTop)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    α * μ.real A * μ.real B ≤ liminf (fun j ↦ corr T A B (q j)) atTop := by
  apply (h A B hA hB).trans
  exact hq.liminf_le_liminf_comp (u := corr T A B)
    (isCoboundedUnder_ge_of_le _ (corr_le T A B))
    (isBoundedUnder_of_eventually_ge (.of_forall (corr_nonneg T A B)))

/-- Disjoint positive tests witness the exact upper bound on the PM coefficient. -/
theorem ComplementLimit.bounds_pm (h : ComplementLimit T α q)
    (hq : Tendsto q atTop atTop) (hpm : PM T β)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (hA' : 0 < μ.real A) (hB' : 0 < μ.real B) :
    β ≤ α := by
  have hi := hpm.subsequence hq hA hB
  rw [(h A B hA hB).liminf_eq, disjoint_iff_inter_eq_empty.mp hAB,
    measureReal_empty, mul_zero, zero_add] at hi
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right hi hB') hA'

/-- Positive partial mixing rules out invariant measurable cuts. -/
theorem PM.ergodic (h : PM T α) (ha : 0 < α)
    (hT : MeasurePreserving T μ μ) : Ergodic T μ := by
  apply Ergodic.of_preimage_eq hT
  intro A hA hInv
  have he : corr T Aᶜ A = fun _ ↦ 0 := by
    funext n
    have hAn : T^[n] ⁻¹' A = A :=
      Function.IsFixedPt.preimage_iterate hInv n
    simp [corr, hAn]
  have hi := h Aᶜ A hA.compl hA
  rw [he, liminf_const] at hi
  rw [eventuallyEmptyOrUniv_iff']
  simp only [ae_eq_empty, ae_eq_univ]
  by_contra! hn
  have h₁ : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg
    (((measureReal_ne_zero_iff (measure_ne_top μ A)).mpr hn.1).symm)
  have h₂ : 0 < μ.real Aᶜ := lt_of_le_of_ne measureReal_nonneg
    (((measureReal_ne_zero_iff (measure_ne_top μ Aᶜ)).mpr hn.2).symm)
  exact (mul_pos (mul_pos ha h₂) h₁).not_ge hi

end PMix
