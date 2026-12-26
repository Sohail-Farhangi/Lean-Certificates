module

public import IET.MassAC

/-! # Shifting the terminal index in a weak Cesàro limit -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {X : Type*}

/-- The complex counterpart to avg. -/
def cAvg (g : ℕ → X → ℂ) (N : ℕ) (x : X) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), g n x) / ((N + 1 : ℕ) : ℂ)

theorem cAvg_norm (g : ℕ → X → ℂ) (N : ℕ) (x : X) :
    ‖cAvg g N x‖ ≤ avg (fun n t => ‖g n t‖) N x := by
  unfold cAvg avg
  rw [norm_div, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

variable [MeasurableSpace X] {μ : Measure X} {g : ℕ → X → ℂ}

theorem cAvg_integrable (hi : ∀ n, Integrable (g n) μ) (N : ℕ) :
    Integrable (cAvg g N) μ :=
  (integrable_finsetSum _ fun n _ => hi n).div_const _

theorem cAvg_integral_le (hi : ∀ n, Integrable (g n) μ)
    {d : ℝ} (hu : ∀ n, (∫ x, ‖g n x‖ ∂μ) ≤ d) (N : ℕ) :
    (∫ x, ‖cAvg g N x‖ ∂μ) ≤ d :=
  (integral_mono (cAvg_integrable hi N).norm (avg_integrable (fun n => (hi n).norm) N)
    (cAvg_norm g N)).trans (avg_integral_le (fun n => (hi n).norm) hu N)

theorem cAvg_test_identity {φ : X → ℂ}
    (hi : ∀ n, Integrable (fun x => φ x * g n x) μ) (N : ℕ) :
    (∫ x, φ x * cAvg g N x ∂μ) =
      (∑ n ∈ Finset.range (N + 1), ∫ x, φ x * g n x ∂μ) / ((N + 1 : ℕ) : ℂ) := by
  unfold cAvg
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [integral_div, integral_finsetSum _ (fun n _ => hi n)]

/-- Endpoint terms are negligible even when the summands are only
bounded after testing. -/
theorem shift_sum {z : ℕ → ℂ} {C : ℝ} (hb : ∀ n, ‖z n‖ ≤ C) :
    Tendsto (fun N => (∑ n ∈ Finset.range (N + 1), z (n + 1)) / ((N + 1 : ℕ) : ℂ)
      - (∑ n ∈ Finset.range (N + 1), z n) / ((N + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => (C + C) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero_norm (fun N => ?_) h
  have he := Finset.sum_range_succ' z (N + 1)
  rw [Finset.sum_range_succ] at he
  rw [← sub_div, show (∑ n ∈ Finset.range (N + 1), z (n + 1)) -
      (∑ n ∈ Finset.range (N + 1), z n) = z (N + 1) - z 0 by
        rw [sub_eq_sub_iff_add_eq_add]
        exact he.symm.trans (add_comm _ _), norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hb _) (hb _)))
    (by positivity)

variable [TopologicalSpace X] [BorelSpace X] {l : Filter ℕ} {j : X → ℂ}

theorem AC.shift (hc : AC μ l (cAvg g) j) (hl : l ≤ atTop)
    (hi : ∀ n, Integrable (g n) μ) {C : ℝ} (hb : ∀ n, (∫ x, ‖g n x‖ ∂μ) ≤ C) :
    AC μ l (cAvg (fun n => g (n + 1))) j := by
  obtain ⟨ρ, hr, hs, ht⟩ := hc.control
  refine ⟨cAvg_integrable (fun n => hi (n + 1)), hc.density, ρ, hr, hs, fun φ => ?_⟩
  obtain ⟨z, hz, hz'⟩ := ht φ
  let w (n : ℕ) := ∫ x, φ x * g n x ∂μ
  have hw (n : ℕ) : ‖w n‖ ≤ ‖φ‖ * C := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg φ))
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le ((hi n).norm.const_mul ‖φ‖)
    refine .of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm x) (norm_nonneg _)
  refine ⟨z, ?_, hz'⟩
  simp_rw [cAvg_test_identity (fun n => integrable_mul_test (hi n) φ)] at hz
  simp_rw [cAvg_test_identity (fun n => integrable_mul_test (hi (n + 1)) φ)]
  simpa only [w, sub_add_cancel, zero_add] using ((shift_sum hw).mono_left hl).add hz

end IET.Mass
end
