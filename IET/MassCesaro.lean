module

public import IET.MassMoment

/-! # Backward densities and their Cesàro averages -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The first N+1 terms, avoiding an empty initial average. -/
def avg (g : ℕ → X → ℝ) (N : ℕ) (x : X) : ℝ :=
  (∑ n ∈ Finset.range (N + 1), g n x) / ((N : ℝ) + 1)

theorem avg_integrable {g : ℕ → X → ℝ} (hi : ∀ n, Integrable (g n) μ) (N : ℕ) :
    Integrable (avg g N) μ :=
  (integrable_finsetSum _ fun n _ => hi n).div_const _

theorem avg_nonneg {g : ℕ → X → ℝ} (hp : ∀ n, 0 ≤ᵐ[μ] g n) (N : ℕ) :
    0 ≤ᵐ[μ] avg g N := by
  filter_upwards [ae_all_iff.mpr hp] with x hx
  exact div_nonneg (Finset.sum_nonneg fun n _ => hx n) (by positivity)

theorem avg_integral_le {g : ℕ → X → ℝ} (hi : ∀ n, Integrable (g n) μ)
    {d : ℝ} (hu : ∀ n, (∫ x, g n x ∂μ) ≤ d) (N : ℕ) :
    (∫ x, avg g N x ∂μ) ≤ d := by
  unfold avg
  rw [integral_div, integral_finsetSum _ (fun n _ => hi n), div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum (s := Finset.range (N + 1)) (fun n _ => hu n)).trans_eq ?_
  simp [mul_comm]

theorem avg_test_identity {g : ℕ → X → ℝ} {φ : X → ℝ}
    (hi : ∀ n, Integrable (fun x => φ x * g n x) μ) (N : ℕ) :
    (∫ x, φ x * avg g N x ∂μ) =
      (∑ n ∈ Finset.range (N + 1), ∫ x, φ x * g n x ∂μ) / ((N : ℝ) + 1) := by
  unfold avg
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [integral_div, integral_finsetSum _ (fun n _ => hi n)]

theorem avg_linear_bound {g : ℕ → X → ℝ} {φ : X → ℝ}
    (hi : ∀ n, Integrable (fun x => φ x * g n x) μ) {a b c : ℝ}
    (hl : ∀ n, a ≤ b * (∫ x, φ x * g n x ∂μ) + c) (N : ℕ) :
    a ≤ b * (∫ x, φ x * avg g N x ∂μ) + c := by
  rw [avg_test_identity hi, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum (fun n _ => sub_le_iff_le_add.mpr (hl n)))
  simp [mul_comm, sub_mul]

variable [TopologicalSpace X] [BorelSpace X]

/-- The two-test inequality at the level of Cesàro averages. -/
theorem avg_test_bound [IsProbabilityMeasure μ] {f g : ℕ → X → ℝ} {a d : ℝ}
    (ha : 0 < a) (hd : 0 ≤ d) (hf : ∀ n, Integrable (f n) μ) (hg : ∀ n, Integrable (g n) μ)
    (hl : ∀ n, a ≤ ∫ x, f n x ∂μ) (hu : ∀ n, (∫ x, g n x ∂μ) ≤ d)
    (hs : ∀ n, ∀ᵐ x ∂μ, f n x ^ 2 ≤ g n x) (φ : X →ᵇ ℝ) (N : ℕ) :
    a ^ 2 ≤ (d + 1) * (∫ x, φ x ^ 2 * avg g N x ∂μ) +
      (d + 1) ^ 2 * ∫ x, (1 - φ x) ^ 2 ∂μ := by
  apply avg_linear_bound (φ := fun x => φ x ^ 2)
  · intro n
    simpa only [squared_apply] using integrable_test (hg n) (squared φ)
  · exact fun n => test_bound ha hd (hf n) (hg n) (hl n) (hu n) (hs n) φ

end IET.Mass
end
