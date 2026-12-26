module
public import IET.Returning


/-! # The finite sum in the convolution limit -/

@[expose] public section
open MeasureTheory Filter
open scoped Topology

namespace IET.Boundary

variable {ι Γ d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [AddCommGroup Γ]

theorem cut_trace (π : (ι → ℤ) →+ Γ) (r : Γ →+ ℝ)
    (K : (ι → ℤ) → Matrix d d ℂ) (j : Γ → Matrix d d ℂ) {C H : ℝ} (hc : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|)
    (hstrip : ∀ t, j t ≠ 0 → |r t| ≤ H)
    (w : (ι → ℤ) → ℂ) (u : Γ) {N : ℕ} (hN : C * (|r u| + H) ≤ N) :
    (∑ᶠ v, w v * (K v * j (u - π v)).trace) =
      ∑ v ∈ box ι N, w v * (K v * j (u - π v)).trace := by
  apply finsum_eq_sum_of_support_subset
  intro v hv
  have hk : K v ≠ 0 := fun h => hv (by simp [h])
  have hj : j (u - π v) ≠ 0 := fun h => hv (by simp [h])
  have hr : |r (π v)| ≤ |r u| + H := by
    calc
      _ = |r u - r (u - π v)| := by rw [map_sub, sub_sub_cancel]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add le_rfl (hstrip _ hj))
  exact (mem_box v N).mpr fun i => (hcone v hk i).trans
    ((mul_le_mul_of_nonneg_left hr hc).trans hN)

theorem trace_convolution_limit (π : (ι → ℤ) →+ Γ) (r : Γ →+ ℝ)
    (K : (ι → ℤ) → Matrix d d ℂ) (L : ℕ → (ι → ℤ) → Matrix d d ℂ)
    (j : Γ → Matrix d d ℂ) {C H : ℝ} (hc : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|)
    (hcones : ∀ n v, L n v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|)
    (hstrip : ∀ t, j t ≠ 0 → |r t| ≤ H)
    (hlim : ∀ v i k, Tendsto (fun n => L n v i k) atTop (𝓝 (K v i k)))
    (w : (ι → ℤ) → ℂ) (u : Γ) :
    Tendsto (fun n => ∑ᶠ v, w v * (L n v * j (u - π v)).trace)
      atTop (𝓝 (∑ᶠ v, w v * (K v * j (u - π v)).trace)) := by
  obtain ⟨N, hn⟩ := exists_nat_ge (C * (|r u| + H))
  simp_rw [cut_trace π r K j hc hcone hstrip w u hn,
    fun n => cut_trace π r (L n) j hc (hcones n) hstrip w u hn]
  apply tendsto_finsetSum
  intro v _
  apply Tendsto.const_mul
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => (hlim v i k).mul_const _

/-- Data along a sequence of marked returns. The functions F are the terminal
trace densities, f is the initial one. The last equation identifies the
same approximating coefficient in source and target coordinates. -/
structure ReturnData (π : (ι → ℤ) →+ Γ) (r : Γ →+ ℝ)
    (K : (ι → ℤ) → Matrix d d ℂ) (j : Γ → Matrix d d ℂ)
    (C : ℝ) (w : (ι → ℤ) → ℂ) (μ : Measure (Phase Γ)) where
  L : ℕ → (ι → ℤ) → Matrix d d ℂ
  cone : ∀ n v, L n v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|
  limit : ∀ v i k, Tendsto (fun n => L n v i k) atTop (𝓝 (K v i k))
  t : ℕ → Γ →+ ℝ
  marked : ∀ v, Tendsto (fun n => t n v) atTop (𝓝 (r v))
  u : Γ → ℕ → Γ
  nonzero : ∀ v, v ≠ 0 → ∀ n, u v n ≠ 0
  zero : ∀ n, u 0 n = 0
  shrink : ∀ v, Tendsto (fun n => t n (u v n)) atTop (𝓝 0)
  phase : Γ → ℕ → ℂ
  unit : ∀ v n, ‖phase v n‖ = 1
  trivial : ∀ n, phase 0 n = 1
  f : Phase Γ → ℂ
  F : ℕ → Phase Γ → ℂ
  integ : Integrable f μ
  integrable : ∀ n, Integrable (F n) μ
  mass : coefficient μ f 0 = 1
  returns : Tendsto (fun n => ∫ χ, ‖F n χ - f χ‖ ∂μ) atTop (𝓝 0)
  transport : ∀ v n, (∑ᶠ a, w a * (L n a * j (v - π a)).trace) =
    phase v n * coefficient μ (F n) (u v n)

/-- Pointwise convolution identity, with all sums proven to reduce to a fixed
finite box by the cone and strip estimates. -/
theorem ReturnData.delta [DecidableEq Γ] [Countable Γ]
    {π : (ι → ℤ) →+ Γ} {r : Γ →+ ℝ} {K : (ι → ℤ) → Matrix d d ℂ}
    {j : Γ → Matrix d d ℂ} {C H : ℝ} {w : (ι → ℤ) → ℂ} {μ : Measure (Phase Γ)}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (D : ReturnData π r K j C w μ)
    (hr : Function.Injective r) (hc : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|)
    (hstrip : ∀ t, j t ≠ 0 → |r t| ≤ H) (v : Γ) :
    (∑ᶠ a, w a * (K a * j (v - π a)).trace) = if v = 0 then 1 else 0 := by
  have h := trace_convolution_limit π r K D.L j hc hcone D.cone hstrip D.limit w v
  simp_rw [D.transport] at h
  apply tendsto_nhds_unique h
  by_cases hv : v = 0
  · subst v
    simp only [D.trivial, one_mul, D.zero, ite_true]
    rw [← D.mass]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
      coefficient_variation (D.integrable n) D.integ 0) D.returns
  · rw [ite_eq_right hv]
    exact returning_coefficient hr D.integ D.integrable D.returns
      (escape hr D.marked (D.nonzero v hv) (D.shrink v)) (D.unit v)

/-- The §5 identity now requires only the §4 approximants and marked returns;
the limit convolution identity is a *conclusion*, not an input. -/
theorem matrix_boundary_of_returns [DecidableEq Γ] [Countable Γ]
    (π : (ι → ℤ) →+ Γ) (r : Γ →+ ℝ) (hr : Function.Injective r)
    (K : (ι → ℤ) → Matrix d d ℂ) (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|) :
    ∃ (P : (ι → ℤ) → Matrix d d ℂ) (q : (ι → ℤ) → ℂ),
      (Function.support P).Finite ∧ (Function.support q).Finite ∧ q ≠ 0 ∧
      ∀ (μ : Measure (Phase Γ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
        (w : (ι → ℤ) → ℂ) (J : Phase Γ → Matrix d d ℂ),
        (∀ a b, w (a+b) = w a * w b) →
        (∀ i k, Integrable (fun χ => J χ i k) μ) →
        (∀ t, matrixCoeff μ J t ≠ 0 → |r t| ≤ H) →
        ReturnData π r K (matrixCoeff μ J) C w μ →
        ∀ᵐ χ ∂μ, (laurent π w P χ * J χ).trace = laurent π w q χ := by
  obtain ⟨P, q, hP, hq, hn, h⟩ := matrix_boundary π r hr K H C hH hC hcone
  refine ⟨P, q, hP, hq, hn, ?_⟩
  intro μ _ _ w J hw hj hs D
  exact h μ w J hw hj hs (D.delta hr hC hcone hs)

end IET.Boundary
