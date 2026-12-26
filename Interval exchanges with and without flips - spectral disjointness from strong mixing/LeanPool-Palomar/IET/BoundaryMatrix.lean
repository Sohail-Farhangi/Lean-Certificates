module

public import IET.BoundaryFourier
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Matrix statement of the finite boundary lemma
The backward matrix is an entrywise integrable function, not a polynomial.
All Fourier integrals below are scalar. The pairing is bilinear, without adjoints.
-/

@[expose] public section

noncomputable section

namespace IET.Boundary

open MeasureTheory Finset

variable {Γ Δ M n : Type*} [AddCommGroup Γ] [AddCommGroup Δ]
  [AddCommGroup M] [Module ℂ M] [Fintype n]

/-- Evaluate a full-lattice polynomial on a projected fibre. -/
def laurent (π : Δ →+ Γ) (w : Δ → ℂ) (P : Δ → M) (χ : Phase Γ) : M :=
  ∑ᶠ a, (w a * wave (π a) χ) • P a

theorem expand_eq_apply (π : Δ →+ Γ) (w : Δ → ℂ) (J : Phase Γ → M →ₗ[ℂ] ℂ)
    (P : Δ → M) (hp : (Function.support P).Finite) (χ : Phase Γ) :
    expand π w J P χ = J χ (laurent π w P χ) := by
  have hl : laurent π w P χ = ∑ a ∈ hp.toFinset, (w a * wave (π a) χ) • P a := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    apply hp.mem_toFinset.mpr
    intro hz
    apply hv
    change P v = 0 at hz
    simp [hz]
  rw [hl, expand_as_sum π w J P hp, map_sum]
  apply sum_congr rfl
  intro v _
  rw [map_smul, smul_eq_mul]
  ring

/-- The matrix at a phase acts on forward coefficients via the trace. -/
def traceTest (B : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] ℂ where
  toFun A := (A * B).trace
  map_add' A D := by rw [Matrix.add_mul, Matrix.trace_add]
  map_smul' c A := by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl

theorem traceTest_eq (A B : Matrix n n ℂ) :
    traceTest B A = ∑ i, ∑ k, A i k * B k i := by
  change (A * B).trace = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

variable {μ : Measure (Phase Γ)} {J : Phase Γ → Matrix n n ℂ}

theorem integrable_traceTest (hi : ∀ i k, Integrable (fun χ ↦ J χ i k) μ)
    (A : Matrix n n ℂ) : Integrable (fun χ ↦ traceTest (J χ) A) μ := by
  simp only [traceTest_eq]
  exact integrable_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun k _ ↦ (hi k i).const_mul (A i k)

def matrixCoeff (μ : Measure (Phase Γ)) (J : Phase Γ → Matrix n n ℂ)
    (u : Γ) : Matrix n n ℂ :=
  Matrix.of fun i k ↦ coefficient μ (fun χ ↦ J χ i k) u

theorem coefficient_traceTest (hi : ∀ i k, Integrable (fun χ ↦ J χ i k) μ)
    (u : Γ) (A : Matrix n n ℂ) :
    coefficient μ (fun χ ↦ traceTest (J χ) A) u = traceTest (matrixCoeff μ J u) A := by
  simp only [traceTest_eq, coefficient, matrixCoeff, Matrix.of_apply, sum_mul]
  have hterm (i k : n) : Integrable (fun χ ↦ A i k * J χ k i * wave (-u) χ) μ :=
    integrable_test ((hi k i).const_mul (A i k)) (wave (-u))
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hterm i k)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun k _ ↦ hterm i k)]
  apply sum_congr rfl
  intro k _
  simp only [mul_assoc, integral_const_mul]

/-- The finite boundary proposition for the matrix arrays. Given the cone support of K,
we obtain P and a nonzero q with finite supports on the *full* lattice. For each twist
where the strip bound and delta identity hold, tr(P J) agrees almost everywhere with q. -/
theorem matrix_boundary {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq Γ] [Countable Γ]
    (π : (ι → ℤ) →+ Γ) (r : Γ →+ ℝ) (hr : Function.Injective r)
    (K : (ι → ℤ) → Matrix n n ℂ) (H C : ℝ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hcone : ∀ v, K v ≠ 0 → ∀ i, |(v i : ℝ)| ≤ C * |r (π v)|) :
    ∃ (P : (ι → ℤ) → Matrix n n ℂ) (q : (ι → ℤ) → ℂ),
      (Function.support P).Finite ∧ (Function.support q).Finite ∧ q ≠ 0 ∧
      ∀ (μ : Measure (Phase Γ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
        (w : (ι → ℤ) → ℂ) (J : Phase Γ → Matrix n n ℂ),
        (∀ a b, w (a+b) = w a * w b) →
        (∀ i k, Integrable (fun χ ↦ J χ i k) μ) →
        (∀ t, matrixCoeff μ J t ≠ 0 → |r t| ≤ H) →
        (∀ t, (∑ᶠ v, w v * (K v * matrixCoeff μ J (t - π v)).trace) =
          if t = 0 then 1 else 0) →
        ∀ᵐ χ ∂μ, (laurent π w P χ * J χ).trace = laurent π w q χ := by
  obtain ⟨P, q, hp, hq, hn, hf⟩ := finite_laurent_relation π r hr K H C hH hC hcone
  refine ⟨P, q, hp, hq, hn, ?_⟩
  intro μ _ _ w J hw hi hs hd
  have hs' (t : Γ) (h : traceTest (matrixCoeff μ J t) ≠ 0) : |r t| ≤ H := by
    apply hs
    intro hz
    apply h
    ext A
    rw [hz, traceTest_eq]
    simp
  have he := hf μ w (fun χ ↦ traceTest (J χ)) (fun t ↦ traceTest (matrixCoeff μ J t))
    hw (integrable_traceTest hi) (coefficient_traceTest hi) hs' hd
  filter_upwards [he] with χ hχ
  rw [expand_eq_apply _ _ _ P hp, expand_eq_apply _ _ _ q hq] at hχ
  exact hχ

end IET.Boundary

end
