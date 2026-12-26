module

public import IET.Gains
public import IET.BoundaryMatrix

/-!
# The cone bound for the forward Gram coefficients

The widths divided by the expansion factor are the row weights.
Only the support of each coefficient matters here, so the result holds
even for arbitrary complex weights and for arbitrary word lengths.
-/

@[expose] public section
noncomputable section

namespace IET.Prefix

open IET.Coefficient IET.Boundary AddMonoidAlgebra Filter MeasureTheory
open scoped Topology

variable {ι κ Δ Γ α : Type*} [AddCommGroup Δ] [AddCommGroup Γ] [DecidableEq ι] [Fintype κ]

/-- The Laurent matrix B* W B. The weights may already include the
factor from normalizing the base widths. -/
def forward (g : ι → Δ) (f : κ → List ι) (p : κ → ℂ) : Matrix ι ι (Laurent Δ) :=
  Matrix.of fun i j =>
    ∑ k, p k • (adjointSeries (polynomial g f k i) * polynomial g f k j)

/-- A nonzero forward coefficient comes from two starts in the same parent. -/
theorem forward_witness (g : ι → Δ) (f : κ → List ι) (p : κ → ℂ) (i j : ι) (v : Δ)
    (h : (forward g f p i j).coeff v ≠ 0) :
    ∃ k : κ, ∃ x y : Δ, (i,x) ∈ starts g (f k) 0 ∧ (j,y) ∈ starts g (f k) 0 ∧ y - x = v := by
  simp only [forward, Matrix.of_apply, coeff_sum, Finsupp.finsetSum_apply,
    coeff_smul_apply, smul_eq_mul] at h
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, pair_witness g f k k i j v (right_ne_zero_of_mul hk)⟩

theorem forward_cone (g : ι → α → ℤ) (f : κ → List ι) (p : κ → ℂ) (i j : ι)
    (π : (α → ℤ) →+ Γ) (r : Γ →+ ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ a e, |(g a e : ℝ)| ≤ C * r (π (g a))) (v : α → ℤ)
    (h : (forward g f p i j).coeff v ≠ 0) : ∀ e, |(v e : ℝ)| ≤ C * |r (π v)| := by
  obtain ⟨k, x, y, hx, hy, rfl⟩ := forward_witness g f p i j v h
  exact pair_cone g (r.comp π) C hC hg (f k) 0 (i,x) hx (j,y) hy

variable [Fintype ι] [Fintype α]

/-- The support restriction is uniform in the approximating word family
and holds in every coefficientwise limit. -/
theorem forward_limit_cone (g : ι → α → ℤ) (f : ℕ → κ → List ι) (p : ℕ → κ → ℂ)
    (π : (α → ℤ) →+ Γ) (r : Γ →+ ℝ) (hg : ∀ a, 0 < r (π (g a)))
    (K : (α → ℤ) → Matrix ι ι ℂ)
    (hK : ∀ v i j, Tendsto (fun n => (forward g (f n) (p n) i j).coeff v)
      atTop (𝓝 (K v i j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, K v ≠ 0 → ∀ e, |(v e : ℝ)| ≤ C * |r (π v)| := by
  obtain ⟨C, hC, hbound⟩ := cone_constant g (r.comp π) hg
  refine ⟨C, hC, ?_⟩
  intro v hv
  have hex : ∃ i j, K v i j ≠ 0 := by
    by_contra! hz
    exact hv (Matrix.ext fun i j => hz i j)
  obtain ⟨i, j, hij⟩ := hex
  obtain ⟨n, hn⟩ := ((hK v i j).eventually_ne hij).exists
  exact forward_cone g (f n) (p n) i j π r C hC hbound v hn

/-- Boundary cancellation with no separate cone assumption. The same
Laurent pair works for every twist satisfying the strip and delta identities. -/
theorem matrix_boundary_of_forward [DecidableEq α] [DecidableEq Γ] [Countable Γ]
    (g : ι → α → ℤ) (f : ℕ → κ → List ι) (p : ℕ → κ → ℂ)
    (π : (α → ℤ) →+ Γ) (r : Γ →+ ℝ) (hr : Function.Injective r)
    (hg : ∀ a, 0 < r (π (g a)))
    (K : (α → ℤ) → Matrix ι ι ℂ)
    (hK : ∀ v i j, Tendsto (fun n => (forward g (f n) (p n) i j).coeff v)
      atTop (𝓝 (K v i j)))
    (H : ℝ) (hH : 0 ≤ H) :
    ∃ (P : (α → ℤ) → Matrix ι ι ℂ) (q : (α → ℤ) → ℂ),
      (Function.support P).Finite ∧ (Function.support q).Finite ∧ q ≠ 0 ∧
      ∀ (μ : Measure (Phase Γ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
        (w : (α → ℤ) → ℂ) (J : Phase Γ → Matrix ι ι ℂ),
        (∀ a b, w (a+b) = w a * w b) →
        (∀ i k, Integrable (fun χ => J χ i k) μ) →
        (∀ t, matrixCoeff μ J t ≠ 0 → |r t| ≤ H) →
        (∀ t, (∑ᶠ v, w v * (K v * matrixCoeff μ J (t - π v)).trace) =
          if t = 0 then 1 else 0) →
        ∀ᵐ χ ∂μ, (laurent π w P χ * J χ).trace = laurent π w q χ := by
  obtain ⟨C, hC, hcone⟩ := forward_limit_cone g f p π r hg K hK
  exact matrix_boundary π r hr K H C hH hC hcone

end IET.Prefix

end
