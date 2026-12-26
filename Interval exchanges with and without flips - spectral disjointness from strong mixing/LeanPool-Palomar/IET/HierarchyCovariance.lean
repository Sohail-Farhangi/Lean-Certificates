module

public import IET.HierarchyReturns

/-!
# Numerical covariance and the weighted trace

This is the passage from the matrix covariance (in ungauged
coordinates) to the scalar identity used in the marked return argument.
-/

@[expose] public section
noncomputable section

namespace IET.Hierarchy

open IET.Boundary IET.Prefix MeasureTheory
open scoped Matrix ComplexConjugate

variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ] [Fintype ι] [DecidableEq ι]

/-- Numerical prefix product with twist and time variables separated. -/
def product (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) (g : ι → Δ)
    (A : ι → List ι) : Matrix ι ι ℂ :=
  matrix g (fun v => phase π θ χ (.ofAdd v)) A

def widthMatrix (p : ι → ℝ) : Matrix ι ι ℂ := Matrix.diagonal fun i => (p i : ℂ)

def weightedTrace (p : ι → ℝ) (J : Matrix ι ι ℂ) : ℂ := (widthMatrix p * J).trace

theorem gram_eq (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) (g : ι → Δ)
    (A : ι → List ι) (p : ι → ℝ) :
    gram π θ χ g A p = (product π θ χ g A)ᴴ * widthMatrix p * product π θ χ g A := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [widthMatrix, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  change (p k : ℂ) * (conj (product π θ χ g A k i) * product π θ χ g A k j) =
    conj (product π θ χ g A k i) * p k * product π θ χ g A k j
  ring

/-- The actual parent widths p are the normalized target widths q
divided by the time expansion b. -/
theorem trace_transport (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) (g : ι → Δ)
    (A : ι → List ι) (p q : ι → ℝ) (b : ℝ) (hp : ∀ i, p i = q i / b)
    (J J' : Matrix ι ι ℂ)
    (hJ : J' = (b : ℂ)⁻¹ • (product π θ χ g A * J * (product π θ χ g A)ᴴ)) :
    (gram π θ χ g A p * J).trace = weightedTrace q J' := by
  have hw : widthMatrix p = (b : ℂ)⁻¹ • widthMatrix q := by
    unfold widthMatrix
    rw [← Matrix.diagonal_smul]
    congr 1
    ext i
    simp [hp, div_eq_inv_mul]
  rw [gram_eq, hw, weightedTrace, hJ, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (product π θ χ g A)ᴴ]
  simp only [Matrix.mul_assoc]

/-- The exact a.e. covariance hypothesis of 'Marked', derived from
matrix transport of the density and the time-width relation. -/
theorem trace_transport_ae {ν : Measure (Phase Γ)}
    (π : Δ →+ Γ) (θ : Phase Δ) (g : ι → Δ) (A : ι → List ι)
    (p q : ι → ℝ) (b : ℝ) (hp : ∀ i, p i = q i / b)
    (D : Γ ≃+ Γ) (ψ : Phase Γ) (J J' : Phase Γ → Matrix ι ι ℂ)
    (hJ : ∀ᵐ χ ∂ν, J' (phaseMap D ψ χ) =
      (b : ℂ)⁻¹ • (product π θ χ g A * J χ * (product π θ χ g A)ᴴ)) :
    ∀ᵐ χ ∂ν, (gram π θ χ g A p * J χ).trace =
      weightedTrace q (J' (phaseMap D ψ χ)) := by
  filter_upwards [hJ] with χ h
  exact trace_transport π θ χ g A p q b hp _ _ h

end IET.Hierarchy

end
