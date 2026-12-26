module

public import IET.MassCovariance
public import IET.MassFrobenius
public import IET.HierarchyCovariance

/-! # Removing the width gauge

Returning to ungauged coordinates leaves the strip unchanged. The
ordinary trace of the gauged density is the weighted trace of the
ungauged density.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy Filter MeasureTheory
open scoped Matrix ComplexConjugate

variable {ι : Type*}

def scale (v : ι → ℝ) (i j : ι) : ℝ := (Real.sqrt (v i) * Real.sqrt (v j))⁻¹

def ungauge (v : ι → ℝ) (J : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (scale v i j : ℂ) * J i j

theorem scale_cancel {w v : ι → ℝ} {b : ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (hb : 0 < b) (i j p q : ι) :
    scale w i j * Real.sqrt (w i / (b * v p)) * Real.sqrt (w j / (b * v q)) =
      b⁻¹ * scale v p q := by
  rw [Real.sqrt_div (hw i).le, Real.sqrt_div (hw j).le,
    Real.sqrt_mul hb.le, Real.sqrt_mul hb.le]
  have hi := Real.sqrt_pos_of_pos (hw i)
  have hj := Real.sqrt_pos_of_pos (hw j)
  have hp := Real.sqrt_pos_of_pos (hv p)
  have hq := Real.sqrt_pos_of_pos (hv q)
  unfold scale
  field_simp
  exact (Real.sq_sqrt hb.le).symm

variable [Fintype ι]

theorem ungauge_transport (B J : Matrix ι ι ℂ) {w v : ι → ℝ} {b : ℝ}
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (hb : 0 < b) :
    ungauge w (normalized B w v b * J * (normalized B w v b)ᴴ) =
      (b : ℂ)⁻¹ • (B * ungauge v J * Bᴴ) := by
  apply Matrix.ext
  intro i j
  simp only [ungauge, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    conjugate_entry, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  simp only [normalized, Matrix.of_apply, map_mul, Complex.conj_ofReal]
  have h : (scale w i j : ℂ) * Real.sqrt (w i / (b * v p)) *
      Real.sqrt (w j / (b * v q)) = (b : ℂ)⁻¹ * scale v p q := by
    exact_mod_cast scale_cancel hw hv hb i j p q
  linear_combination (B i p * conj (B j q) * J p q) * h

theorem ungauge_trace [DecidableEq ι] (J : Matrix ι ι ℂ) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) : weightedTrace v (ungauge v J) = J.trace := by
  simp only [weightedTrace, widthMatrix, Matrix.trace, Matrix.diag_apply,
    Matrix.diagonal_mul, ungauge, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h : v i * scale v i i = 1 := by
    rw [scale, ← sq, Real.sq_sqrt (hv i).le, mul_inv_cancel₀ (hv i).ne']
  rw [← mul_assoc, ← Complex.ofReal_mul, h, Complex.ofReal_one, one_mul]

variable {Γ : Type*} [AddCommGroup Γ] {m : Measure (Phase Γ)}

omit [Fintype ι] in
theorem ungauge_strip (v : ι → ℝ) (J : Phase Γ → Matrix ι ι ℂ)
    (r : Γ →+ ℝ) (H : ℝ)
    (hs : ∀ t, matrixCoeff m J t ≠ 0 → |r t| ≤ H) :
    ∀ t, matrixCoeff m (fun χ => ungauge v (J χ)) t ≠ 0 → |r t| ≤ H := by
  intro t ht
  apply hs t
  intro hz
  apply ht
  apply Matrix.ext
  intro i j
  have hij : coefficient m (fun χ => J χ i j) t = 0 := congrArg (fun B => B i j) hz
  change (∫ χ, (scale v i j : ℂ) * J χ i j * wave (-t) χ ∂m) = 0
  simp only [mul_assoc, integral_const_mul]
  unfold coefficient at hij
  rw [hij, mul_zero]


omit [Fintype ι] in
theorem ungauge_integrable (v : ι → ℝ) (J : Phase Γ → Matrix ι ι ℂ)
    (hi : ∀ i j, Integrable (fun χ => J χ i j) m) :
    ∀ i j, Integrable (fun χ => ungauge v (J χ) i j) m :=
  fun i j => (hi i j).const_mul _

theorem trace_transport_gauged {Δ : Type*} [AddCommGroup Δ] [DecidableEq ι]
    (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ) (g : ι → Δ) (A : ι → List ι)
    {w v p : ι → ℝ} {b : ℝ} (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hb : 0 < b) (hp : ∀ i, p i = w i / b) (J J' : Matrix ι ι ℂ)
    (hJ : let F := normalized (product π θ χ g A) w v b
          J' = F * J * Fᴴ) :
    (gram π θ χ g A p * ungauge v J).trace = J'.trace := by
  have hcov : ungauge w J' = (b : ℂ)⁻¹ •
      (product π θ χ g A * ungauge v J * (product π θ χ g A)ᴴ) := by
    rw [hJ]
    exact ungauge_transport _ _ hw hv hb
  exact (trace_transport π θ χ g A p w b hp _ _ hcov).trans (ungauge_trace J' hw)

end IET.Mass
end
