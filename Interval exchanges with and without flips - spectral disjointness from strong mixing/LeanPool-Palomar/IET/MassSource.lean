module

public import IET.MassFrobenius
public import IET.HierarchyCovariance
public import IET.HierarchyPast

/-! # Fourier strip of the actual normalized backward matrices -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Prefix IET.Hierarchy IET.Coefficient MeasureTheory AddMonoidAlgebra
open scoped Topology Matrix ComplexConjugate

variable {Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ]
  {m : Measure (Phase Γ)} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]

theorem coefficient_evaluate (π : Δ →+ Γ) (θ : Phase Δ) (P : Laurent Δ)
    (r : Γ →+ ℝ) (hr : Function.Injective r) (t : Γ) :
    coefficient m (fun χ => evaluate π θ χ P) t =
      (pushSeries π (twist θ) P).coeff t := by
  classical
  have he (χ : Phase Γ) :
      evaluate π θ χ P * wave (-t) χ =
      ∑ v ∈ P.coeff.support, (twist θ v * P.coeff v) * wave (π v - t) χ := by
    rw [evaluate, AddMonoidAlgebra.lift_apply', Finsupp.sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    change (P.coeff v * (twist θ v * wave (π v) χ)) * wave (-t) χ = _
    rw [sub_eq_add_neg, wave_add]
    ring
  unfold coefficient
  simp_rw [he]
  rw [integral_finsetSum]
  · simp only [pushSeries, coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro v _
    rw [integral_const_mul]
    by_cases h : π v = t
    · simp [h, wave_zero]
    · rw [integral_wave r hr _ (sub_ne_zero.mpr h)]
      simp [h]
  · intro v _
    exact ((wave (π v - t)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _

variable [Fintype ι] [DecidableEq ι]

def backwardWeights (w v : ι → ℝ) (b : ℝ) (k l i : ι) : ℂ :=
  ((Real.sqrt (w k / (b * v i))) : ℂ) * ((Real.sqrt (w l / (b * v i))) : ℂ)

theorem evaluate_backward (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ)
    (g : ι → Δ) (A : ι → List ι) (w v : ι → ℝ) (b : ℝ) (k l : ι) :
    let B := normalized (product π θ χ g A) w v b
    (B * Bᴴ) k l =
      evaluate π θ χ (Prefix.backward g A (backwardWeights w v b) k l) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Prefix.backward, Matrix.of_apply,
    map_sum, map_smul, smul_eq_mul, map_mul, evaluate_adjoint, evaluate_polynomial]
  apply Finset.sum_congr rfl
  intro i _
  simp only [normalized, Matrix.of_apply, product, backwardWeights, star_mul',
    Complex.star_def, Complex.conj_ofReal]
  ring

/-- Strip bound for a terminal matrix obtained by evaluating a normalized
prefix product in the terminal lattice. The original twist need not be
a function of the terminal phase. -/
theorem normalized_strip (π : Δ →+ Γ) (θ : Phase Δ)
    (g : ι → Δ) (A : ι → List ι) (w v : ι → ℝ) (b : ℝ)
    (R : Δ →+ ℝ) (r : Γ →+ ℝ) (hr : Function.Injective r)
    {H : ℝ} (hb : 0 < b) (hg : ∀ i, 0 < R (g i))
    (hclock : ∀ x, R x = b * r (π x)) (hroof : ∀ k, R (gain g (A k)) ≤ b * H)
    (t : Γ)
    (ht : matrixCoeff m (fun χ =>
      let B := normalized (product π θ χ g A) w v b
      B * Bᴴ) t ≠ 0) : |r t| ≤ H := by
  by_contra h
  apply ht
  apply Matrix.ext
  intro k l
  simp only [matrixCoeff, Matrix.of_apply, evaluate_backward π θ _ g A w v b k l,
    Matrix.zero_apply]
  rw [coefficient_evaluate π θ _ r hr]
  by_contra hn
  exact h (backward_strip g A (backwardWeights w v b) π (twist θ) R r b H
    hb hg hclock hroof k l t hn)

end IET.Mass
end
