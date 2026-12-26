module

public import IET.MassPSD

/-! # Nonzero positive covariant density from first and second moments -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology Matrix ComplexOrder

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
  {μ : Measure X} {F : ℕ → X → Matrix ι ι ℂ} {A J : X → Matrix ι ι ℂ}

/-- Covariance of the density at every time, on one conull set. -/
theorem iterate_covariance {T : X → X} (hT : MeasurePreserving T μ μ)
    (h0 : ∀ᵐ x ∂μ, F 0 x = 1)
    (hF : ∀ n, ∀ᵐ x ∂μ, F (n + 1) x = A (T^[n] x) * F n x)
    (hJ : ∀ᵐ x ∂μ, J (T x) = A x * J x * (A x)ᴴ) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, J (T^[n] x) = F n x * J x * (F n x)ᴴ := by
  apply ae_all_iff.mpr
  intro n
  induction n with
  | zero =>
    filter_upwards [h0] with x hx
    simp [hx]
  | succ n ih =>
    filter_upwards [ih, hF n, (hT.iterate n).quasiMeasurePreserving.ae hJ] with x hx hy hz
    rw [Function.iterate_succ_apply', hz, hx, hy, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem nonzero_of_trace (hJ : 0 < ∫ x, (J x).trace.re ∂μ) :
    0 < μ {x | J x ≠ 0} := by
  refine lt_of_le_of_ne bot_le fun hz => ?_
  have he : ∀ᵐ x ∂μ, J x = 0 := ae_iff.mpr hz.symm
  have hi : (∫ x, (J x).trace.re ∂μ) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [he] with x hx
    simp [hx]
  exact hJ.ne' hi

variable [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]
  [CompactSpace X] [IsProbabilityMeasure μ] {T : X ≃ₜ X}

/-- A nonzero positive matrix density with covariance under every
iterate, using only first and second moments and a continuous cocycle
on a compact metrizable skew product. -/
theorem covariant_density (hT : MeasurePreserving T μ μ)
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (h0 : ∀ᵐ x ∂μ, F 0 x = 1)
    (hF : ∀ n, ∀ᵐ x ∂μ, F (n + 1) x = A (T^[n] x) * F n x)
    (hm : ∀ n i j, Measurable (fun x => F n x i j))
    (hi : ∀ n, Integrable (fun x => frob (F n x)) μ)
    (hs : ∀ n, Integrable (fun x => frob (F n x) ^ 2) μ)
    {a d : ℝ} (ha : 0 < a) (hl : ∀ n, a ≤ ∫ x, frob (F n x) ∂μ)
    (hb : ∀ n, (∫ x, frob (F n x) ^ 2 ∂μ) ≤ d) :
    ∃ J : X → Matrix ι ι ℂ, MatrixAC μ (Ultrafilter.of (atTop : Filter ℕ)) (backward T F) J ∧
      (∀ i j, Integrable (fun x => J x i j) μ) ∧
      0 < μ {x | J x ≠ 0} ∧
      (∀ᵐ x ∂μ, (J x).PosSemidef) ∧
      ∀ᵐ x ∂μ, ∀ n : ℕ, J (T^[n] x) = F n x * J x * (F n x)ᴴ := by
  obtain ⟨J, hJ, hj, ht, hc⟩ :=
    backward_matrix_limit (Ultrafilter.of_le atTop) hT hA hF hm hi hs ha hl hb
  exact ⟨J, hJ, hj, nonzero_of_trace ht, hJ.backward_positive, iterate_covariance hT h0 hF hc⟩

end IET.Mass
end
