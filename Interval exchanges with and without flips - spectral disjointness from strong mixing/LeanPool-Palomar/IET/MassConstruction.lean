module

public import IET.MassFrobenius
public import IET.MassCovariance

/-! # Construction of a nonzero covariant matrix density

On a compact metrizable model of the skew product, measure preservation
and continuity of the one-step multiplier suffice. The density is the
absolutely continuous component of the simultaneous Cesàro limits, and
its trace integral is strictly positive.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction Matrix ComplexConjugate

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] [TopologicalSpace X]
  [BorelSpace X] {μ : Measure X} {T : X ≃ₜ X}
  {F : ℕ → X → Matrix ι ι ℂ} {A : X → Matrix ι ι ℂ}

/-- Output Gram matrix of the product started n steps in the past. -/
def backward (T : X ≃ₜ X) (F : ℕ → X → Matrix ι ι ℂ) (n : ℕ) (x : X) :
    Matrix ι ι ℂ := F n (T.symm^[n] x) * (F n (T.symm^[n] x))ᴴ

theorem backward_step (hT : MeasurePreserving T μ μ)
    (hF : ∀ n, ∀ᵐ x ∂μ, F (n + 1) x = A (T^[n] x) * F n x) (n : ℕ) :
    ∀ᵐ x ∂μ, backward T F (n + 1) (T x) = A x * backward T F n x * (A x)ᴴ := by
  have hT' : MeasurePreserving T.symm μ μ := MeasurePreserving.symm T.toMeasurableEquiv hT
  have hi : Function.LeftInverse T T.symm := T.apply_symm_apply
  filter_upwards [(hT'.iterate n).quasiMeasurePreserving.ae (hF n)] with x hx
  unfold backward
  rw [Function.iterate_succ_apply, T.symm_apply_apply, hx, hi.iterate n x,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable [TopologicalSpace.MetrizableSpace X] [CompactSpace X] [IsProbabilityMeasure μ]

/-- All entries use the same refining ultrafilter. In particular the
trace cannot lose its absolute-continuous mass through inconsistent
subsequence selections. -/
theorem backward_matrix_limit {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (hT : MeasurePreserving T μ μ) (hA : ∀ i j, Continuous (fun x => A x i j))
    (hF : ∀ n, ∀ᵐ x ∂μ, F (n + 1) x = A (T^[n] x) * F n x)
    (hm : ∀ n i j, Measurable (fun x => F n x i j))
    (hi : ∀ n, Integrable (fun x => frob (F n x)) μ)
    (hs : ∀ n, Integrable (fun x => frob (F n x) ^ 2) μ)
    {a d : ℝ} (ha : 0 < a) (hl : ∀ n, a ≤ ∫ x, frob (F n x) ∂μ)
    (hb : ∀ n, (∫ x, frob (F n x) ^ 2 ∂μ) ≤ d) :
    ∃ J : X → Matrix ι ι ℂ, MatrixAC μ u (backward T F) J ∧
      (∀ i j, Integrable (fun x => J x i j) μ) ∧
      0 < (∫ x, (J x).trace.re ∂μ) ∧
      ∀ᵐ x ∂μ, J (T x) = A x * J x * (A x)ᴴ := by
  have hT' : MeasurePreserving T.symm μ μ := MeasurePreserving.symm T.toMeasurableEquiv hT
  let P (n : ℕ) (x : X) := F n (T.symm^[n] x)
  let f (n : ℕ) (x : X) := frob (P n x)
  let g (n : ℕ) (x : X) := f n x ^ 2
  have hf (n : ℕ) : Integrable (f n) μ := (hT'.iterate n).integrable_comp_of_integrable (hi n)
  have hg (n : ℕ) : Integrable (g n) μ := (hT'.iterate n).integrable_comp_of_integrable (hs n)
  have h₁ (n : ℕ) : a ≤ ∫ x, f n x ∂μ :=
    (hl n).trans_eq (preserving_integral (hT'.iterate n) (hi n)).symm
  have h₂ (n : ℕ) : (∫ x, g n x ∂μ) ≤ d :=
    (preserving_integral (hT'.iterate n) (hs n)).trans_le (hb n)
  have hD (i j : ι) (n : ℕ) : Integrable (fun x => backward T F n x i j) μ :=
    (hT'.iterate n).integrable_comp_of_integrable (gram_integrable (hm n) (hs n) i j)
  have hD' (i j : ι) (n : ℕ) : (∫ x, ‖backward T F n x i j‖ ∂μ) ≤ d :=
    (integral_mono (hD i j n).norm (hg n) (fun x => gram_entry (P n x) i j)).trans (h₂ n)
  obtain ⟨J, hJ⟩ := exists_matrix_ac u hD hD'
  refine ⟨J, hJ, fun i j => (hJ i j).density, ?_,
    hJ.covariance hu hT hA hD hD' (backward_step hT hF)⟩
  exact hJ.trace_pos ha hf hg h₁ h₂ (fun _ => .of_forall fun _ => le_rfl)
    (fun n => .of_forall fun x => gram_trace (P n x))

end IET.Mass
end
