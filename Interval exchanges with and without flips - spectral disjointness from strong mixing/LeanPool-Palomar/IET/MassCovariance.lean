module

public import IET.MassMatrix

/-! # Covariance of the backward density

A shifted Cesàro average has the same weak limit. Pulling it back by
the skew product gives the conjugate of the unshifted average. The
absolutely continuous components are therefore equal by uniqueness.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction Matrix ComplexConjugate

variable {X ι : Type*} [Fintype ι]

theorem cAvg_sum (f : ι → ℕ → X → ℂ) (n : ℕ) (x : X) :
    cAvg (fun m t => ∑ i, f i m t) n x = ∑ i, cAvg (f i) n x := by
  unfold cAvg
  rw [Finset.sum_comm, Finset.sum_div]

theorem cAvg_mul (φ : X → ℂ) (g : ℕ → X → ℂ) (n : ℕ) (x : X) :
    cAvg (fun m t => φ t * g m t) n x = φ x * cAvg g n x := by
  unfold cAvg
  rw [← Finset.mul_sum, mul_div_assoc]

theorem conjugate_entry (A B : Matrix ι ι ℂ) (i j : ι) :
    (A * B * Aᴴ) i j = ∑ q, ∑ p, (A i p * conj (A j q)) * B p q := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  change A i p * B p q * conj (A j q) = _
  ring

variable [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  {μ : Measure X} {l : Filter ℕ} {D : ℕ → X → Matrix ι ι ℂ} {J : X → Matrix ι ι ℂ}

theorem MatrixAC.linear (hJ : MatrixAC μ l D J) (γ : ι → ι → X →ᵇ ℂ) :
    AC μ l (cAvg (fun n x => ∑ q, ∑ p, γ p q x * D n x p q))
      (fun x => ∑ q, ∑ p, γ p q x * J x p q) := by
  apply (AC.sum Finset.univ (fun q => AC.sum Finset.univ
    (fun p => (hJ p q).mul (γ p q)))).congr _ .rfl
  intro n
  apply Eventually.of_forall
  intro x
  rw [cAvg_sum (fun q m t => ∑ p, γ p q t * D m t p q)]
  apply Finset.sum_congr rfl
  intro q _
  rw [cAvg_sum (fun p m t => γ p q t * D m t p q)]
  apply Finset.sum_congr rfl
  intro p _
  exact (cAvg_mul (γ p q) (fun m t => D m t p q) n x).symm

theorem MatrixAC.conjugate [CompactSpace X] (hJ : MatrixAC μ l D J)
    {A : X → Matrix ι ι ℂ} (hA : ∀ i j, Continuous (fun x => A x i j)) :
    MatrixAC μ l (fun n x => A x * D n x * (A x)ᴴ) (fun x => A x * J x * (A x)ᴴ) := by
  intro i j
  let γ (p q : ι) := BoundedContinuousFunction.mkOfCompact
    (⟨fun x => A x i p * conj (A x j q), (hA i p).mul (hA j q).star⟩ : C(X, ℂ))
  simp only [conjugate_entry]
  exact hJ.linear γ

theorem MatrixAC.covariance [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [IsFiniteMeasure μ] [l.NeBot] (hJ : MatrixAC μ l D J) (hl : l ≤ atTop)
    {T : X ≃ₜ X} (hT : MeasurePreserving T μ μ)
    {A : X → Matrix ι ι ℂ} (hA : ∀ i j, Continuous (fun x => A x i j))
    (hi : ∀ i j n, Integrable (fun x => D n x i j) μ)
    {C : ℝ} (hb : ∀ i j n, (∫ x, ‖D n x i j‖ ∂μ) ≤ C)
    (hc : ∀ n, ∀ᵐ x ∂μ, D (n + 1) (T x) = A x * D n x * (A x)ᴴ) :
    ∀ᵐ x ∂μ, J (T x) = A x * J x * (A x)ᴴ := by
  have he (i j : ι) :
      (fun x => J (T x) i j) =ᵐ[μ] (fun x => (A x * J x * (A x)ᴴ) i j) := by
    have h₁ := ((hJ i j).shift hl (hi i j) (hb i j)).comp hT
    have h₂ := hJ.conjugate hA i j
    apply AC.unique (h₁.congr _ .rfl) h₂
    intro n
    filter_upwards [ae_all_iff.mpr hc] with x hx
    unfold cAvg
    simp only [hx]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (he i)] with x hx
  exact Matrix.ext hx

end IET.Mass
end
