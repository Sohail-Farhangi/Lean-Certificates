module

public import IET.MassInvariant

/-! # Marked data and scalar normalization along a full orbit -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy IET.Prefix Filter MeasureTheory Set
open scoped Topology Matrix

variable {Γ α ι : Type*} [AddCommGroup Γ] [Countable Γ]
  [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Forward hierarchy and covariance along an orbit, before choosing
returns or normalizing the trace. -/
structure Orbit (α ι : Type*) [Fintype ι] [DecidableEq ι]
    (m : Measure (Phase Γ)) (r : ℕ → Γ →+ ℝ) (H : ℝ)
    (F : ℕ → Phase Γ → ℂ) where
  g : ι → α → ℤ
  f : ℕ → ι → List ι
  p : ℕ → ι → ℝ
  π : (α → ℤ) →+ Γ
  θ : Phase (α → ℤ)
  J : Phase Γ → Matrix ι ι ℂ
  D : ℕ → Γ ≃+ Γ
  ψ : ℕ → Phase Γ
  b : ℕ → ℝ
  widths : Widths f p
  heights : ∀ i, 0 < r 0 (π (g i))
  injective : Function.Injective (r 0)
  grows : Tendsto b atTop atTop
  clock : ∀ n v, r n v = r 0 (D n v) / b n
  integrable : ∀ n, Integrable (F n) m
  entries : ∀ i j, Integrable (fun χ => J χ i j) m
  strip : ∀ v, matrixCoeff m J v ≠ 0 → |r 0 v| ≤ H
  covariance : ∀ n, ∀ᵐ χ ∂m, (gram π θ χ g (towerWords f n) (p n) * J χ).trace =
    F n (phaseMap (D n) (ψ n) χ)

variable {m : Measure (Phase Γ)} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
  {r : ℕ → Γ →+ ℝ} {H : ℝ} {F : ℕ → Phase Γ → ℂ}

theorem Orbit.converges (O : Orbit α ι m r H F) :
    ∃ a, Tendsto (fun n => ∫ χ, F n χ ∂m) atTop (𝓝 a) :=
  terminal_mass_converges O.g O.π O.θ (r 0) O.widths O.heights O.J O.entries O.strip
    F O.integrable (fun n => phaseMap (O.D n) (O.ψ n))
    (fun _ => phaseMap_preserving _ O.injective _ _) O.covariance

omit [Fintype α] [DecidableEq α] [Countable Γ] [IsProbabilityMeasure m] [m.IsMulLeftInvariant] in
def Orbit.marked (O : Orbit α ι m r H F) {l : ℕ → ℕ} (hl : StrictMono l)
    (hr : ∀ v, Tendsto (fun n => r (l n) v) atTop (𝓝 (r 0 v)))
    (hret : Tendsto (fun n => ∫ χ, ‖F (l n) χ - F 0 χ‖ ∂m) atTop (𝓝 0))
    {c : ℂ} (hc : (∫ χ, F 0 χ ∂m) = c) (hn : c ≠ 0) :
    Marked O.g O.f O.p O.π (r 0) O.θ m (fun χ => c⁻¹ • O.J χ) where
  level := l
  goes := hl.tendsto_atTop
  D n := O.D (l n)
  t n := r (l n)
  marked := hr
  b n := O.b (l n)
  grows := O.grows.comp hl.tendsto_atTop
  clock n := O.clock (l n)
  ψ n := O.ψ (l n)
  initial χ := c⁻¹ * F 0 χ
  F n χ := c⁻¹ * F (l n) χ
  integ := (O.integrable 0).const_mul _
  integrable n := (O.integrable (l n)).const_mul _
  mass := by
    simp only [coefficient, neg_zero, wave_zero, mul_one, integral_const_mul, hc,
      inv_mul_cancel₀ hn]
  returns := by
    simp_rw [← mul_sub, norm_mul, integral_const_mul]
    simpa only [mul_zero] using hret.const_mul ‖c⁻¹‖
  covariance n := by
    filter_upwards [O.covariance (l n)] with χ hχ
    rw [Matrix.mul_smul, Matrix.trace_smul, hχ, smul_eq_mul]

omit [Fintype α] [DecidableEq α] [Countable Γ] [IsProbabilityMeasure m] [m.IsMulLeftInvariant] in
theorem Orbit.normalized_strip (O : Orbit α ι m r H F) (c : ℂ) :
    ∀ v, matrixCoeff m (fun χ => c⁻¹ • O.J χ) v ≠ 0 → |r 0 v| ≤ H := by
  intro v hv
  apply O.strip
  intro hz
  apply hv
  apply Matrix.ext
  intro i j
  have he : coefficient m (fun χ => O.J χ i j) v = 0 := congrArg (fun M => M i j) hz
  unfold coefficient at he
  simp only [matrixCoeff, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, coefficient,
    mul_assoc, integral_const_mul, he, mul_zero, Matrix.zero_apply]

end IET.Mass
end
