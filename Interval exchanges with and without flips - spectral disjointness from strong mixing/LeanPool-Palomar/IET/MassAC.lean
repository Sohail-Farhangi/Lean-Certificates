module

public import IET.MassBackward

/-! # The absolutely continuous part of a complex weak limit

For a complex sequence, describe its weak limit by the density j and
a singular error dominated by one finite positive singular measure.
This representation is stable under complex linear combinations. It
keeps the singular error until the needed uniqueness step.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  {μ : Measure X} {l : Filter ℕ} {g h : ℕ → X → ℂ} {j k : X → ℂ}

/-- Absolute-continuous component of a weak limit, with a singular
remainder allowed and controlled uniformly for all continuous tests. -/
structure AC (μ : Measure X) (l : Filter ℕ) (g : ℕ → X → ℂ) (j : X → ℂ) : Prop where
  term : ∀ n, Integrable (g n) μ
  density : Integrable j μ
  control : ∃ ρ : Measure X, IsFiniteMeasure ρ ∧ ρ ⟂ₘ μ ∧ ∀ φ : X →ᵇ ℂ,
    ∃ z : ℂ, Tendsto (fun n => ∫ x, φ x * g n x ∂μ) l (𝓝 z) ∧
    ‖z - ∫ x, φ x * j x ∂μ‖ ≤ ∫ x, ‖φ x‖ ∂ρ

theorem integrable_mul_test {f : X → ℂ} (hf : Integrable f μ) (φ : X →ᵇ ℂ) :
    Integrable (fun x => φ x * f x) μ :=
  hf.bdd_mul φ.continuous.aestronglyMeasurable (.of_forall φ.norm_coe_le_norm)

omit [TopologicalSpace X] [BorelSpace X] in
theorem ofDensity_complex {g : X → ℝ} (h : Integrable g μ) (hp : 0 ≤ᵐ[μ] g) (φ : X → ℂ) :
    (∫ x, φ x ∂(ofDensity h hp : Measure X)) = ∫ x, φ x * g x ∂μ := by
  refine (integral_withDensity_eq_integral_toReal_smul₀ h.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top) φ).trans ?_
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [ENNReal.toReal_ofReal hx, Complex.real_smul, mul_comm]

theorem Converges.complex {g : ℕ → X → ℝ} {ν : FiniteMeasure X}
    (hc : Converges μ g l ν) (hi : ∀ n, Integrable (g n) μ) (hp : ∀ n, 0 ≤ᵐ[μ] g n)
    (φ : X →ᵇ ℂ) :
    Tendsto (fun n => ∫ x, φ x * g n x ∂μ) l (𝓝 (∫ x, φ x ∂(ν : Measure X))) := by
  have ht : Tendsto (fun n => ofDensity (hi n) (hp n)) l (𝓝 ν) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro ψ
    simp only [ofDensity_integral]
    exact hc ψ
  simpa only [ofDensity_complex] using
    (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht φ

/-- For a limit of nonnegative real densities, take the ordinary
Radon-Nikodym derivative as the density in the complex representation. -/
theorem Converges.ac [IsFiniteMeasure μ] {g : ℕ → X → ℝ} {ν : FiniteMeasure X}
    (hc : Converges μ g l ν) (hi : ∀ n, Integrable (g n) μ) (hp : ∀ n, 0 ≤ᵐ[μ] g n) :
    AC μ l (fun n x => g n x) (fun x => ((ν : Measure X).rnDeriv μ x).toReal) := by
  let ρ := (ν : Measure X).singularPart μ
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le _ (Measure.singularPart_le _ _)
  have : IsFiniteMeasure (μ.withDensity ((ν : Measure X).rnDeriv μ)) :=
    isFiniteMeasure_of_le _ (Measure.withDensity_rnDeriv_le _ _)
  refine ⟨fun n => (hi n).ofReal, Measure.integrable_toReal_rnDeriv.ofReal,
    ρ, inferInstance, Measure.mutuallySingular_singularPart _ _, fun φ => ?_⟩
  refine ⟨_, hc.complex hi hp φ, ?_⟩
  have he : (∫ x, φ x ∂(ν : Measure X)) =
      (∫ x, φ x ∂ρ) + ∫ x, φ x * ((ν : Measure X).rnDeriv μ x).toReal ∂μ := by
    conv_lhs => rw [← Measure.singularPart_add_rnDeriv (ν : Measure X) μ]
    rw [integral_add_measure (φ.integrable _) (φ.integrable _),
      integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        (Measure.rnDeriv_lt_top _ _) φ]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun _ => by dsimp only; rw [Complex.real_smul, mul_comm]
  rw [he, add_sub_cancel_right]
  exact norm_integral_le_integral_norm _

theorem AC.add (hg : AC μ l g j) (hh : AC μ l h k) :
    AC μ l (fun n x => g n x + h n x) (fun x => j x + k x) := by
  obtain ⟨ρ, hr, hs, ht⟩ := hg.control
  obtain ⟨σ, hr', hs', ht'⟩ := hh.control
  refine ⟨fun n => (hg.term n).add (hh.term n), hg.density.add hh.density,
    ρ + σ, inferInstance, hs.add_left hs', fun φ => ?_⟩
  obtain ⟨z, hz, hb⟩ := ht φ
  obtain ⟨w, hw, hc⟩ := ht' φ
  refine ⟨z + w, ?_, ?_⟩
  · simp_rw [mul_add, integral_add (integrable_mul_test (hg.term _) φ)
      (integrable_mul_test (hh.term _) φ)]
    exact hz.add hw
  · simp_rw [mul_add]
    rw [integral_add (integrable_mul_test hg.density φ) (integrable_mul_test hh.density φ),
      integral_add_measure (φ.integrable ρ).norm (φ.integrable σ).norm, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add hb hc)


omit [BorelSpace X] in
theorem AC.congr (hg : AC μ l g j) (ht : ∀ n, g n =ᵐ[μ] h n) (hd : j =ᵐ[μ] k) :
    AC μ l h k := by
  obtain ⟨ρ, hr, hs, hc⟩ := hg.control
  refine ⟨fun n => (hg.term n).congr (ht n), hg.density.congr hd,
    ρ, hr, hs, fun φ => ?_⟩
  obtain ⟨z, hz, hb⟩ := hc φ
  refine ⟨z, hz.congr' (.of_forall fun n => integral_congr_ae ?_), ?_⟩
  · filter_upwards [ht n] with x hx
    rw [hx]
  · rw [← integral_congr_ae (show (fun x => φ x * j x) =ᵐ[μ] (fun x => φ x * k x) from ?_)]
    · exact hb
    · filter_upwards [hd] with x hx
      rw [hx]

theorem AC.mul (hg : AC μ l g j) (ψ : X →ᵇ ℂ) :
    AC μ l (fun n x => ψ x * g n x) (fun x => ψ x * j x) := by
  obtain ⟨ρ, hr, hs, hc⟩ := hg.control
  refine ⟨fun n => integrable_mul_test (hg.term n) ψ, integrable_mul_test hg.density ψ,
    ‖ψ‖₊ • ρ, inferInstance, hs.smul_nnreal _, fun φ => ?_⟩
  obtain ⟨z, hz, hb⟩ := hc (φ * ψ)
  have hm (x : X) : (φ * ψ) x = φ x * ψ x := rfl
  simp only [hm, mul_assoc] at hz hb
  refine ⟨z, hz, hb.trans ?_⟩
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← integral_const_mul]
  apply integral_mono ((φ * ψ).integrable ρ).norm ((φ.integrable ρ).norm.const_mul _)
  intro x
  change ‖φ x * ψ x‖ ≤ ‖ψ‖ * ‖φ x‖
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm x) (norm_nonneg _)

theorem AC.sub (hg : AC μ l g j) (hh : AC μ l h k) :
    AC μ l (fun n x => g n x - h n x) (fun x => j x - k x) := by
  apply (hg.add (hh.mul (BoundedContinuousFunction.const X (-1)))).congr
  · intro n
    exact .of_forall fun x => by simp [sub_eq_add_neg]
  · exact .of_forall fun x => by simp [sub_eq_add_neg]

end IET.Mass
end
