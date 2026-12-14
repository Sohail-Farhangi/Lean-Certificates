module

public import NilBohr.CoefficientCompactness
public import NilBohr.PolynomialOscillation
public import NilBohr.UniformSampling
public import NilBohr.FirstExit

/-!
# Shell coloring and confinement of polynomial curves

This file connects the concrete compact coefficient family, uniform
all-color sampling, initial flatness, and the real first-exit argument.
The size function `F` is an explicit parameter: its continuity and
nonconstancy on normalized curves remain hypotheses, rather than being
assumed silently or encoded as axioms.
-/

@[expose] public section

noncomputable section

namespace NilBohr

variable {ι : Type*} [Fintype ι]

/-- Rescaling real time in coefficient coordinates. -/
def rescaleCoefficients (D : ℕ) (a : ι → Fin (D + 1) → ℝ) (T : ℝ) :
    ι → Fin (D + 1) → ℝ := fun i j => a i j * T ^ (j : ℕ)

omit [Fintype ι] in
theorem coefficientCurve_rescale (D : ℕ) (a : ι → Fin (D + 1) → ℝ) (T u : ℝ) :
    coefficientCurve D (rescaleCoefficients D a T) u = coefficientCurve D a (T * u) := by
  ext i
  simp only [coefficientCurve, rescaleCoefficients, mul_pow, mul_assoc]

omit [Fintype ι] in
theorem continuous_coefficientCurve_time (D : ℕ) (a : ι → Fin (D + 1) → ℝ) :
    Continuous (coefficientCurve D a) :=
  (continuous_coefficientCurve D).comp (continuous_const.prodMk continuous_id)

/-- A curve stopped at an escape radius at most `1/2`, starting in the
half-unit ball and staying within that radius, rescales into the concrete
normalized compact family. -/
theorem rescale_mem_normalizedPolynomialCurves (D : ℕ)
    (a : ι → Fin (D + 1) → ℝ) (ρ T : ℝ) (hT : 0 ≤ T) (hρ : ρ ≤ 1 / 2)
    (hstart : ‖coefficientCurve D a 0‖ ≤ 1 / 2)
    (hlevel : ‖coefficientCurve D a T - coefficientCurve D a 0‖ = ρ)
    (hbefore : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖coefficientCurve D a t - coefficientCurve D a 0‖ ≤ ρ) :
    rescaleCoefficients D a T ∈ normalizedPolynomialCurves D ρ := by
  constructor
  · intro u hu
    rw [coefficientCurve_rescale]
    have hTu : T * u ∈ Set.Icc (0 : ℝ) T :=
      ⟨mul_nonneg hT hu.1, by nlinarith [hu.2]⟩
    calc
      ‖coefficientCurve D a (T * u)‖ ≤
          ‖coefficientCurve D a (T * u) - coefficientCurve D a 0‖ +
            ‖coefficientCurve D a 0‖ := norm_le_norm_sub_add _ _
      _ ≤ ρ + 1 / 2 := add_le_add (hbefore (T * u) hTu) hstart
      _ ≤ 1 := by linarith
  · simpa only [coefficientCurve_rescale, mul_one, mul_zero] using hlevel

/-- Existence of one uniform shell width and mesh threshold for the concrete
normalized coefficient family. `F` is required to be continuous and to
separate two points on every curve in that family. -/
theorem normalized_family_uniform_sampling (D : ℕ) (ρ : ℝ)
    (F : (ι → ℝ) → ℝ) (hF : Continuous F)
    (hvar : ∀ a ∈ normalizedPolynomialCurves (ι := ι) D ρ,
      ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
        F (coefficientCurve D a u) ≠ F (coefficientCurve D a v))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ a ∈ normalizedPolynomialCurves (ι := ι) D ρ,
        ∀ T : ℝ, T₀ ≤ T → ∀ c : ℕ, c < r →
          ∃ j : ℕ, j ≤ Nat.floor T ∧
            Int.floor (F (coefficientCurve D a ((j : ℝ) / T)) / h) % (r : ℤ) = c := by
  let K := normalizedPolynomialCurves (ι := ι) D ρ
  let f := fun (a : ι → Fin (D + 1) → ℝ) (t : ℝ) => F (coefficientCurve D a t)
  have hK : IsCompact K := isCompact_normalizedPolynomialCurves D ρ
  have hparam : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun a => f a t) := by
    intro t ht
    exact hF.comp (continuous_coefficientCurve_at D t)
  obtain ⟨η, hη, hosc⟩ := compact_family_uniform_oscillation K hK f hparam hvar
  let h : ℝ := η / (20 * r)
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hh : 0 < h := div_pos hη (by positivity)
  have hwidth : (20 : ℝ) * r * h = η := by
    dsimp [h]
    field_simp
  have hcont : Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => f z.1 z.2) :=
    hF.comp (continuous_coefficientCurve D)
  have hosc' : ∀ a ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f a u - f a v| := by
    simpa only [hwidth] using hosc
  obtain ⟨T₀, hT₀, hsamp⟩ :=
    compact_family_uniform_all_color_sampling K hK f hcont.continuousOn r hr h hh hosc'
  exact ⟨h, hh, T₀, hT₀, hsamp⟩

/-- The initial-flatness estimate applied simultaneously to every coordinate
of a polynomial curve. -/
theorem coefficientCurve_initial_flatness (D : ℕ) (T₀ ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : ℕ, D + 2 ≤ M ∧ ∀ a : ι → Fin (D + 1) → ℝ,
      (∀ n : ℕ, n < M → ‖coefficientCurve D a n‖ ≤ 1 / 2) →
      ∀ t ∈ Set.Icc (0 : ℝ) T₀,
        ‖coefficientCurve D a t - coefficientCurve D a 0‖ < ρ := by
  obtain ⟨M, hM, hflat⟩ := exists_samples_force_initial_flatness D T₀ ρ hρ
  refine ⟨M, hM, ?_⟩
  intro a ha t ht
  apply (pi_norm_lt_iff hρ).mpr
  intro i
  have hsamples : ∀ n : ℕ, n < M → |(coefficientPolynomial D (a i)).eval (n : ℝ)| ≤ 1 / 2 := by
    intro n hn
    have hcoord := (norm_le_pi_norm (coefficientCurve D a n) i).trans (ha n hn)
    simpa only [coefficientPolynomial_eval, coefficientCurve, Real.norm_eq_abs] using hcoord
  have hh := hflat (coefficientPolynomial D (a i))
    (coefficientPolynomial_natDegree_le D (a i)) hsamples t ht
  simpa only [Pi.sub_apply, coefficientCurve, Real.norm_eq_abs, coefficientPolynomial_eval] using hh

/-- The analytic confinement mechanism of Proposition 3.7, now on concrete
polynomial coefficient arrays. One omitted shell color prevents any real
excursion, provided the fixed number of initial samples are canonical-size.
Continuity and polynomial-curve nonconstancy of `F` are still explicit
mathematical hypotheses, not axioms. -/
theorem polynomial_curve_confinement_from_omitted_color
    (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (F : (ι → ℝ) → ℝ) (hF : Continuous F)
    (hvar : ∀ a ∈ normalizedPolynomialCurves (ι := ι) D ρ,
      ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
        F (coefficientCurve D a u) ≠ F (coefficientCurve D a v))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ a : ι → Fin (D + 1) → ℝ, ∀ J : ℝ,
        (∀ n : ℕ, n < M → ‖coefficientCurve D a n‖ ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (F (coefficientCurve D a j) / h) % (r : ℤ) ≠ c) →
          ∀ t ∈ Set.Icc (0 : ℝ) J, ‖coefficientCurve D a t‖ ≤ 1 / 2 + ρ := by
  obtain ⟨h, hh, T₀, hT₀, hsamp⟩ := normalized_family_uniform_sampling D ρ F hF hvar r hr
  obtain ⟨M, hM, hflat⟩ := coefficientCurve_initial_flatness (ι := ι) D T₀ ρ hρ
  refine ⟨h, hh, M, hM, ?_⟩
  intro a J hsamples c hc homit
  let displacement : ℝ → ℝ := fun t => ‖coefficientCurve D a t - coefficientCurve D a 0‖
  have hdiscont : Continuous displacement :=
    ((continuous_coefficientCurve_time D a).sub continuous_const).norm
  have hstart : ‖coefficientCurve D a 0‖ ≤ 1 / 2 := by
    simpa only [Nat.cast_zero] using hsamples 0 (by omega)
  have hzero : displacement 0 < ρ := by simpa [displacement] using hρ
  have hinitial : ∀ t ∈ Set.Icc (0 : ℝ) T₀, displacement t < ρ := hflat a hsamples
  have hsmall : ∀ t ∈ Set.Icc (0 : ℝ) J, displacement t < ρ := by
    apply no_real_excursion_of_omitted_color displacement hdiscont ρ J T₀ hzero hinitial
      (fun j => Int.floor (F (coefficientCurve D a j) / h) % (r : ℤ)) (c : ℤ) ?_ homit
    intro T hTJ hlarge hlevel hbefore
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hlarge.le)
    have hmem := rescale_mem_normalizedPolynomialCurves D a ρ T hT.le hρhalf hstart hlevel hbefore
    obtain ⟨j, hj, hcolor⟩ := hsamp (rescaleCoefficients D a T) hmem T hlarge.le c hc
    refine ⟨j, hj, ?_⟩
    simpa only [coefficientCurve_rescale, mul_div_cancel₀ _ hT.ne'] using hcolor
  intro t ht
  calc
    ‖coefficientCurve D a t‖ ≤ displacement t + ‖coefficientCurve D a 0‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ 1 / 2 + ρ := by linarith [hsmall t ht]

end NilBohr
