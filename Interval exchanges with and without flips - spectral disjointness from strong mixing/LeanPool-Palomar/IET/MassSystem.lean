module

public import IET.MassProduct
public import IET.MassSource
public import IET.MassMatrixStrip

/-! # Covariant density with a frequency strip on the product model

The structural assumptions below identify normalized products in the
initial and terminal fibres. There are no weak-limit, disintegration,
matrix-positivity, covariance-of-density or density-support assumptions.
-/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy Filter MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

variable {Z Γ Δ ι : Type*} [AddCommGroup Γ] [AddCommGroup Δ] [Fintype ι] [DecidableEq ι]

/-- In a terminal fibre the phase is expressed using the output lattice.
R measures time before rescaling, r after rescaling. -/
structure TerminalProduct (Δ : Type*) [AddCommGroup Δ] (r : Γ →+ ℝ)
    (H : ℝ) (P : Phase Γ → Matrix ι ι ℂ) where
  g : ι → Δ
  words : ι → List ι
  w : ι → ℝ
  v : ι → ℝ
  b : ℝ
  π : Δ →+ Γ
  θ : Phase Δ
  R : Δ →+ ℝ
  positive : 0 < b
  letters : ∀ i, 0 < R (g i)
  clock : ∀ v, R v = b * r (π v)
  roofs : ∀ k, R (Prefix.gain g (words k)) ≤ b * H
  realize : ∀ χ, P χ = normalized (product π θ χ g words) w v b

/-- In an initial fibre the child widths are the sums of the
rescaled parent widths, counted with multiplicity. -/
structure InitialProduct (Δ : Type*) [AddCommGroup Δ] (r : Γ →+ ℝ)
    (P : Phase Γ → Matrix ι ι ℂ) where
  g : ι → Δ
  words : ι → List ι
  w : ι → ℝ
  v : ι → ℝ
  b : ℝ
  π : Δ →+ Γ
  θ : Phase Δ
  positive : 0 < b
  letters : ∀ i, 0 < r (π (g i))
  targets : ∀ i, 0 ≤ w i
  sources : ∀ i, 0 < v i
  widths : ∀ i, ∑ j, w j / b * ((words j).count i : ℝ) = v i
  realize : ∀ χ, P χ = normalized (product π θ χ g words) w v b

variable {m : Measure (Phase Γ)} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
  {P : Phase Γ → Matrix ι ι ℂ} {r : Γ →+ ℝ} {H : ℝ}

theorem InitialProduct.mass (S : InitialProduct Δ r P) (hr : Function.Injective r) :
    (∫ χ, frob (P χ) ^ 2 ∂m) = Fintype.card ι := by
  simp_rw [S.realize]
  exact haar_mass S.π S.θ S.g r hr S.letters S.words S.targets S.sources S.positive S.widths

theorem TerminalProduct.strip (S : TerminalProduct Δ r H P) (hr : Function.Injective r) :
    ∀ t, matrixCoeff m (fun χ => P χ * (P χ)ᴴ) t ≠ 0 → |r t| ≤ H := by
  simp_rw [S.realize]
  exact normalized_strip S.π S.θ S.g S.words S.w S.v S.b S.R r hr S.positive S.letters
    S.clock S.roofs

variable [Countable Γ] [Nonempty ι]
  [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
  [TopologicalSpace.MetrizableSpace Z] [CompactSpace Z]
  {η : Measure Z} [IsProbabilityMeasure η]
  {T : (Z × Phase Γ) ≃ₜ (Z × Phase Γ)}
  {A : Z × Phase Γ → Matrix ι ι ℂ}
  {F : ℕ → Z × Phase Γ → Matrix ι ι ℂ}

local instance : Countable (Multiplicative Γ) := Multiplicative.ofAdd.surjective.countable

/-- The backward construction, in a compact metrizable product model. -/
theorem covariant_strip (Δ : Type*) [AddCommGroup Δ]
    (hT : MeasurePreserving T (η.prod m) (η.prod m))
    (hA : ∀ i j, Continuous (fun x => A x i j))
    (h0 : ∀ᵐ x ∂η.prod m, F 0 x = 1)
    (hF : ∀ n, ∀ᵐ x ∂η.prod m, F (n + 1) x = A (T^[n] x) * F n x)
    (hm : ∀ n i j, Measurable (fun x => F n x i j))
    (r : Z → Γ →+ ℝ) (hr : ∀ v, Continuous (fun z => r z v))
    (hinj : ∀ᵐ z ∂η, Function.Injective (r z)) (hH : 0 ≤ H)
    (hinitial : ∀ n, ∀ᵐ z ∂η, Nonempty (InitialProduct Δ (r z) (fun χ => F n (z, χ))))
    (hterminal : ∀ n, ∀ᵐ z ∂η,
      Nonempty (TerminalProduct Δ (r z) H (fun χ => F n (T.symm^[n] (z, χ)))))
    (hl : ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ x, frob (F n x) ∂η.prod m) :
    ∃ J : Z × Phase Γ → Matrix ι ι ℂ,
      (∀ i j, Integrable (fun x => J x i j) (η.prod m)) ∧
      0 < η.prod m {x | J x ≠ 0} ∧
      (∀ᵐ x ∂η.prod m, (J x).PosSemidef) ∧
      (∀ᵐ x ∂η.prod m, ∀ n : ℕ, J (T^[n] x) = F n x * J x * (F n x)ᴴ) ∧
      ∀ᵐ z ∂η, ∀ t, matrixCoeff m (fun χ => J (z, χ)) t ≠ 0 → |r z t| ≤ H := by
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by unfold d; positivity
  have h₂ (n : ℕ) : ∀ᵐ z ∂η, (∫ χ, frob (F n (z, χ)) ^ 2 ∂m) = d := by
    filter_upwards [hinitial n, hinj] with z hz hr'
    exact hz.some.mass hr'
  obtain ⟨hi, hs, hu⟩ := product_upper hd (fun n => frob_measurable (hm n)) h₂
  obtain ⟨a, ha, h₁⟩ := hl
  obtain ⟨J, hc, hJ, hp, hpsd, he⟩ := covariant_density hT hA h0 hF hm hi hs ha h₁
    (fun n => (hu n).le)
  refine ⟨J, hJ, hp, hpsd, he, ?_⟩
  have hT' : MeasurePreserving T.symm (η.prod m) (η.prod m) :=
    MeasurePreserving.symm T.toMeasurableEquiv hT
  have hD (i j : ι) (n : ℕ) : Integrable (fun x => backward T F n x i j) (η.prod m) :=
    (hT'.iterate n).integrable_comp_of_integrable (gram_integrable (hm n) (hs n) i j)
  have hD' (i j : ι) (n : ℕ) : (∫ x, ‖backward T F n x i j‖ ∂η.prod m) ≤ d := by
    refine (integral_mono (hD i j n).norm
      ((hT'.iterate n).integrable_comp_of_integrable (hs n))
      (fun x => gram_entry (F n (T.symm^[n] x)) i j)).trans_eq ?_
    exact (preserving_integral (hT'.iterate n) (hs n)).trans (hu n)
  apply hc.strip hD hD' r hr hH
  intro n
  filter_upwards [hterminal n, hinj] with z hz hr'
  exact hz.some.strip hr'

end IET.Mass
end
