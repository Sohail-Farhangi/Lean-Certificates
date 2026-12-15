module

public import NilBohr

/-! Proofs of the review targets. -/

@[expose] public section
noncomputable section

namespace NilBohr
open Polynomial Matrix Function Set TopologicalSpace

open ProLimits WeightedMatrices PolynomialRounding SizeFunction CanonicalRepresentative
open PaperDilation MatrixDecoding ExampleThree TopologicalReturnTimes NilSystems Alweiss HKM

namespace Submission

/-- Theorem 1.4. -/
theorem twoLarge_one_frequency :
    ∀ {S : Set ℕ} (_hS : TwoLarge S)
    (α ε : ℝ) (_hε : 0 < ε),
    ∃ d : ℕ, 0 < d ∧ d ∈ S ∧ integerDistance (α * (d : ℝ)) < ε :=
  @NilBohr.twoLarge_one_frequency

/-- Theorem 1.5. -/
theorem twoLarge_bohrRecurrent :
    ∀ {S : Set ℕ} (_hS : TwoLarge S), BohrRecurrent S :=
  @NilBohr.twoLarge_bohrRecurrent

/-- Theorem 1.7(i). -/
theorem twoLarge_nilBohrRecurrent :
    ∀ {S : Set ℕ} (_hS : TwoLarge S),
    NilBohrRecurrent S :=
  @NilBohr.Theorems.twoLarge_nilBohrRecurrent

/-- Theorem 1.8. -/
theorem densityLarge_limsup_nilBohrRecurrent :
    ∀ {S : Set ℕ} {δ : ℝ}
    (_hδpos : 0 < δ) (_hδone : δ < 1)
    (_hS : ∀ A : Set ℕ, δ ≤ upperDensity A → ∀ k : ℕ, 2 ≤ k →
      ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
        ∀ j : ℕ, j < k → a + j * d ∈ A), NilBohrRecurrent S :=
  @NilBohr.Theorems.densityLarge_limsup_nilBohrRecurrent

/-- Theorem 1.8. -/
theorem densityLarge_nilBohrRecurrent :
    ∀ {S : Set ℕ} {δ : ℝ}
    (_hδpos : 0 < δ) (_hδone : δ < 1) (_hS : DensityLarge S δ),
    NilBohrRecurrent S :=
  @NilBohr.Theorems.densityLarge_nilBohrRecurrent

/-- Theorem 1.9. -/
theorem polychromaticApproximation : PolychromaticApproximation :=
  @NilBohr.Theorems.polychromaticApproximation

/-- Corollary 1.11. -/
theorem szemeredi_number_comparison :
    ∀ (ε c : ℝ) (_hε : 0 < ε) (_hc : 0 < c)
    (m D : ℕ) (_hm : 0 < m) (_hD : 0 < D),
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∀ k : ℕ, k₀ ≤ k → ∀ Ω : Finset ℕ,
          extremalNumber Ω k ≤
            restrictedExtremalNumber Ω (approximationNeighborhood P c k) k ∧
          (restrictedExtremalNumber Ω (approximationNeighborhood P c k) k : ℝ) ≤
            (1 + ε) * (extremalNumber Ω k : ℝ) :=
  @NilBohr.Theorems.szemeredi_number_comparison

/-- Lemma 3.1. -/
theorem degreeBound_mul :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a)
    (A B : Matrix (Fin n) (Fin n) ℝ[X])
    (_hA : Upper A) (_hB : Upper B) (_hdA : DegreeBound a A) (_hdB : DegreeBound a B),
    DegreeBound a (A * B) :=
  @NilBohr.WeightedMatrices.degreeBound_mul

/-- Lemma 3.1. -/
theorem extract_mul :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a)
    (A B : Matrix (Fin n) (Fin n) ℝ[X])
    (_hA : Upper A) (_hB : Upper B) (_hdA : DegreeBound a A) (_hdB : DegreeBound a B),
    extract a (A * B) = extract a A * extract a B :=
  @NilBohr.WeightedMatrices.extract_mul

/-- Lemma 3.1. -/
theorem dilate_mul :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a) (u : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (_hA : Upper A) (_hB : Upper B),
    dilate a u (A * B) = dilate a u A * dilate a u B :=
  @NilBohr.WeightedMatrices.dilate_mul

/-- Lemma 3.1. -/
theorem dilate_inv :
    ∀ {n : ℕ} (a : Fin n → ℕ) (u : ℝ) (_hu : u ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ),
    dilate a u⁻¹ (dilate a u A) = A :=
  @NilBohr.WeightedMatrices.dilate_inv

/-- Lemma 3.1. -/
theorem degreeBound_affine :
    ∀ {n : ℕ} (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X])
    (_hA : DegreeBound a A) (b q : ℝ), DegreeBound a (affine A b q) :=
  @NilBohr.WeightedMatrices.degreeBound_affine

/-- Lemma 3.1. -/
theorem extract_affine :
    ∀ {n : ℕ} (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X])
    (_hA : DegreeBound a A) (b q : ℝ) (_hq : q ≠ 0),
    extract a (affine A b q) = dilate a q (extract a A) :=
  @NilBohr.WeightedMatrices.extract_affine

/-- Lemma 3.1. -/
theorem extract_constant :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : StrictMono a)
    (A : Matrix (Fin n) (Fin n) ℝ) (_hA : Upper A) (_hdiag : ∀ i, A i i = 1),
    extract a (fun i j => C (A i j)) = 1 :=
  @NilBohr.WeightedMatrices.extract_constant

/-- Lemma 3.1. -/
theorem dilation_automorphism :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a)
    (u : ℝ) (_hu : u ≠ 0),
    (∀ A : Matrix (Fin n) (Fin n) ℝ, UnitUpper A → UnitUpper (dilate a u A)) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℝ, UnitUpper A → UnitUpper B →
       dilate a u (A * B) = dilate a u A * dilate a u B) ∧
    (∀ A, dilate a u⁻¹ (dilate a u A) = A) ∧
    ∀ A, dilate a u (dilate a u⁻¹ A) = A :=
  @NilBohr.PaperMatrix.dilation_automorphism

/-- Lemma 3.1. -/
theorem polynomial_inverse_closed :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (_hA : UnitUpper A) (_hdA : DegreeBound a A),
    ∃ C : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ DegreeBound a C ∧ A * C = 1 ∧ C * A = 1 :=
  @NilBohr.WeightedInverse.polynomial_inverse_closed

/-- Lemma 3.2. -/
theorem polynomial_rounding :
    ∀ {n : ℕ} (a : Fin n → ℕ) (_ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X])
    (_hA : UnitUpper A) (_hdA : DegreeBound a A)
    (M : ℕ) (Λ R : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (_hunit : ∀ t < M, UnitUpper (Λ (t : ℝ)))
    (_hint : ∀ t < M, IntegralMatrix (Λ (t : ℝ)))
    (_hprod : ∀ t < M, evalMat A (t : ℝ) * Λ (t : ℝ) = R (t : ℝ))
    (lo : Matrix (Fin n) (Fin n) ℝ) (ξ : ℝ)
    (_hM : ∀ i j, i < j → a j - a i < M)
    (_hbox : ∀ i j, i < j → ∀ t < M,
      R (t : ℝ) i j ∈ Set.Icc (lo i j) (lo i j + ξ))
    (_hsmall : ∀ i j, i < j → (2 : ℝ) ^ (a j - a i + 1) * ξ < 1),
    ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
      IntegerValued C ∧ A * C = Q ∧
      (∀ t < M, evalMat C (t : ℝ) = Λ (t : ℝ)) ∧
      (∀ t < M, evalMat Q (t : ℝ) = R (t : ℝ)) ∧
      ∀ i j, IsIntegralReal (((a j - a i).factorial : ℝ) *
        (C i j).coeff (a j - a i)) :=
  @NilBohr.PolynomialRounding.polynomial_rounding

/-- Lemma 3.3. -/
theorem exists_minimizer :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (_hA : UnitUpper A),
    ∃ C : Lattice n, size A = energy (A * C.val) :=
  @NilBohr.SizeFunction.exists_minimizer

/-- Lemma 3.3. -/
theorem continuous_size :
    ∀ {n : ℕ}, Continuous (fun A : Unitriangular n => size A.val) :=
  @NilBohr.SizeFunction.continuous_size

/-- Lemma 3.3. -/
theorem size_mul_lattice :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Lattice n),
    size (A * B.val) = size A :=
  @NilBohr.SizeFunction.size_mul_lattice

/-- Lemma 3.3. -/
theorem size_le_strictUpper_dimension_bound :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (_hA : UnitUpper A),
    size A ≤ (Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} : ℝ) / 4 :=
  @NilBohr.SizeFunction.size_le_strictUpper_dimension_bound

/-- Lemma 3.3. -/
theorem finite_all_minimizers_on_compact :
    ∀ {n : ℕ}
    (K : Set (Matrix (Fin n) (Fin n) ℝ))
    (_hK : IsCompact K) (_hunit : ∀ A ∈ K, UnitUpper A),
    Set.Finite {C : Lattice n | ∃ A ∈ K, size A = energy (A * C.val)} :=
  @NilBohr.SizeFunction.finite_all_minimizers_on_compact

/-- Lemma 3.4. -/
theorem polynomial_size_varies_on_interval :
    ∀ {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (_hQ : UnitUpper Q)
    (u v : ℝ) (_huv : evalMat Q u ≠ evalMat Q v)
    (a b : ℝ) (_hab : a < b),
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b,
      size (evalMat Q s) ≠ size (evalMat Q t) :=
  @NilBohr.ActualSizeColoring.polynomial_size_varies_on_interval

/-- Lemma 3.5, uniform sampling. -/
theorem compact_family_uniform_all_color_sampling :
    ∀ {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (_hK : IsCompact K) (f : X → ℝ → ℝ)
    (_hcont : ContinuousOn (fun z : X × ℝ => f z.1 z.2)
      (K ×ˢ Set.Icc (0 : ℝ) 1))
    (r : ℕ) (_hr : 1 ≤ r) (h : ℝ) (_hh : 0 < h)
    (_hvar : ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f x u - f x v|),
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ∈ K, ∀ T : ℝ, T₀ ≤ T →
      ∀ c : ℕ, c < r → ∃ j : ℕ, j ≤ Nat.floor T ∧
        Int.floor (f x ((j : ℝ) / T) / h) % (r : ℤ) = (c : ℤ) :=
  @NilBohr.compact_family_uniform_all_color_sampling

/-- Lemma 3.6. -/
theorem exists_samples_force_initial_flatness :
    ∀ (D : ℕ) (T ρ : ℝ) (_hρ : 0 < ρ),
    ∃ M : ℕ, D + 2 ≤ M ∧ ∀ p : Polynomial ℝ, p.natDegree ≤ D →
      (∀ n : ℕ, n < M → |p.eval (n : ℝ)| ≤ 1 / 2) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, |p.eval t - p.eval 0| < ρ :=
  @NilBohr.exists_samples_force_initial_flatness

/-- Lemma 3.6. -/
theorem abs_coeff_le_of_bounded_interval :
    ∀ (p : Polynomial ℝ) (w : ℕ) (_hdeg : p.natDegree ≤ w) (_hw : 0 < w)
    (J B : ℝ) (_hJ : 0 < J)
    (_hbound : ∀ t ∈ Set.Icc (0 : ℝ) J, |p.eval t| ≤ B),
    |p.coeff w| ≤ ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) *
      B / J ^ w :=
  @NilBohr.abs_coeff_le_of_bounded_interval

/-- Proposition 3.7. -/
theorem sharp_uniform_matrix_approximation :
    ∀ {n : ℕ} (D r : ℕ) (_hr : 1 ≤ r),
    ∃ L : ℕ, 0 < L ∧ ∃ h > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, k₀ ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (L : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤
          (((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
            ((a j - a i).factorial : ℝ)) * (3 / 4)) *
              (2 * L) ^ (a j - a i) / (k : ℝ) ^ (a j - a i) :=
  @NilBohr.SharpMatrixApproximation.sharp_uniform_matrix_approximation

/-- Proposition 3.7, exact dilation (3.23). -/
theorem proposition_3_7 :
    ∀ {n : ℕ} (D r : ℕ) (_hr : 1 ≤ r),
    ∃ W : ℕ, 0 < W ∧ ∃ h > (0 : ℝ),
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, 4 * W + 2 ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (dilation D W : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤
          (((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
            ((a j - a i).factorial : ℝ)) * (3 / 4)) *
              (2 * (dilation D W : ℝ)) ^ (a j - a i) / (k : ℝ) ^ (a j - a i) :=
  @NilBohr.PaperDilation.proposition_3_7

/-- Lemma 3.8. -/
theorem matrix_last_column_decoding :
    ∀ {n : ℕ} (x : Fin (n + 1) → ℝ)
    (γ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (_hdiag : γ (Fin.last (n + 1)) (Fin.last (n + 1)) = 1)
    (_hprod : band x * realMatrix γ = E)
    (_hcenter : ∀ i : Fin (n + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (n + 1)) ∧
        E i.castSucc (Fin.last (n + 1)) < 1 / 2),
    LastColumn.nested (List.ofFn x) + (γ 0 (Fin.last (n + 1)) : ℝ) =
        E 0 (Fin.last (n + 1)) ∧
      integerDistance (LastColumn.nested (List.ofFn x)) =
        |E 0 (Fin.last (n + 1))| :=
  @NilBohr.MatrixDecoding.matrix_last_column_decoding

/-- Example 3.9. -/
theorem explicit_product :
    ∀ (x y z : ℝ),
    input x y z * realMatrix (correction x y z) = residual x y z :=
  @NilBohr.ExampleThree.explicit_product

/-- Example 3.9. -/
theorem residual_centered :
    ∀ (x y z : ℝ),
    InUnitBox (fun _ _ => -(1 / 2 : ℝ)) (residual x y z) :=
  @NilBohr.ExampleThree.residual_centered

/-- Example 3.9. -/
theorem explicit_canonical_unique :
    ∀ (x y z : ℝ)
    (C : Matrix (Fin 4) (Fin 4) ℝ) (_hC : UnitUpper C) (_hiC : IntegralMatrix C)
    (_hbox : InUnitBox (fun _ _ => -(1 / 2 : ℝ)) (input x y z * C)),
    C = realMatrix (correction x y z) ∧ input x y z * C = residual x y z :=
  @NilBohr.ExampleThree.explicit_canonical_unique

/-- Example 3.9. -/
theorem specialGP_example :
    ∀ (α β γ : ℝ) (u v w : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (t : ℝ),
    let P := SpecialGP.nest α u hu (SpecialGP.nest β v hv (SpecialGP.atom γ w hw))
    input (α * t ^ u) (β * t ^ v) (γ * t ^ w) *
        realMatrix (correction (α * t ^ u) (β * t ^ v) (γ * t ^ w)) =
      residual (α * t ^ u) (β * t ^ v) (γ * t ^ w) ∧
    integerDistance (P.eval t) =
      |residual (α * t ^ u) (β * t ^ v) (γ * t ^ w) 0 3| :=
  @NilBohr.ExampleThree.specialGP_example

/-- Theorem 4.1 for systems with polynomial coordinates. -/
theorem returns_of_polynomial_coordinates :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} {x : X} (_h : HasPolynomialCoordinates T x),
    HasSpecialReturnNeighborhoods T x :=
  @NilBohr.NilSystems.returns_of_polynomial_coordinates

/-- Theorem 4.3, bounded gaps in the recurrence argument. -/
theorem syndetic_multipleReturns :
    ∀ {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (_hmin : ForwardMinimal T) (U : Set X) (_ho : IsOpen U)
    (_hne : U.Nonempty) (ℓ : ℕ), Syndetic (multipleReturns T U ℓ) :=
  @NilBohr.syndetic_multipleReturns

/-- Theorem 4.3, finite pattern argument. -/
theorem exceptional_not_piecewise :
    ∀ {A B : Set ℕ} (_hBA : B ⊆ A)
    (_h : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ A →
      Syndetic {t | ∀ f ∈ F, f + t ∈ B}), ¬ PiecewiseSyndetic (A \ B) :=
  @NilBohr.exceptional_not_piecewise

/-- Theorem 4.3 under linear lifting. -/
theorem exceptional_returns :
    ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y} (_hm : ForwardMinimal T) (_h : FactorMap T R π)
    (_hl : LinearLifting T π) (U : Set X) (_ho : IsOpen U) (ℓ : ℕ),
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) :=
  @NilBohr.exceptional_returns

/-- Proposition 4.4. -/
theorem rLarge_iff_clopenRecurrence :
    ∀ (S : Set ℕ) (r : ℕ),
    RLarge S r ↔ ClopenRecurrence S r :=
  @NilBohr.rLarge_iff_clopenRecurrence

/-- Corollary 4.5, binary obstruction. -/
theorem not_twoLarge :
    ∀ {α : ℕ → ℝ} (_hα : Summable α), ¬ TwoLarge (PhaseSet α) :=
  @NilBohr.Alweiss.not_twoLarge

/-- Corollary 4.5, three-color obstruction. -/
theorem not_three_large_union :
    ∀ {E : Set ℕ} (_h : ¬ TwoLarge E),
    ¬ RLarge (offThree ∪ E) 3 :=
  @NilBohr.not_three_large_union

/-- Corollary 4.5, three-color obstruction. -/
theorem split_offThree :
    ∀ (E : Set ℕ) (_hE : ¬ TwoLarge E),
    Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
    ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) :=
  @NilBohr.split_offThree

/-- Remark 4.6, odd-difference obstruction. -/
theorem not_three_large_union_odd :
    ∀ {E : Set ℕ} (_h : ¬ TwoLarge E),
    ¬ RLarge (offTwo ∪ E) 3 :=
  @NilBohr.not_three_large_union_odd

/-- Corollary 4.5, Alweiss existence theorem. -/
theorem recurrent_obstruction :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  @NilBohr.Alweiss.recurrent_obstruction

/-- Corollary 4.5, Alweiss existence theorem. -/
theorem phase_witness :
    ∃ α : ℕ → ℝ, Summable α ∧ NilBohrRecurrent (Alweiss.PhaseSet α) ∧
      ∃ c : ℕ → Fin 2, ∀ d ∈ Alweiss.PhaseSet α, ∀ a : ℕ,
        ¬ ∀ j : ℕ, j < 200 → c (a + j*d) = c a :=
  @NilBohr.Alweiss.phase_witness

/-- Corollary 4.5, unconditional syndetic obstruction. -/
theorem syndetic_obstruction :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E ∧
      Syndetic (offThree ∪ E) ∧ NilBohrRecurrent (offThree ∪ E) ∧
      ¬ RLarge (offThree ∪ E) 3 ∧ ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
      Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
      ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) ∧
      Syndetic (offTwo ∪ E) ∧ NilBohrRecurrent (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 :=
  @NilBohr.V4.syndetic_obstruction

/-- Lemma 5.1. -/
theorem constant_bootstrap : ArbitrarilySmallPolychromaticApproximation :=
  @NilBohr.Theorems.constant_bootstrap

/-- Theorem 1.7(ii). -/
theorem theorem_1_7_ii :
    ∀ {S : Set ℕ} (_hs : PiecewiseSyndetic S),
    TwoLarge S ↔ NilBohrRecurrent S :=
  @NilBohr.Paper.theorem_1_7_ii

/-- Theorem 4.1. -/
theorem theorem_4_1 :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X) (_hT : IsNil X T) (_hm : ForwardMinimal T)
    (x : X) (U : Set X) (_ho : IsOpen U) (_hx : x ∈ U),
    ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP, ∃ ε : ℝ,
      0 < ε ∧ specialNeighborhood P ε ⊆ returnTimes T x U :=
  @NilBohr.Paper.theorem_4_1

/-- Proposition 4.2. -/
theorem proposition_4_2 :
    ∀ (S : Set ℕ),
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  @NilBohr.Paper.proposition_4_2

/-- Theorem 4.3. -/
theorem theorem_4_3 :
    ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y)
    (_hm : ForwardMinimal T) (_h : HKM.UniversalFactor IsNil T R π)
    (U : Set X) (_ho : IsOpen U) (ℓ : ℕ),
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) :=
  @NilBohr.Paper.theorem_4_3

/-- Corollary 4.5. -/
theorem corollary_4_5 :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 :=
  @NilBohr.Paper.corollary_4_5

/-- Partition consequence. -/
theorem partition_failure :
    ∃ A B : Set ℕ, Disjoint A B ∧ TwoLarge (A ∪ B) ∧ ¬ TwoLarge A ∧ ¬ TwoLarge B :=
  @NilBohr.Paper.partition_failure

/-- Corollary 4.5, full witness. -/
theorem separation :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E ∧
      TwoLarge (offThree ∪ E) ∧ ¬ RLarge (offThree ∪ E) 3 ∧
      ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
      Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
      ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) ∧
      TwoLarge (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 :=
  @NilBohr.Paper.separation

/-- Remark 4.6. -/
theorem remark_4_6 :
    ∀ {E : Set ℕ} (_hr : NilBohrRecurrent E) (_he : ¬ TwoLarge E),
    TwoLarge (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 :=
  @NilBohr.Paper.remark_4_6

/-- Application after Theorem 4.1. -/
theorem return_obstruction :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X) (_hT : IsNil X T) (_hm : ForwardMinimal T)
    (x : X) (U : Set X) (_hx : x ∉ closure U),
    ¬ TwoLarge (returnTimes T x U) :=
  @NilBohr.Paper.return_obstruction

/-- Finite-order structure implication. -/
theorem finite_order : FiniteOrderInput IsNil :=
  @NilBohr.HKM.finite_order

/-- Theorem 4.3, maximal factor existence. -/
theorem maximal : HasMaximalFactors IsNil :=
  @NilBohr.HKM.maximal

/-- Section 4, single inverse limit. -/
theorem arithmetic_iff_pro :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X] {T : X ≃ₜ X} (_hm : ForwardMinimal T),
    ArithmeticSystem X T ↔ IsPro IsNil X T :=
  @NilBohr.HKM.arithmetic_iff_pro

/-- Section 4, single inverse limit. -/
theorem flatten :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X] {T : X ≃ₜ X} (_hm : ForwardMinimal T),
    IsPro (IsPro IsNil) X T ↔ IsPro IsNil X T :=
  @NilBohr.HKM.flatten

/-- Section 4, universal factor property. -/
theorem universal_iff :
    ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [TopologicalSpace Y] [MetrizableSpace Y] {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y} [Nonempty X] (_hm : ForwardMinimal T),
    UniversalFactor IsNil T R π ↔ MaximalProFactor IsNil T R π :=
  @NilBohr.HKM.universal_iff

/-- Section 4, minimality criterion. -/
theorem minimal_iff_dense_orbit :
    ∀ {X : Type} [TopologicalSpace X] {T : X ≃ₜ X} [RegularSpace X] [Nonempty X] (_hT : IsNil X T),
    ForwardMinimal T ↔ ∃ x : X, Dense {y | ∃ n : ℕ, 0 < n ∧ T^[n] x = y} :=
  @NilBohr.NilSystems.minimal_iff_dense_orbit

/-- Proposition 4.2, finite stages. -/
theorem nilsystem_equivalence :
    ∀ (S : Set ℕ),
    (NilBohrRecurrent S ↔ Pointwise IsNil S) ∧
    (Pointwise IsNil S ↔ Multiple IsNil S) :=
  @NilBohr.Paper.nilsystem_equivalence

/-- Theorem 1.7(ii), maximal factor proof. -/
theorem piecewise_via_maximal :
    ∀ {S : Set ℕ} (_hs : PiecewiseSyndetic S)
    (_hr : NilBohrRecurrent S), TwoLarge S :=
  @NilBohr.Paper.piecewise_via_maximal

/-- Section 6, finite partition argument. -/
theorem large_partition_regular :
    ∀ {S : Set ℕ} (_hS : VanDerWaerdenLarge S)
    {ι : Type} [Fintype ι] (A : ι → Set ℕ) (_hcover : S ⊆ ⋃ i, A i),
    ∃ i, VanDerWaerdenLarge (A i) :=
  @NilBohr.Footnote.large_partition_regular

/-- Section 6, finite partition argument. -/
theorem two_large_cell :
    ∀ {S : Set ℕ} (_hS : VanDerWaerdenLarge S)
    {ι : Type} [Fintype ι] (A : ι → Set ℕ) (_hcover : S ⊆ ⋃ i, A i),
    ∃ i, TwoLarge (A i) :=
  @NilBohr.Footnote.two_large_cell

/-- Remark 1.10. -/
theorem polychromatic :
    ∀ {X : Type*} {r : ℕ} (edges : Set (Set X)) (c : X → Fin r)
    (_hit : ∀ E ∈ edges, ∀ i, ∃ x ∈ E, c x = i),
    (∀ i, ∀ E ∈ edges, (E ∩ {x | c x = i}).Nonempty ∧ ¬ E ⊆ {x | c x ≠ i}) ∧
    (∀ b : Fin r → Fin 2, Function.Surjective b →
      ∀ E ∈ edges, ∃ x ∈ E, ∃ y ∈ E, b (c x) ≠ b (c y)) :=
  @NilBohr.Footnote.polychromatic

/-- Remark 1.10. -/
theorem delete_smallest :
    ∀ {X : Type*} {r : ℕ} (_hr : 0 < r) (A : Finset X)
    (edges : Set (Set X)) (c : X → Fin r)
    (_hit : ∀ E ∈ edges, ∀ i, ∃ x ∈ E, c x = i),
    ∃ e : Fin r, (∀ i, (A.filter fun x => c x = e).card ≤ (A.filter fun x => c x = i).card) ∧
      (∀ E ∈ edges, ¬ E ⊆ (↑(A.filter fun x => c x ≠ e) : Set X)) ∧
      (1 - 1 / (r : ℝ)) * A.card ≤ ((A.filter fun x => c x ≠ e).card : ℝ) :=
  @NilBohr.Footnote.delete_smallest

/-- After Definition 1.3. -/
theorem no_pairs :
    ∀ {S : Set ℕ} (_hS : ¬ BohrRecurrent S),
    ∃ r : ℕ, 0 < r ∧ ∃ c : ℕ → Fin r,
      ∀ a d : ℕ, 0 < d → d ∈ S → c (a + d) ≠ c a :=
  @NilBohr.Footnote.no_pairs

open MatrixProduct in
/-- Lemma 3.1, finite product. -/
theorem product_mul_mem :
    ∀ {m : ℕ} {n : Fin m → ℕ} {a : Weights n} (_ha : ∀ s, Monotone (a s))
    {A B : Curves n} (_hA : A ∈ H a) (_hB : B ∈ H a), A * B ∈ H a :=
  @NilBohr.MatrixProduct.mul_mem

open MatrixProduct in
/-- Lemma 3.1, finite product. -/
theorem product_inverse_mem :
    ∀ {m : ℕ} {n : Fin m → ℕ} {a : Weights n} (_ha : ∀ s, Monotone (a s))
    {A : Curves n} (_hA : A ∈ H a), ∃ B ∈ H a, A * B = 1 ∧ B * A = 1 :=
  @NilBohr.MatrixProduct.inverse_mem

open MatrixProduct in
/-- Lemma 3.1, finite product. -/
theorem product_reparam_mem :
    ∀ {m : ℕ} {n : Fin m → ℕ} {a : Weights n} {A : Curves n} (_hA : A ∈ H a) (b q : ℝ),
    reparam A b q ∈ H a :=
  @NilBohr.MatrixProduct.reparam_mem

open MatrixProduct in
/-- Lemma 3.2, finite product. -/
theorem product_rounding_of_common_box :
    ∀ {m : ℕ} {n : Fin m → ℕ} (a : Weights n) (_ha : ∀ s, Monotone (a s)) (D M : ℕ)
    (_hD : ∀ s i j, i < j → a s j - a s i ≤ D) (_hM : D + 2 ≤ M)
    (A : Curves n) (hA : ∀ s, UnitUpper (A s)) (_hdA : ∀ s, DegreeBound (a s) (A s))
    (lo : Coordinate n → ℝ) (ξ : ℝ) (_hξ : 0 ≤ ξ)
    (_hsmall : (2 : ℝ) ^ (D + 1) * ξ < 1)
    (_hbox : ∀ s i j (hij : i < j), ∀ t : ℕ, t < M →
      PaperMatrix.rep (A s) (hA s) t i j ∈
        Set.Icc (lo ⟨s,⟨(i,j),hij⟩⟩) (lo ⟨s,⟨(i,j),hij⟩⟩ + ξ)),
    ∃ C Q : Curves n,
      (∀ s, UnitUpper (C s)) ∧ (∀ s, UnitUpper (Q s)) ∧
      (∀ s, DegreeBound (a s) (C s)) ∧ (∀ s, DegreeBound (a s) (Q s)) ∧
      (∀ s, IntegerValued (C s)) ∧ (∀ s, A s * C s = Q s) ∧
      (∀ s, ∀ t : ℕ, t < M → evalMat (Q s) t = PaperMatrix.rep (A s) (hA s) t) ∧
      ∀ s i j, IsIntegralReal (((a s j - a s i).factorial : ℝ) *
        (C s i j).coeff (a s j - a s i)) :=
  @NilBohr.MatrixProduct.rounding_of_common_box

open MatrixProduct in
/-- Lemma 3.3, finite product. -/
theorem product_isLeast_energy :
    ∀ {m : ℕ} {n : Fin m → ℕ} (A : G n),
    IsLeast (Set.range fun C : Γ n => MatrixProduct.energy (translate A C)) (MatrixProduct.size A) :=
  @NilBohr.MatrixProduct.isLeast_energy

open MatrixProduct in
/-- Lemma 3.3, finite product. -/
theorem product_continuous_size :
    ∀ {m : ℕ} (n : Fin m → ℕ), Continuous (MatrixProduct.size (n := n)) :=
  @NilBohr.MatrixProduct.continuous_size

open MatrixProduct in
/-- Lemma 3.3, finite product. -/
theorem product_size_bounds :
    ∀ {m : ℕ} {n : Fin m → ℕ} (A : G n), 0 ≤ MatrixProduct.size A ∧ MatrixProduct.size A ≤ (ν n : ℝ) / 4 :=
  @NilBohr.MatrixProduct.size_bounds

open MatrixProduct in
/-- Lemma 3.3, finite product. -/
theorem product_size_translate :
    ∀ {m : ℕ} {n : Fin m → ℕ} (A : G n) (C : Γ n), MatrixProduct.size (translate A C) = MatrixProduct.size A :=
  @NilBohr.MatrixProduct.size_translate

open MatrixProduct in
/-- Lemma 3.3, finite product. -/
theorem product_finite_minimizers :
    ∀ {m : ℕ} {n : Fin m → ℕ} (K : Set (G n)) (_hK : IsCompact K),
    Set.Finite {C : Γ n | ∃ A ∈ K, MatrixProduct.size A = MatrixProduct.energy (translate A C)} :=
  @NilBohr.MatrixProduct.finite_minimizers

open MatrixProduct in
/-- Lemma 3.4, finite product. -/
theorem product_size_varies :
    ∀ {m : ℕ} {n : Fin m → ℕ} (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s))
    {u v : ℝ} (_huv : curve Q hQ u ≠ curve Q hQ v) {a b : ℝ} (_hab : a < b),
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, MatrixProduct.size (curve Q hQ s) ≠ MatrixProduct.size (curve Q hQ t) :=
  @NilBohr.MatrixProduct.size_varies

open MatrixProduct in
/-- Lemma 3.5, finite product. -/
theorem product_uniform_sampling :
    ∀ {m : ℕ} (n : Fin m → ℕ) (D r : ℕ) (_hr : 1 ≤ r),
    ∃ h > (0 : ℝ), ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ Q : Curves n, ∀ hQ : ∀ s, UnitUpper (Q s),
      Degrees Q D →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖entries (curve Q hQ t)‖ ≤ 1) →
      ‖entries (curve Q hQ 1) - entries (curve Q hQ 0)‖ = 1 / 4 →
      ∀ T : ℝ, T₀ ≤ T → ∀ c : ℕ, c < r →
        ∃ j : ℕ, j ≤ Nat.floor T ∧
          Int.floor (MatrixProduct.size (curve Q hQ ((j : ℝ) / T)) / h) % (r : ℤ) = c :=
  @NilBohr.MatrixProduct.uniform_sampling

open MatrixProduct in
/-- Lemma 3.5, finite product. -/
theorem product_coefficient_bound :
    ∀ {m : ℕ} (n : Fin m → ℕ) (D r : ℕ) (_hr : 1 ≤ r),
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ Q : Curves n, ∀ hQ : ∀ s, UnitUpper (Q s), Degrees Q D → ∀ J : ℝ, 0 < J →
        (∀ k : ℕ, k < M → ∀ s i j, i < j → |evalMat (Q s) k i j| ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (MatrixProduct.size (curve Q hQ j) / h) % (r : ℤ) ≠ c) →
          ∀ s i j, i < j → ∀ w : ℕ, 0 < w → (Q s i j).natDegree ≤ w →
            |(Q s i j).coeff w| ≤
              ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4) / J ^ w :=
  @NilBohr.MatrixProduct.coefficient_bound

open MatrixProduct in
/-- Proposition 3.7, finite product. -/
theorem product_proposition_3_7 :
    ∀ {m : ℕ} (n : Fin m → ℕ) (D r : ℕ) (_hr : 1 ≤ r),
    ∃ W : ℕ, 0 < W ∧ 0 < dilation D W ∧ ∃ h > (0 : ℝ),
      ∀ a : Weights n, (∀ s, StrictMono (a s)) → (∀ s i j, i < j → a s j - a s i ≤ D) →
      ∀ A : Curves n, ∀ hA : ∀ s, UnitUpper (A s), (∀ s, DegreeBound (a s) (A s)) →
      ∀ k : ℕ, 4 * W + 2 ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (MatrixProduct.size (curve A hA j) / h) % (r : ℤ) ≠ c) →
      ∃ γ : Γ n, ∃ E : G n,
        (∀ s, dilate (a s) (dilation D W : ℝ) (extract (a s) (A s)) * (γ s).val =
          (E s).val) ∧
        ∀ s i j, i < j → let w := a s j - a s i; |(E s).val i j| ≤
            (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)) *
              (2 * (dilation D W : ℝ)) ^ w / (k : ℝ) ^ w :=
  @NilBohr.MatrixProduct.proposition_3_7

end Submission
end NilBohr
