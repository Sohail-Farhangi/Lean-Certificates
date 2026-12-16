module

public import NilBohr.NilCoordinates
public import NilBohr.MainTheorem

/-!
# Recovering arithmetic neighborhoods from dilated matrix orbits

The only dynamical input here is a minimal orbit representation of the real
sequence given by the size of a weighted dilation. The pointwise model uses
direct decoding near size zero. For the multiple model we predilate the
matrix and apply Proposition 3.7 to a segment of the orbit inside the first
open shell. The two models may use different matrices and different systems.
-/

@[expose] public section
noncomputable section

namespace NilBohr.ReverseModels

open ProLimits NilSystems TopologicalReturnTimes SizeFunction
open WeightedMatrices PolynomialRounding FamilyEncoding PrincipalIntervals
open UniformMatrixApproximation MatrixOrbitColoring BoundedStepRounding
open TopologicalSpace Polynomial

/-- Dynamical realization of just the scalar sequence of sizes, for a single
weighted dilation of a fixed upper unitriangular matrix. The hypothesis does
not mention recurrence, integer approximation, or return sets. -/
def OrbitInput (K : SystemClass) : Prop :=
  ∀ n : ℕ, ∀ a : Fin n → ℕ, StrictMono a →
    ∀ B : Matrix (Fin n) (Fin n) ℝ, UnitUpper B →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
        K X T ∧ ForwardMinimal T ∧ ∃ (x : X) (F : X → ℝ), Continuous F ∧
          ∀ d : ℕ, F (T^[d] x) = size (dilate a (d : ℝ) B)

variable {K : SystemClass} {m n : ℕ}

theorem dilate_zero (a : Fin n → ℕ) (ha : StrictMono a)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : UnitUpper B) : dilate a 0 B = 1 := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [dilate, h.ne, zero_pow (Nat.sub_pos_of_lt (ha h)).ne']
  · simp [dilate, hB.2 i]
  · simp [dilate, h.ne', hB.1 i j h]

/-- One common test matrix. Small entries after a single integer correction
force all of the prescribed estimates simultaneously. -/
theorem encoded_matrix_bound {D : ℕ} (P : Fin m → SpecialGP) (hD : ∀ i, (P i).degree ≤ D) :
    ∃ n : ℕ, n ≤ m * (D + 1) ∧ ∃ (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      StrictMono a ∧ (∀ i, a i ≤ m * (D + 1)) ∧ UnitUpper B ∧
      ∀ (d : ℕ) (ε : ℝ), 0 < d → ∀ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ → IntegralMatrix γ → dilate a (d : ℝ) B * γ = E →
        (∀ i j, i < j → |E i j| < min (1 / 2) ε) → d ∈ specialNeighborhood P ε := by
  obtain ⟨N, hN, a, ha, habound, A, hA, _, hblocks⟩ := family_encoding m D P hD
  refine ⟨N, hN, a, extract a A, ha, habound,
    LeadingCoefficientControl.unitUpper_extract _ _ hA, ?_⟩
  intro d ε hd γ E hγ hiγ hprod hsmall
  refine ⟨hd, fun v => ?_⟩
  obtain ⟨b, hb, hblock, hweight⟩ := hblocks v
  let γ' := restrict b hb γ
  let E' := restrict b hb E
  have hγ' : UnitUpper γ' := unitUpper_restrict b hb γ hγ
  have hiγ' : IntegralMatrix γ' := integral_restrict b hb γ hiγ
  have hband : MatrixDecoding.band ((P v).monomialVector (d : ℝ)) * γ' = E' := by
    have heq := congrArg (restrict b hb) hprod
    rw [restrict_mul b hb _ γ
      (LeadingCoefficientControl.upper_dilate a _ _
        (LeadingCoefficientControl.upper_extract a A hA.1)) hγ.1] at heq
    rw [restrict_dilate_extract_eq b hb a (P v).cumulativeWeights hweight,
      hblock, (P v).dilate_extract_polynomialMatrix] at heq
    exact heq
  have hsmall' : ∀ i : Fin ((P v).extraDepth + 1),
      |E' i.castSucc (Fin.last ((P v).extraDepth + 1))| < 1 / 2 := by
    intro i
    exact (lt_min_iff.mp (hsmall _ _
      (inclusion_strictMono b hb (Fin.castSucc_lt_last i)))).1
  rw [(P v).decoding_of_integral_correction (d : ℝ) γ' E' hγ' hiγ' hband hsmall']
  have htop : (0 : Fin ((P v).extraDepth + 2)) < Fin.last ((P v).extraDepth + 1) := by
    change 0 < (P v).extraDepth + 1
    omega
  exact (lt_min_iff.mp (hsmall _ _ (inclusion_strictMono b hb htop))).2

/-- A version using an unspecified common bound on all weight differences. -/
theorem encoded_matrix (P : Fin m → SpecialGP) :
    ∃ (n D : ℕ) (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      StrictMono a ∧ (∀ i j, i < j → a j - a i ≤ D) ∧ UnitUpper B ∧
      ∀ (d : ℕ) (ε : ℝ), 0 < d → ∀ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ → IntegralMatrix γ → dilate a (d : ℝ) B * γ = E →
        (∀ i j, i < j → |E i j| < min (1 / 2) ε) → d ∈ specialNeighborhood P ε := by
  let D := Finset.univ.sup fun i => (P i).degree
  have hD (i : Fin m) : (P i).degree ≤ D := Finset.le_sup (f := fun i => (P i).degree)
    (Finset.mem_univ i)
  obtain ⟨N, _, a, B, ha, habound, hB, hdecode⟩ := encoded_matrix_bound P hD
  exact ⟨N, m * (D + 1), a, B, ha, fun i j _ => (Nat.sub_le _ _).trans (habound j),
    hB, hdecode⟩

/-- Any sufficiently small value of the scalar observable gives a small
entrywise residual by taking a minimizing lattice correction. -/
theorem correction_of_small_size (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : size A < δ ^ 2) :
    ∃ γ : Matrix (Fin n) (Fin n) ℝ, UnitUpper γ ∧ IntegralMatrix γ ∧
      ∀ i j, i < j → |(A * γ) i j| < δ := by
  obtain ⟨C, hc⟩ := exists_minimizer A hA
  refine ⟨C.val, C.property.1, C.property.2, ?_⟩
  intro i j hij
  have h := entry_sq_le_energy (A * C.val) i j hij
  rw [← hc] at h
  nlinarith [sq_abs ((A * C.val) i j), abs_nonneg ((A * C.val) i j)]

/-- A local point-return model for each simultaneous arithmetic neighborhood. -/
theorem point_models (h : OrbitInput K) : HasPointModels K := by
  intro m _ P ε hε
  obtain ⟨n, _, a, B, ha, _, hB, hdecode⟩ := encoded_matrix P
  obtain ⟨X, t, c, b, ne, T, hK, hT, x, F, hF, horb⟩ := h n a ha B hB
  let δ := min (1 / 2 : ℝ) ε
  have hδ : 0 < δ := lt_min (by norm_num) hε
  have hf0 : F x = 0 := by
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, dilate_zero a ha B hB,
      size_one] using horb 0
  refine ⟨X, t, c, b, ne, T, hK, hT, x, F ⁻¹' Set.Iio (δ^2), isOpen_Iio.preimage hF,
    show F x < δ^2 from hf0.trans_lt (pow_pos hδ _), ?_⟩
  rintro d ⟨hd, hdx⟩
  change F (T^[d] x) < δ^2 at hdx
  rw [horb] at hdx
  obtain ⟨γ, hγ, hiγ, hsmall⟩ := correction_of_small_size _
    (LeadingCoefficientControl.unitUpper_dilate a _ _ hB) hδ hdx
  exact hdecode d ε hd γ _ hγ hiγ rfl hsmall

/-- Express a weighted dilation as a polynomial matrix with its given
top-weight coefficients. -/
def polynomialLift (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  fun i j => Polynomial.C (B i j) * Polynomial.X ^ (a j - a i)

theorem lift_unitUpper (a : Fin n → ℕ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : UnitUpper B) :
    UnitUpper (polynomialLift a B) := by
  constructor
  · intro i j hji
    simp [polynomialLift, hB.1 i j hji]
  · intro i
    simp [polynomialLift, hB.2 i]

theorem lift_degreeBound (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    DegreeBound a (polynomialLift a B) := by
  intro i j
  exact (Polynomial.natDegree_mul_le.trans
    (by simp only [natDegree_C, natDegree_X_pow, zero_add, le_refl] :
      (Polynomial.C (B i j)).natDegree +
        (Polynomial.X ^ (a j - a i) : ℝ[X]).natDegree ≤ a j - a i))

theorem lift_extract (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    extract a (polynomialLift a B) = B := by
  ext i j
  simp [extract, polynomialLift, Polynomial.coeff_C_mul]

theorem lift_eval (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    evalMat (polynomialLift a B) t = dilate a t B := by
  ext i j
  simp only [evalMat, polynomialLift, dilate, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_comm _ _

/-- The first open shell of the predilated sequence determines a multiple
return test. Every sufficiently long segment lying in the shell gives
the same small correction as in the pointwise argument. -/
theorem open_shell (a : Fin n → ℕ) (ha : StrictMono a) (D : ℕ)
    (hD : ∀ i j, i < j → a j - a i ≤ D)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : UnitUpper B)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (B' : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (ℓ : ℕ),
      UnitUpper B' ∧ 0 < h ∧ 0 < ℓ ∧
      ∀ b d : ℕ, 0 < d →
        (∀ j : ℕ, j ≤ ℓ → size (dilate a ((b + j*d : ℕ) : ℝ) B') < h) →
        ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
          UnitUpper γ ∧ IntegralMatrix γ ∧ dilate a (d : ℝ) B * γ = E ∧
          ∀ i j, i < j → |E i j| < δ := by
  obtain ⟨L, hL, h, hh, k₀, hk₀, C, hC, happrox⟩ :=
    uniform_matrix_approximation_common_constant (n := n) D 2 (by decide)
  obtain ⟨t, ht⟩ := exists_nat_gt (C / δ)
  let ℓ := k₀ + t
  let B' := dilate a (L : ℝ)⁻¹ B
  have hB' : UnitUpper B' := LeadingCoefficientControl.unitUpper_dilate _ _ _ hB
  refine ⟨B', h, ℓ, hB', hh, by unfold ℓ; omega, ?_⟩
  intro b d hd hsmall
  let M := polynomialLift a B'
  let A := affine M (b : ℝ) (d : ℝ)
  have hA : UnitUpper A := unitUpper_affine M (lift_unitUpper _ _ hB') _ _
  have hdeg : DegreeBound a A := degreeBound_affine a M (lift_degreeBound _ _) _ _
  have homit : ∀ j : ℕ, j < ℓ+1 →
      ⌊size (evalMat A (j : ℝ)) / h⌋ % (2 : ℤ) ≠ ((1 : ℕ) : ℤ) := by
    intro j hj
    have hj' : size (evalMat A (j : ℝ)) < h := by
      simpa only [A, M, evalMat_affine, lift_eval, Nat.cast_add,
        Nat.cast_mul, mul_comm (d : ℝ) (j : ℝ)] using hsmall j (Nat.le_of_lt_succ hj)
    rw [Int.floor_eq_zero_iff.mpr ⟨div_nonneg (size_nonneg _) hh.le, (div_lt_one hh).mpr hj'⟩]
    norm_num
  have hk : k₀ ≤ ℓ+1 := by unfold ℓ; omega
  obtain ⟨γ, E, hγ, hiγ, _, he, hb⟩ := happrox a ha hD A hA hdeg (ℓ+1) hk
    1 (by decide) homit
  refine ⟨γ, E, hγ, hiγ, ?_, ?_⟩
  · have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have hscale : (L : ℝ) * (d : ℝ) * (L : ℝ)⁻¹ = d := by field_simp
    unfold A M at he
    rw [extract_affine a _ (lift_degreeBound _ _) _ _ hd', lift_extract] at he
    unfold B' at he
    rwa [dilate_dilate, dilate_dilate, hscale] at he
  · intro i j hij
    exact (hb i j hij).trans_lt (polynomial_decay_lt hC hδ (hk₀.trans hk)
      (Nat.sub_pos_of_lt (ha hij))
      (ht.trans_le (by exact_mod_cast (show t ≤ ℓ+1 by unfold ℓ; omega))))

/-- A finite return segment in an open set can also be witnessed starting
on any prescribed dense positive orbit. -/
theorem segment_on_orbit {X : Type} [TopologicalSpace X] (T : X ≃ₜ X)
    (hT : ForwardMinimal T) (x : X) (U : Set X) (hU : IsOpen U)
    {ℓ d : ℕ} (hd : d ∈ multipleReturns T U ℓ) :
    ∃ b : ℕ, ∀ j : ℕ, j ≤ ℓ → T^[b + j*d] x ∈ U := by
  obtain ⟨_, y, hy⟩ := hd
  let W := ⋂ j ∈ Finset.range (ℓ+1), ((T : X → X)^[j*d]) ⁻¹' U
  have hw : IsOpen W := isOpen_biInter_finset fun j _ =>
    hU.preimage (T.continuous.iterate _)
  have hwy : y ∈ W := Set.mem_iInter₂.mpr fun j hj =>
    hy j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨b, _, hb⟩ := hT x W hw ⟨y, hwy⟩
  refine ⟨b, ?_⟩
  intro j hj
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Set.mem_iInter₂.mp hb j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Local multiple-return models, using just the scalar observation on
a predilated orbit and the open shell from Proposition 3.7. -/
theorem multiple_models (h : OrbitInput K) : HasMultipleModels K := by
  intro m _ P ε hε
  obtain ⟨n, D, a, B, ha, hD, hB, hdecode⟩ := encoded_matrix P
  obtain ⟨B', r, ℓ, hB', hr, hℓ, hshell⟩ :=
    open_shell a ha D hD B hB (min (1/2) ε) (lt_min (by norm_num) hε)
  obtain ⟨X, t, c, b, ne, T, hK, hT, x, F, hF, horb⟩ := h n a ha B' hB'
  have hf0 : F x = 0 := by
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, dilate_zero a ha B' hB',
      size_one] using horb 0
  let U := F ⁻¹' Set.Iio r
  have hU : IsOpen U := isOpen_Iio.preimage hF
  refine ⟨X, t, c, b, ne, T, hK, hT, U, ℓ, hU,
    ⟨x, show F x < r from hf0.trans_lt hr⟩, hℓ, ?_⟩
  intro d hd
  obtain ⟨a₀, ha₀⟩ := segment_on_orbit T hT x U hU hd
  have hseg (j : ℕ) (hj : j ≤ ℓ) : size (dilate a ((a₀ + j*d : ℕ) : ℝ) B') < r := by
    rw [← horb]
    exact ha₀ j hj
  obtain ⟨γ, E, hγ, hiγ, he, hsmall⟩ := hshell _ d hd.1 hseg
  exact hdecode _ _ hd.1 γ E hγ hiγ he hsmall

/-- Both directions of Proposition 4.2 from explicit geometric input only. -/
theorem proposition_4_2_of_coordinates (hc : CoordinateInput) (ho : OrbitInput IsNil)
    (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  nil_proposition_4_2 (theorem41_of_coordinates hc) (point_models ho) (multiple_models ho) S

end NilBohr.ReverseModels
