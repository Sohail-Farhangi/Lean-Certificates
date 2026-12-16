module

public import NilBohr.FiniteDifferences
public import NilBohr.WeightedMatrices

/-!
# Polynomial rounding for upper unitriangular matrices

This file supplies the triangular induction in Lemma 3.2. The input includes
integer unitriangular corrections at the sampled times; the separate existence
of a chosen fundamental-domain representative is not assumed as an axiom.
-/

@[expose] public section

noncomputable section

namespace NilBohr.PolynomialRounding

open Polynomial Matrix WeightedMatrices
open scoped BigOperators

variable {n : ℕ}

def UnitUpper {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  Upper A ∧ ∀ i, A i i = 1

def evalMat (A : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => (A i j).eval t

def IntegralMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, IsIntegralReal (A i j)

def IntegerValued (A : Matrix (Fin n) (Fin n) ℝ[X]) : Prop :=
  ∀ z : ℤ, IntegralMatrix (evalMat A (z : ℝ))

@[simp] theorem evalMat_mul (A B : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    evalMat (A * B) t = evalMat A t * evalMat B t := by
  ext i j
  simp [evalMat, Matrix.mul_apply, Polynomial.eval_finsetSum]

theorem unitUpper_one {R : Type*} [Semiring R] :
    UnitUpper (1 : Matrix (Fin n) (Fin n) R) := by
  constructor
  · intro i j hji
    simp [ne_of_gt hji]
  · intro i
    simp

theorem unitUpper_evalMat (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (t : ℝ) : UnitUpper (evalMat A t) := by
  constructor
  · intro i j hji
    simp [evalMat, hA.1 i j hji]
  · intro i
    simp [evalMat, hA.2 i]

theorem unitUpper_mul {R : Type*} [Semiring R]
    (A B : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) (hB : UnitUpper B) :
    UnitUpper (A * B) := by
  refine ⟨upper_mul A B hA.1 hB.1, ?_⟩
  intro i
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [hA.2 i, hB.2 i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hki | hik
    · simp [hA.1 i k hki]
    · simp [hB.1 k i hik]
  · simp

theorem degreeBound_one (a : Fin n → ℕ) :
    DegreeBound a (1 : Matrix (Fin n) (Fin n) ℝ[X]) := by
  intro i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem integerValued_one :
    IntegerValued (1 : Matrix (Fin n) (Fin n) ℝ[X]) := by
  intro z i j
  by_cases hij : i = j
  · simpa [evalMat, Matrix.one_apply, hij] using IsIntegralReal.intCast (1 : ℤ)
  · simpa [evalMat, Matrix.one_apply, hij] using IsIntegralReal.zero

/-- All coordinates other than the current one only use later rows in a fixed
column. This is the algebraic reason the rounding induction is triangular. -/
theorem mul_entry_sub_eq (A B C : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (i j : Fin n)
    (hmatch : ∀ k, i < k → B k j = C k j) :
    (A * B) i j - B i j = (A * C) i j - C i j := by
  have hdiff : (A * B) i j - (A * C) i j = B i j - C i j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [hA.2 i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hki | hik
      · simp [hA.1 i k hki]
      · simp [hmatch k hik]
    · simp
  linarith

/-- One entry of a new row can be rounded once all later rows have been
rounded. The correction produced here is integer-valued at every integer,
not merely on the original finite sampling interval. -/
theorem round_entry (a : Fin n → ℕ) (ha : Monotone a)
    (A C : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (hC : UnitUpper C)
    (hdA : DegreeBound a A) (hdC : DegreeBound a C)
    (M : ℕ) (Λ R : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hΛ : ∀ t < M, IntegralMatrix (Λ (t : ℝ)))
    (hprod : ∀ t < M, evalMat A (t : ℝ) * Λ (t : ℝ) = R (t : ℝ))
    (i j : Fin n) (hM : a j - a i < M) (lo ξ : ℝ)
    (hbox : ∀ t < M, R (t : ℝ) i j ∈ Set.Icc lo (lo + ξ))
    (hsmall : (2 : ℝ) ^ (a j - a i + 1) * ξ < 1)
    (hmatch : ∀ k, i < k → ∀ t < M,
      (C k j).eval (t : ℝ) = Λ (t : ℝ) k j) :
    ∃ c : ℝ[X], c.natDegree ≤ a j - a i ∧
      (∀ z : ℤ, IsIntegralReal (c.eval (z : ℝ))) ∧
      ∀ t < M, c.eval (t : ℝ) = Λ (t : ℝ) i j := by
  let p := (A * C) i j - C i j
  have hp : p.natDegree ≤ a j - a i :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (degreeBound_mul a ha A C hA.1 hC.1 hdA hdC i j) (hdC i j))
  have herror : ∀ t < M,
      R (t : ℝ) i j - p.eval (t : ℝ) = Λ (t : ℝ) i j := by
    intro t ht
    have hsplit := mul_entry_sub_eq (evalMat A (t : ℝ))
      (evalMat C (t : ℝ)) (Λ (t : ℝ)) (unitUpper_evalMat A hA _) i j
      (fun k hik => hmatch k hik t ht)
    rw [← evalMat_mul, hprod t ht] at hsplit
    simp only [evalMat] at hsplit
    simp only [p, Polynomial.eval_sub]
    linarith
  obtain ⟨q, c, _, hc, hpq, hq, hcint, _⟩ :=
    scalar_polynomial_rounding p (a j - a i) M hp hM
      (fun x => R x i j) lo ξ
      (by intro t ht; rw [herror t ht]; exact hΛ t ht i j) hbox hsmall
  refine ⟨c, hc, hcint, ?_⟩
  intro t ht
  have heval := congrArg (fun f : ℝ[X] => f.eval (t : ℝ)) hpq
  simp only [Polynomial.eval_add, hq t ht] at heval
  linarith [herror t ht]

/-- Finite integer corrections are the samples of a globally integer-valued
unitriangular polynomial matrix. The proof proceeds upwards through rows,
equivalently following the triangular dependency order of the entries. -/
theorem polynomial_correction (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (hdA : DegreeBound a A)
    (M : ℕ) (Λ R : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hunit : ∀ t < M, UnitUpper (Λ (t : ℝ)))
    (hint : ∀ t < M, IntegralMatrix (Λ (t : ℝ)))
    (hprod : ∀ t < M, evalMat A (t : ℝ) * Λ (t : ℝ) = R (t : ℝ))
    (lo : Matrix (Fin n) (Fin n) ℝ) (ξ : ℝ)
    (hM : ∀ i j, i < j → a j - a i < M)
    (hbox : ∀ i j, i < j → ∀ t < M,
      R (t : ℝ) i j ∈ Set.Icc (lo i j) (lo i j + ξ))
    (hsmall : ∀ i j, i < j → (2 : ℝ) ^ (a j - a i + 1) * ξ < 1) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ DegreeBound a C ∧ IntegerValued C ∧
      ∀ t < M, evalMat C (t : ℝ) = Λ (t : ℝ) := by
  classical
  have hstage : ∀ g : ℕ, ∃ C : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ DegreeBound a C ∧ IntegerValued C ∧
      ∀ t < M, ∀ i j : Fin n, n ≤ i.val + g →
        (C i j).eval (t : ℝ) = Λ (t : ℝ) i j := by
    intro g
    induction g with
    | zero =>
      refine ⟨1, unitUpper_one, degreeBound_one a, integerValued_one, ?_⟩
      intro t ht i j hrow
      have hi := i.isLt
      omega
    | succ g ih =>
      obtain ⟨C, hC, hdC, hiC, hmC⟩ := ih
      have hnew : ∀ i j : Fin n, n ≤ i.val + (g + 1) → i < j →
          ∃ c : ℝ[X], c.natDegree ≤ a j - a i ∧
            (∀ z : ℤ, IsIntegralReal (c.eval (z : ℝ))) ∧
            ∀ t < M, c.eval (t : ℝ) = Λ (t : ℝ) i j := by
        intro i j hrow hij
        apply round_entry a ha A C hA hC hdA hdC M Λ R hint hprod i j
          (hM i j hij) (lo i j) ξ (hbox i j hij) (hsmall i j hij)
        intro k hik t ht
        apply hmC t ht k j
        have hik' : i.val < k.val := hik
        omega
      choose c hcdegree hcint hcsample using hnew
      let C' : Matrix (Fin n) (Fin n) ℝ[X] := fun i j =>
        if hrow : n ≤ i.val + (g + 1) then
          if hij : i < j then c i j hrow hij else C i j
        else C i j
      refine ⟨C', ?_, ?_, ?_, ?_⟩
      · constructor
        · intro i j hji
          dsimp [C']
          split_ifs with hrow hij
          · exact (lt_asymm hij hji).elim
          · exact hC.1 i j hji
          · exact hC.1 i j hji
        · intro i
          simp [C', hC.2 i]
      · intro i j
        dsimp [C']
        split_ifs with hrow hij
        · exact hcdegree i j hrow hij
        · exact hdC i j
        · exact hdC i j
      · intro z i j
        change IsIntegralReal ((C' i j).eval (z : ℝ))
        dsimp [C']
        split_ifs with hrow hij
        · exact hcint i j hrow hij z
        · exact hiC z i j
        · exact hiC z i j
      · intro t ht i j hrow
        dsimp [C']
        rw [dite_eq_left hrow]
        by_cases hij : i < j
        · rw [dite_eq_left hij]
          exact hcsample i j hrow hij t ht
        · rw [dite_eq_right hij]
          rcases lt_or_eq_of_le (le_of_not_gt hij) with hji | hji
          · simp [hC.1 i j hji, (hunit t ht).1 i j hji]
          · subst j
            simp [hC.2 i, (hunit t ht).2 i]
  obtain ⟨C, hC, hdC, hiC, hmC⟩ := hstage n
  refine ⟨C, hC, hdC, hiC, ?_⟩
  intro t ht
  ext i j
  exact hmC t ht i j (by omega)

/-- The matrix polynomial-rounding conclusion of Lemma 3.2, with sampled
integer corrections supplied explicitly. Both polynomial matrices retain
the weighted degree bounds; the correction is integer-valued on all of `ℤ`.
The last clause records the factorial denominator bound for its extracted
weighted coefficients. -/
theorem polynomial_rounding (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (hdA : DegreeBound a A)
    (M : ℕ) (Λ R : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hunit : ∀ t < M, UnitUpper (Λ (t : ℝ)))
    (hint : ∀ t < M, IntegralMatrix (Λ (t : ℝ)))
    (hprod : ∀ t < M, evalMat A (t : ℝ) * Λ (t : ℝ) = R (t : ℝ))
    (lo : Matrix (Fin n) (Fin n) ℝ) (ξ : ℝ)
    (hM : ∀ i j, i < j → a j - a i < M)
    (hbox : ∀ i j, i < j → ∀ t < M,
      R (t : ℝ) i j ∈ Set.Icc (lo i j) (lo i j + ξ))
    (hsmall : ∀ i j, i < j → (2 : ℝ) ^ (a j - a i + 1) * ξ < 1) :
    ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
      IntegerValued C ∧ A * C = Q ∧
      (∀ t < M, evalMat C (t : ℝ) = Λ (t : ℝ)) ∧
      (∀ t < M, evalMat Q (t : ℝ) = R (t : ℝ)) ∧
      ∀ i j, IsIntegralReal (((a j - a i).factorial : ℝ) *
        (C i j).coeff (a j - a i)) := by
  obtain ⟨C, hC, hdC, hiC, hmC⟩ :=
    polynomial_correction a ha A hA hdA M Λ R hunit hint hprod lo ξ hM hbox hsmall
  refine ⟨C, A * C, hC, unitUpper_mul A C hA hC, hdC,
    degreeBound_mul a ha A C hA.1 hC.1 hdA hdC, hiC, rfl, hmC, ?_, ?_⟩
  · intro t ht
    rw [evalMat_mul, hmC t ht, hprod t ht]
  · intro i j
    apply factorial_mul_coeff_integral (C i j) (a j - a i) (hdC i j)
    intro k hk
    simpa only [evalMat, Int.cast_natCast] using hiC (k : ℤ) i j

end NilBohr.PolynomialRounding
