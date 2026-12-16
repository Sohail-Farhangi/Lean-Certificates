module

public import NilBohr.LastColumn
public import NilBohr.Definitions
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Matrix form of last-column decoding (Lemma 3.8)

The band matrix has first superdiagonal `-x₁,...,-x_(n-1),+x_n`.
The proof reduces its exact matrix-product formula to the already checked
scalar downward induction. Only the last diagonal entry of the integer
matrix is needed; therefore the result applies in particular to every
upper-unitriangular integer correction.
-/

@[expose] public section

noncomputable section

namespace NilBohr.MatrixDecoding

open Matrix
open scoped BigOperators

/-- The signed first-superdiagonal coefficient in the paper's band matrix. -/
def edge {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.succ = Fin.last n then x i else -x i

/-- The band matrix in (3.32), with identity diagonal. -/
def band {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.lastCases (if j = Fin.last n then 1 else 0)
    (fun k => (if j = k.castSucc then 1 else 0) +
      (if j = k.succ then edge x k else 0)) i

/-- Entrywise inclusion of integer matrices into real matrices. -/
def realMatrix {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (γ i j : ℝ)

theorem band_mul_last_entry {n : ℕ} (x : Fin n → ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin n) :
    (band x * A) i.castSucc (Fin.last n) =
      A i.castSucc (Fin.last n) + edge x i * A i.succ (Fin.last n) := by
  classical
  simp [Matrix.mul_apply, band, add_mul, Finset.sum_add_distrib]

private theorem headD_ofFn_with_terminal {n : ℕ} (z : Fin (n + 1) → ℤ)
    (hz : z (Fin.last n) = -1) :
    (List.ofFn fun i : Fin n => z i.castSucc).headD (-1) = z 0 := by
  cases n with
  | zero => simpa using hz.symm
  | succ n => simp [List.ofFn_succ]

/-- Convert finite indexed recurrences to the list form of `Decodes`. -/
theorem decodes_of_indexed_recurrence {n : ℕ} (x e : Fin n → ℝ)
    (z : Fin (n + 1) → ℤ) (hz : z (Fin.last n) = -1)
    (hrec : ∀ i : Fin n,
      e i = (z i.castSucc : ℝ) - x i * (z i.succ : ℝ))
    (hcenter : ∀ i : Fin n, -(1 / 2 : ℝ) ≤ e i ∧ e i < 1 / 2) :
    LastColumn.Decodes (List.ofFn x)
      (List.ofFn fun i : Fin n => z i.castSucc) (List.ofFn e) := by
  induction n with
  | zero => simp [LastColumn.Decodes]
  | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      change LastColumn.Decodes (List.ofFn fun i : Fin n => x i.succ)
        (List.ofFn fun i : Fin n => z i.succ.castSucc)
        (List.ofFn fun i : Fin n => e i.succ) ∧ _
      have hztail : (fun i : Fin (n + 1) => z i.succ) (Fin.last n) = -1 := by
        simpa using hz
      refine ⟨?_, ?_, (hcenter 0).1, (hcenter 0).2⟩
      · apply ih (fun i => x i.succ) (fun i => e i.succ)
          (fun i => z i.succ) hztail
        · intro i
          simpa using hrec i.succ
        · intro i
          exact hcenter i.succ
      · have hhead := headD_ofFn_with_terminal (fun i : Fin (n + 1) => z i.succ) hztail
        simp only [Fin.castSucc_succ]
        rw [hhead]
        exact hrec 0

/-- The exact matrix hypotheses imply the scalar decoding recurrence. -/
theorem decodes_of_band_product {n : ℕ} (x : Fin n → ℝ)
    (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : γ (Fin.last n) (Fin.last n) = 1)
    (hprod : band x * realMatrix γ = E)
    (hcenter : ∀ i : Fin n,
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last n) ∧
        E i.castSucc (Fin.last n) < 1 / 2) :
    LastColumn.Decodes (List.ofFn x)
      (List.ofFn fun i : Fin n => γ i.castSucc (Fin.last n))
      (List.ofFn fun i : Fin n => E i.castSucc (Fin.last n)) := by
  classical
  let z : Fin (n + 1) → ℤ := fun j =>
    if j = Fin.last n then -1 else γ j (Fin.last n)
  have hz : z (Fin.last n) = -1 := by simp [z]
  have hzcast : ∀ i : Fin n, z i.castSucc = γ i.castSucc (Fin.last n) := by
    intro i
    simp [z]
  have hrec : ∀ i : Fin n, E i.castSucc (Fin.last n) =
      (z i.castSucc : ℝ) - x i * (z i.succ : ℝ) := by
    intro i
    have he := band_mul_last_entry x (realMatrix γ) i
    rw [hprod] at he
    simp only [realMatrix] at he
    rw [hzcast]
    by_cases hi : i.succ = Fin.last n
    · simp [edge, hi, hdiag] at he
      simp [z, hi]
      linarith
    · simp [edge, hi] at he
      simp [z, hi]
      linarith
  have h := decodes_of_indexed_recurrence x
    (fun i => E i.castSucc (Fin.last n)) z hz hrec hcenter
  simpa only [hzcast] using h

/-- Lemma 3.8 for a genuine matrix product, rather than a postulated scalar
recurrence. `γ` may be any integer matrix with last diagonal entry one. -/
theorem matrix_last_column_decoding {n : ℕ} (x : Fin (n + 1) → ℝ)
    (γ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (hdiag : γ (Fin.last (n + 1)) (Fin.last (n + 1)) = 1)
    (hprod : band x * realMatrix γ = E)
    (hcenter : ∀ i : Fin (n + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (n + 1)) ∧
        E i.castSucc (Fin.last (n + 1)) < 1 / 2) :
    LastColumn.nested (List.ofFn x) + (γ 0 (Fin.last (n + 1)) : ℝ) =
        E 0 (Fin.last (n + 1)) ∧
      integerDistance (LastColumn.nested (List.ofFn x)) =
        |E 0 (Fin.last (n + 1))| := by
  have h := decodes_of_band_product x γ E hdiag hprod hcenter
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ] at h
  have hdecode := LastColumn.decoding_residual _ _ _ _ _ _ h
  simpa only [← List.ofFn_succ, Fin.castSucc_zero, integerDistance] using hdecode

end NilBohr.MatrixDecoding

namespace NilBohr.SpecialGP

/-- One less than the depth, so the coefficient vector always has nonzero length. -/
def extraDepth : SpecialGP → ℕ
  | atom _ _ _ => 0
  | nest _ _ _ tail => tail.extraDepth + 1

/-- Evaluate each unrounded monomial entering the nested expression. -/
def monomialVector : (P : SpecialGP) → ℝ → Fin (P.extraDepth + 1) → ℝ
  | atom a w _, t => fun _ => a * t ^ w
  | nest a w _ tail, t => Fin.cons (a * t ^ w) (tail.monomialVector t)

theorem nested_monomialVector (P : SpecialGP) (t : ℝ) :
    LastColumn.nested (List.ofFn (P.monomialVector t)) = P.eval t := by
  induction P with
  | atom a w hw => simp [monomialVector, extraDepth, List.ofFn_succ, eval]
  | nest a w hw tail ih =>
      change LastColumn.nested
        (List.ofFn (Fin.cons (a * t ^ w) (tail.monomialVector t))) =
          a * t ^ w * (round (tail.eval t) : ℝ)
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, LastColumn.nested, ih]

/-- The last-column decoder recovers the actual special generalized polynomial
evaluation, using the expression's prescribed rounding convention. -/
theorem matrix_decoding (P : SpecialGP) (t : ℝ)
    (γ : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℤ)
    (E : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℝ)
    (hdiag : γ (Fin.last (P.extraDepth + 1)) (Fin.last (P.extraDepth + 1)) = 1)
    (hprod : MatrixDecoding.band (P.monomialVector t) *
      MatrixDecoding.realMatrix γ = E)
    (hcenter : ∀ i : Fin (P.extraDepth + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (P.extraDepth + 1)) ∧
        E i.castSucc (Fin.last (P.extraDepth + 1)) < 1 / 2) :
    P.eval t + (γ 0 (Fin.last (P.extraDepth + 1)) : ℝ) =
        E 0 (Fin.last (P.extraDepth + 1)) ∧
      integerDistance (P.eval t) = |E 0 (Fin.last (P.extraDepth + 1))| := by
  have h := MatrixDecoding.matrix_last_column_decoding
    (P.monomialVector t) γ E hdiag hprod hcenter
  simpa only [nested_monomialVector] using h

end NilBohr.SpecialGP
