module

public import NilBohr.PrincipalIntervals

/-!
# Changing cumulative weights without changing their differences

Contiguous blocks of a family encoding have cumulative weights shifted by
constants. Extraction and dilation depend only on differences, so these
shifts do not affect their decoded matrices.
-/

@[expose] public section

noncomputable section

namespace NilBohr.PrincipalIntervals

open Polynomial Matrix WeightedMatrices PolynomialRounding

theorem extract_eq_of_weight_differences {n : ℕ} (a c : Fin n → ℕ)
    (hweights : ∀ i j, a j - a i = c j - c i)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) : extract a A = extract c A := by
  ext i j
  simp only [extract, hweights i j]

theorem dilate_eq_of_weight_differences {n : ℕ} (a c : Fin n → ℕ)
    (hweights : ∀ i j, a j - a i = c j - c i) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : dilate a u A = dilate c u A := by
  ext i j
  simp only [dilate, hweights i j]

theorem restrict_extract_eq {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (c : Fin m → ℕ)
    (hweights : ∀ i j, a (inclusion b h j) - a (inclusion b h i) = c j - c i)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    restrict b h (extract a A) = extract c (restrict b h A) := by
  ext i j
  simp only [restrict, extract, hweights i j]

theorem restrict_dilate_eq {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (c : Fin m → ℕ)
    (hweights : ∀ i j, a (inclusion b h j) - a (inclusion b h i) = c j - c i)
    (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    restrict b h (dilate a u A) = dilate c u (restrict b h A) := by
  ext i j
  simp only [restrict, dilate, hweights i j]

/-- The combined restriction identity used to read one encoded expression
from a finite-family matrix, with only equality of weight differences. -/
theorem restrict_dilate_extract_eq {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (c : Fin m → ℕ)
    (hweights : ∀ i j, a (inclusion b h j) - a (inclusion b h i) = c j - c i)
    (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    restrict b h (dilate a u (extract a A)) =
      dilate c u (extract c (restrict b h A)) := by
  rw [restrict_dilate_eq b h a c hweights, restrict_extract_eq b h a c hweights]

theorem evalMat_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    evalMat (restrict b h A) t = restrict b h (evalMat A t) := rfl

theorem affine_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (α d : ℝ) :
    affine (restrict b h A) α d = restrict b h (affine A α d) := rfl

end NilBohr.PrincipalIntervals
