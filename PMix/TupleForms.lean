module

public import PMix.Escape
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Linear forms on the sparse tuple (§3)

A single row replacement gives the forms at each place. Choosing the zero
coefficient vector recovers the coordinate forms. The power coordinates
are untouched; hence in the weighted product over all places they cancel
whenever the base has weighted absolute-value product one.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Matrix

namespace PMix.Rounding

variable {K : Type*} [Field K] {h : ℕ}

/-- Replace the initial row of the identity by the coefficients of
`x₀ + ∑ cᵢ xᵢ₊₁`. -/
def tupleForms (c : Fin h → K) : Matrix (Fin (h+1)) (Fin (h+1)) K :=
  (1 : Matrix (Fin (h+1)) (Fin (h+1)) K).updateRow 0 (Fin.cons 1 c)

theorem tupleForms_zero : tupleForms (0 : Fin h → K) = 1 := by
  have he : (Fin.cons 1 (0 : Fin h → K) : Fin (h+1) → K) =
      (1 : Matrix (Fin (h+1)) (Fin (h+1)) K) 0 := by
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ i => simp [(Fin.succ_ne_zero i).symm]
  unfold tupleForms
  rw [he, Matrix.updateRow_eq_self]

theorem tupleForms_det (c : Fin h → K) : (tupleForms c).det = 1 := by
  have he := Matrix.det_updateRow_sum (1 : Matrix (Fin (h+1)) (Fin (h+1)) K) 0
    (Fin.cons 1 c)
  rw [← Matrix.vecMul_eq_sum, Matrix.vecMul_one, Fin.cons_zero, one_smul, det_one] at he
  exact he

theorem tupleForms_independent (c : Fin h → K) :
    LinearIndependent K (fun i ↦ tupleForms c i) :=
  Matrix.linearIndependent_rows_of_det_ne_zero (by rw [tupleForms_det]; exact one_ne_zero)

theorem tupleForms_first (c : Fin h → K) (β y : K) (t : Fin h → ℕ) :
    tupleForms c 0 ⬝ᵥ powerTuple β y t = y + ∑ i, β⁻¹ ^ t i * c i := by
  rw [tupleForms, Matrix.updateRow_self, dotProduct, Fin.sum_univ_succ]
  simp only [powerTuple, Fin.cons_zero, Fin.cons_succ, mul_one, mul_comm]

theorem tupleForms_rest (c : Fin h → K) (β y : K) (t : Fin h → ℕ) (i : Fin h) :
    tupleForms c i.succ ⬝ᵥ powerTuple β y t = β⁻¹ ^ t i := by
  rw [tupleForms, Matrix.updateRow_ne (Fin.succ_ne_zero i)]
  simp [dotProduct, Matrix.one_apply, powerTuple]

variable {F : Type*} [FunLike F K ℝ] [MonoidHomClass F K ℝ]

/-- Product of the absolute values of the forms at a single place. The only
property needed of the absolute value is multiplicativity. -/
theorem tupleForms_prod (v : F) (c : Fin h → K) (β y : K) (t : Fin h → ℕ) :
    (∏ i, v (tupleForms c i ⬝ᵥ powerTuple β y t)) =
      v (y + ∑ i, β⁻¹ ^ t i * c i) * v (β⁻¹) ^ (∑ i, t i) := by
  rw [Fin.prod_univ_succ, tupleForms_first]
  simp only [tupleForms_rest, map_pow, prod_pow_eq_pow_sum]

/-- The powers contribute exactly one to the global product. The exponent
`d v` can be used for the multiplicity of the place `v`. -/
theorem tupleForms_prod_global [Fintype F] (d : F → ℕ) (c : F → Fin h → K)
    (β y : K) (t : Fin h → ℕ) (hunit : (∏ v : F, v (β⁻¹) ^ d v) = 1) :
    (∏ v : F, ∏ i, v (tupleForms (c v) i ⬝ᵥ powerTuple β y t) ^ d v) =
      ∏ v : F, v (y + ∑ i, β⁻¹ ^ t i * c v i) ^ d v := by
  simp only [prod_pow, tupleForms_prod, mul_pow, prod_mul_distrib]
  have hp (v : F) : (v (β⁻¹) ^ (∑ i, t i)) ^ d v =
      (v (β⁻¹) ^ d v) ^ (∑ i, t i) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [hp, prod_pow, hunit, one_pow, mul_one]

/-- If only one place uses the modified first row, all other initial
factors are simply absolute values of `y`. This identity also allows `y = 0`. -/
theorem tupleForms_prod_single [Fintype F] [DecidableEq F] (d : F → ℕ) (w : F)
    (c : Fin h → K) (β y : K) (t : Fin h → ℕ) (hunit : (∏ v : F, v (β⁻¹) ^ d v) = 1) :
    (∏ v : F, ∏ i, v (tupleForms (if v = w then c else 0) i ⬝ᵥ powerTuple β y t) ^ d v) =
      w (y + ∑ i, β⁻¹ ^ t i * c i) ^ d w * ∏ v ∈ univ.erase w, v y ^ d v := by
  rw [tupleForms_prod_global d (fun v ↦ if v = w then c else 0) β y t hunit,
    ← mul_prod_erase univ _ (mem_univ w), ite_eq_left rfl]
  congr 1
  apply prod_congr rfl
  intro v hv
  simp [(mem_erase.mp hv).1]

/-- Switch from time `j` to time `N` only at the distinguished place.
This matches the time index in the trace-product estimate. -/
theorem tupleForms_prod_switch [Fintype F] [DecidableEq F] (d : F → ℕ) (w : F)
    (c : Fin h → K) (β : K) (x : ℕ → K) (t : Fin h → ℕ) {N j : ℕ}
    (hunit : (∏ v : F, v (β⁻¹) ^ d v) = 1) (he : x N = x j + ∑ i, β⁻¹ ^ t i * c i) :
    (∏ v : F, ∏ i,
      v (tupleForms (if v = w then c else 0) i ⬝ᵥ powerTuple β (x j) t) ^ d v) =
      ∏ v : F, v (x (if v = w then N else j)) ^ d v := by
  rw [tupleForms_prod_global d (fun v ↦ if v = w then c else 0) β (x j) t hunit]
  apply prod_congr rfl
  intro v _
  by_cases hv : v = w
  · simp only [hv, ite_true, he]
  · simp [hv]

end PMix.Rounding
