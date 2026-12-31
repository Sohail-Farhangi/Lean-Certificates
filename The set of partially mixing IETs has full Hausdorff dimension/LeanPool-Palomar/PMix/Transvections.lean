module

public import PMix.ReversalForm
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Transvections and infinitesimal generators at reversal (§4.1)

Write Ω for the intersection form. The elementary nilpotents Nᵢ = EᵢᵢΩ
produce symplectic shears with an additive parameter. The Nᵢ and their
pairwise brackets span all symmetric matrices times Ω. In even dimension
this is precisely the solution space of XᵀΩ + ΩX = 0.

Everything here is over a commutative ring; in particular the spanning
argument uses only one bracket per unordered pair and never divides by two.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix

namespace PMix.Reversal

variable (R : Type*) [CommRing R] {d : ℕ}

def generator (i : Fin d) : Matrix (Fin d) (Fin d) R :=
  Matrix.single i i 1 * form R d

def shear (i : Fin d) (z : R) : Matrix (Fin d) (Fin d) R :=
  1 + z • generator R i

theorem generator_mul (i j : Fin d) :
    generator R i * generator R j = Matrix.single i j (form R d i j) * form R d := by
  rw [generator, generator, ← Matrix.mul_assoc, single_mul_mul_single, one_mul, mul_one]

@[simp] theorem generator_square (i : Fin d) : generator R i * generator R i = 0 := by
  rw [generator_mul, form_diag, single_zero, zero_mul]

theorem generator_tangent (i : Fin d) :
    (generator R i)ᵀ * form R d = -(form R d * generator R i) := by
  rw [generator, transpose_mul, transpose_form, transpose_single, neg_mul, neg_mul,
    Matrix.mul_assoc]

theorem shear_add (i : Fin d) (z w : R) :
    shear R i z * shear R i w = shear R i (z+w) := by
  simp only [shear, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, generator_square, smul_zero, add_zero, add_smul]
  ac_rfl

@[simp] theorem shear_zero (i : Fin d) : shear R i 0 = 1 := by simp [shear]

theorem shear_pow (i : Fin d) (z : R) (n : ℕ) :
    shear R i z ^ n = shear R i (n * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, shear_add, Nat.cast_succ, add_mul, one_mul]

theorem shear_inv (i : Fin d) (z : R) :
    (shear R i z)⁻¹ = shear R i (-z) :=
  Matrix.inv_eq_right_inv (by rw [shear_add, add_neg_cancel, shear_zero])

theorem shear_symplectic (i : Fin d) (z : R) :
    (shear R i z)ᵀ * form R d * shear R i z = form R d := by
  have he : (shear R i z)ᵀ * form R d = form R d * shear R i (-z) := by
    rw [shear, shear, transpose_add, transpose_one, transpose_smul, Matrix.add_mul,
      Matrix.one_mul, Matrix.smul_mul, generator_tangent, smul_neg, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_smul, neg_smul]
  rw [he, Matrix.mul_assoc, shear_add, neg_add_cancel, shear_zero, Matrix.mul_one]

/-- For i < j the structure constant Ωᵢⱼ equals one. -/
theorem generator_bracket {i j : Fin d} (h : i < j) :
    generator R i * generator R j - generator R j * generator R i =
      (Matrix.single i j 1 + Matrix.single j i 1) * form R d := by
  rw [generator_mul, generator_mul, form_above R h, form_below R h, ← single_neg,
    neg_mul, sub_neg_eq_add, Matrix.add_mul]

variable {R}

/-- Decompose a symmetric matrix into diagonal terms and unordered pairs. -/
private theorem symm_decomposition {S : Matrix (Fin d) (Fin d) R} (hs : S.IsSymm) :
    (∑ i, ∑ j, ((if i ≤ j then Matrix.single i j (S i j) else 0) +
      (if i < j then Matrix.single j i (S i j) else 0))) = S := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j ↦ if i < j then Matrix.single j i (S i j) else 0),
    ← sum_add_distrib]
  refine Eq.trans ?_ (Matrix.matrix_eq_sum_single S).symm
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases le_or_gt i j with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_ge, hs.apply i j]

/-- A submodule containing the generators and their brackets contains
every symmetric matrix times Ω. This applies to any Lie subalgebra
containing the generators, by taking its underlying submodule. -/
theorem symm_mul_form_mem (V : Submodule R (Matrix (Fin d) (Fin d) R))
    (hg : ∀ i, generator R i ∈ V)
    (hb : ∀ i j, i < j → generator R i * generator R j - generator R j * generator R i ∈ V)
    {S : Matrix (Fin d) (Fin d) R} (hs : S.IsSymm) : S * form R d ∈ V := by
  rw [← symm_decomposition hs, Matrix.sum_mul]
  refine V.sum_mem fun i _ ↦ ?_
  rw [Matrix.sum_mul]
  refine V.sum_mem fun j _ ↦ ?_
  rcases lt_trichotomy i j with h|h|h
  · have hm := V.smul_mem (S i j) (hb i j h)
    rw [generator_bracket R h, ← Matrix.smul_mul, smul_add, smul_single, smul_single,
      smul_eq_mul, mul_one] at hm
    simpa only [ite_eq_left h.le, ite_eq_left h] using hm
  · subst j
    have hm := V.smul_mem (S i i) (hg i)
    rw [generator, ← Matrix.smul_mul, smul_single, smul_eq_mul, mul_one] at hm
    simpa using hm
  · simp [h.not_ge, h.not_gt]

theorem tangent_iff_symm (hd : Even d) (X : Matrix (Fin d) (Fin d) R) :
    Xᵀ * form R d + form R d * X = 0 ↔ ∃ S : Matrix (Fin d) (Fin d) R,
      S.IsSymm ∧ X = S * form R d := by
  have he (S : Matrix (Fin d) (Fin d) R) :
      (S * form R d)ᵀ * form R d + form R d * (S * form R d) = 0 ↔ S.IsSymm := by
    rw [transpose_mul, transpose_form, neg_mul, neg_mul, Matrix.mul_assoc,
      neg_add_eq_zero, (form_isUnit R hd).mul_right_inj, (form_isUnit R hd).mul_left_inj]
    exact Iff.rfl
  constructor
  · intro h
    let S := X * (form R d)⁻¹
    have hS : S * form R d = X :=
      Matrix.nonsing_inv_mul_cancel_right (form R d) X (form_det_isUnit R hd)
    exact ⟨S, (he S).mp (by rw [hS]; exact h), hS.symm⟩
  · rintro ⟨S,hS,rfl⟩
    exact (he S).mpr hS

/-- The Lie algebra spanning step of §4.1. -/
theorem tangent_mem (hd : Even d) (V : Submodule R (Matrix (Fin d) (Fin d) R))
    (hg : ∀ i, generator R i ∈ V)
    (hb : ∀ i j, i < j → generator R i * generator R j - generator R j * generator R i ∈ V)
    {X : Matrix (Fin d) (Fin d) R} (hx : Xᵀ * form R d + form R d * X = 0) :
    X ∈ V := by
  obtain ⟨S,hS,rfl⟩ := (tangent_iff_symm hd X).mp hx
  exact symm_mul_form_mem V hg hb hS

end PMix.Reversal
