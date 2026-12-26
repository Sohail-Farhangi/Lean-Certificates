module

public import IET.BoundaryPrefix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Invertibility under elementary substitutions
The row argument holds over a commutative ring, in particular before specializing
the Laurent variables. The two-letter substitutions give the two possible positions
of the replaced letter, either of which has invertible monomial coefficient.
-/

@[expose] public section

noncomputable section

namespace IET.Prefix

open Finset

variable {ι R Δ : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup Δ]

/-- Only one row changes. Its coefficient of the old row is a unit. -/
theorem elementary_unit (A : Matrix ι ι R) (a b : ι) (hab : a ≠ b)
    (u v : R) (hu : IsUnit u)
    (hfixed : ∀ i, i ≠ a → ∀ j, A i j = if i = j then 1 else 0)
    (hrow : ∀ j, A a j = (if a = j then u else 0) + (if b = j then v else 0)) :
    IsUnit A := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  obtain ⟨d,rfl⟩ := hu
  let x := Function.update y a ((↑d⁻¹ : R) * (y a - v * y b))
  refine ⟨x, ?_⟩
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  by_cases hi : i = a
  · subst i
    simp only [hrow, add_mul, sum_add_distrib, ite_mul, zero_mul]
    simp [x, hab.symm, ← mul_assoc]
  · simp [hfixed i hi, ite_mul, x, hi]

/-- An elementary exchange changes a single letter, either by prepending or appending
another letter. -/
theorem elementary_matrix (g : ι → Δ) (θ : Δ → ℂ) (h0 : θ 0 = 1)
    (hθ : ∀ x y, θ (x+y) = θ x * θ y) (a b : ι) (hab : a ≠ b)
    (f : ι → List ι) (hfixed : ∀ i, i ≠ a → f i = [i])
    (hrow : f a = [a,b] ∨ f a = [b,a]) :
    IsUnit (matrix g θ f) := by
  have h (i : ι) (hi : i ≠ a) (j : ι) :
      matrix g θ f i j = if i = j then 1 else 0 := by
    simp [matrix, hfixed i hi, row, starts, h0]
  rcases hrow with he|he
  · apply elementary_unit _ a b hab 1 (θ (g a)) isUnit_one h
    intro j
    simp [matrix, he, row, starts, h0]
  · have hn : θ (g b) ≠ 0 := by
      have ht := hθ (g b) (-g b)
      intro hz
      simp [h0,hz] at ht
    apply elementary_unit _ a b hab (θ (g b)) 1 (isUnit_iff_ne_zero.mpr hn) h
    intro j
    simp [matrix, he, row, starts, h0, add_comm]

end IET.Prefix

end
