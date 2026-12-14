module

public import NilBohr.PolynomialRounding

/-!
# Restriction to a contiguous principal interval

Upper-triangular matrix multiplication restricts to every contiguous principal
interval. This supplies the algebra needed to decode several nested expressions
from one matrix without suppressing any cross terms.
-/

@[expose] public section
noncomputable section

namespace NilBohr.PrincipalIntervals

open Polynomial Matrix WeightedMatrices PolynomialRounding
open scoped BigOperators

def inclusion {n m : ℕ} (b : ℕ) (h : b + m ≤ n) (i : Fin m) : Fin n :=
  ⟨b + i.val, by have := i.isLt; omega⟩

theorem inclusion_injective {n m : ℕ} (b : ℕ) (h : b + m ≤ n) :
    Function.Injective (inclusion b h) := by
  intro i j hij
  apply Fin.ext
  have := congrArg Fin.val hij
  simp only [inclusion] at this
  omega

theorem inclusion_strictMono {n m : ℕ} (b : ℕ) (h : b + m ≤ n) :
    StrictMono (inclusion b h) := by
  intro i j hij
  change b + i.val < b + j.val
  exact Nat.add_lt_add_left hij b

def restrict {R : Type*} {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R :=
  fun i j => A (inclusion b h i) (inclusion b h j)

theorem upper_restrict {R : Type*} [Zero R] {n m : ℕ}
    (b : ℕ) (h : b + m ≤ n) (A : Matrix (Fin n) (Fin n) R)
    (hA : Upper A) : Upper (restrict b h A) := by
  intro i j hij
  exact hA _ _ (inclusion_strictMono b h hij)

theorem unitUpper_restrict {R : Type*} [Zero R] [One R] {n m : ℕ}
    (b : ℕ) (h : b + m ≤ n) (A : Matrix (Fin n) (Fin n) R)
    (hA : UnitUpper A) : UnitUpper (restrict b h A) :=
  ⟨upper_restrict b h A hA.1, fun _i => hA.2 _⟩

theorem restrict_mul {R : Type*} [Semiring R] {n m : ℕ}
    (b : ℕ) (h : b + m ≤ n) (A B : Matrix (Fin n) (Fin n) R)
    (hA : Upper A) (hB : Upper B) :
    restrict b h (A * B) = restrict b h A * restrict b h B := by
  classical
  ext i j
  change (∑ k : Fin n, A (inclusion b h i) k * B k (inclusion b h j)) = _
  rw [Matrix.mul_apply]
  let S : Finset (Fin n) := Finset.univ.image (inclusion b h)
  have hsum : (∑ k ∈ S, A (inclusion b h i) k * B k (inclusion b h j)) =
      ∑ k : Fin n, A (inclusion b h i) k * B k (inclusion b h j) := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro k hk hkS
    have hout : k.val < b ∨ b + m ≤ k.val := by
      by_contra hn
      push Not at hn
      have hkm : k.val - b < m := by omega
      have hin : inclusion b h (⟨k.val - b, hkm⟩ : Fin m) = k := by
        apply Fin.ext
        change b + (k.val - b) = k.val
        omega
      exact hkS (Finset.mem_image.mpr ⟨⟨k.val - b, hkm⟩, Finset.mem_univ _, hin⟩)
    rcases hout with hlo | hhi
    · have hki : k < inclusion b h i := by change k.val < b + i.val; omega
      rw [hA _ _ hki, zero_mul]
    · have hjk : inclusion b h j < k := by
        change b + j.val < k.val
        have := j.isLt
        omega
      rw [hB _ _ hjk, mul_zero]
  rw [← hsum]
  dsimp only [S]
  rw [Finset.sum_image]
  · rfl
  · intro i hi j hj hij
    exact inclusion_injective b h hij

theorem integral_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IntegralMatrix A) :
    IntegralMatrix (restrict b h A) := fun _i _j => hA _ _

theorem degreeBound_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : DegreeBound a A) :
    DegreeBound (a ∘ inclusion b h) (restrict b h A) := fun _i _j => hA _ _

theorem extract_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    extract (a ∘ inclusion b h) (restrict b h A) = restrict b h (extract a A) := rfl

theorem dilate_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    dilate (a ∘ inclusion b h) u (restrict b h A) = restrict b h (dilate a u A) := rfl

end NilBohr.PrincipalIntervals
