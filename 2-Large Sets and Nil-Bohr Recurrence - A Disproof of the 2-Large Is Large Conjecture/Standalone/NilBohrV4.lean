module

public import Lean.Elab.Tactic.NormCast
public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Zorn
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Order
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Alweiss and Farhangi, arXiv 2610.16605v4

Arithmetic results and clopen correspondence are proved unconditionally.
See the reader guide for the explicit dependencies of the remaining Section 4 results.
-/

@[expose] public section

/-! ## WeightedMatrices -/

/-!
# Weighted coefficient extraction for upper triangular polynomial matrices

The cumulative weights `a` encode the paper's weights by `w(i,j)=a(j)-a(i)`.
The main identity is the multiplicativity assertion in Lemma 3.1. No
commutative approximation of matrix multiplication is made.
-/

section

noncomputable section

namespace NilBohr.WeightedMatrices

open Polynomial Matrix
open scoped BigOperators

variable {n : ℕ}

def Upper {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, j < i → A i j = 0

def DegreeBound (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) : Prop :=
  ∀ i j, (A i j).natDegree ≤ a j - a i

def extract (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (A i j).coeff (a j - a i)

def dilate (a : Fin n → ℕ) (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => u ^ (a j - a i) * A i j

theorem weight_add (a : Fin n → ℕ) (ha : Monotone a)
    {i k j : Fin n} (hik : i ≤ k) (hkj : k ≤ j) :
    (a k - a i) + (a j - a k) = a j - a i := by
  have h₁ := ha hik
  have h₂ := ha hkj
  omega

theorem upper_mul {R : Type*} [Semiring R]
    (A B : Matrix (Fin n) (Fin n) R) (hA : Upper A) (hB : Upper B) :
    Upper (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (le_of_not_gt hki)
    rw [hB k j hjk, mul_zero]

theorem degreeBound_mul (a : Fin n → ℕ) (ha : Monotone a)
    (A B : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : Upper A) (hB : Upper B) (hdA : DegreeBound a A) (hdB : DegreeBound a B) :
    DegreeBound a (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  by_cases hik : i ≤ k
  · by_cases hkj : k ≤ j
    · calc
        (A i k * B k j).natDegree ≤ (A i k).natDegree + (B k j).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ (a k - a i) + (a j - a k) := Nat.add_le_add (hdA i k) (hdB k j)
        _ = a j - a i := weight_add a ha hik hkj
    · simp [hB k j (lt_of_not_ge hkj)]
  · simp [hA i k (lt_of_not_ge hik)]

/-- Weighted leading coefficient extraction is multiplicative, including all
noncommutative cross terms of the matrix product (Lemma 3.1). -/
theorem extract_mul (a : Fin n → ℕ) (ha : Monotone a)
    (A B : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : Upper A) (hB : Upper B) (hdA : DegreeBound a A) (hdB : DegreeBound a B) :
    extract a (A * B) = extract a A * extract a B := by
  ext i j
  simp only [extract, Matrix.mul_apply, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hik : i ≤ k
  · by_cases hkj : k ≤ j
    · rw [← weight_add a ha hik hkj]
      exact Polynomial.coeff_mul_add_eq_of_natDegree_le (hdA i k) (hdB k j)
    · simp [hB k j (lt_of_not_ge hkj)]
  · simp [hA i k (lt_of_not_ge hik)]

theorem dilate_mul (a : Fin n → ℕ) (ha : Monotone a) (u : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : Upper A) (hB : Upper B) :
    dilate a u (A * B) = dilate a u A * dilate a u B := by
  ext i j
  simp only [dilate, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hik : i ≤ k
  · by_cases hkj : k ≤ j
    · rw [← weight_add a ha hik hkj, pow_add]
      ring
    · simp [hB k j (lt_of_not_ge hkj)]
  · simp [hA i k (lt_of_not_ge hik)]

theorem dilate_dilate (a : Fin n → ℕ) (u v : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    dilate a u (dilate a v A) = dilate a (u * v) A := by
  ext i j
  simp [dilate, mul_pow, mul_assoc]

@[simp] theorem dilate_one (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    dilate a 1 A = A := by
  ext i j
  simp [dilate]

theorem dilate_inv (a : Fin n → ℕ) (u : ℝ) (hu : u ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    dilate a u⁻¹ (dilate a u A) = A := by
  rw [dilate_dilate, inv_mul_cancel₀ hu, dilate_one]

/-- Affine substitution scales the coefficient of a prescribed upper degree
bound by the corresponding power of the slope, including when the true degree
is smaller. This is equation (3.5)'s scalar identity. -/
theorem coeff_comp_affine (p : ℝ[X]) (w : ℕ) (hp : p.natDegree ≤ w)
    (b q : ℝ) (hq : q ≠ 0) :
    (p.comp (C q * X + C b)).coeff w = q ^ w * p.coeff w := by
  have hlin : (C q * X + C b).natDegree = 1 := Polynomial.natDegree_linear hq
  rcases lt_or_eq_of_le hp with hlt | heq
  · have hcomp : (p.comp (C q * X + C b)).natDegree < w := by
      calc
        (p.comp (C q * X + C b)).natDegree ≤ p.natDegree *
            (C q * X + C b).natDegree := Polynomial.natDegree_comp_le
        _ = p.natDegree := by rw [hlin, mul_one]
        _ < w := hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hcomp,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · have h := p.coeff_comp_degree_mul_degree (by rw [hlin]; decide)
    rw [hlin, mul_one, Polynomial.leadingCoeff_linear hq] at h
    rw [← heq, Polynomial.coeff_natDegree]
    exact h.trans (mul_comm _ _)

def affine (A : Matrix (Fin n) (Fin n) ℝ[X]) (b q : ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  fun i j => (A i j).comp (C q * X + C b)

theorem upper_affine (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : Upper A)
    (b q : ℝ) : Upper (affine A b q) := by
  intro i j hji
  simp [affine, hA i j hji]

theorem degreeBound_affine (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : DegreeBound a A) (b q : ℝ) : DegreeBound a (affine A b q) := by
  intro i j
  calc
    ((A i j).comp (C q * X + C b)).natDegree ≤
        (A i j).natDegree * (C q * X + C b).natDegree := Polynomial.natDegree_comp_le
    _ ≤ (A i j).natDegree * 1 :=
      Nat.mul_le_mul_left _ Polynomial.natDegree_linear_le
    _ ≤ a j - a i := by simpa using hA i j

/-- The second identity in (3.5). -/
theorem extract_affine (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : DegreeBound a A) (b q : ℝ) (hq : q ≠ 0) :
    extract a (affine A b q) = dilate a q (extract a A) := by
  ext i j
  exact coeff_comp_affine (A i j) (a j - a i) (hA i j) b q hq

/-- Constant unitriangular matrices extract to the identity when off-diagonal
weights are strictly positive, as asserted in Lemma 3.1. -/
theorem extract_constant (a : Fin n → ℕ) (ha : StrictMono a)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Upper A) (hdiag : ∀ i, A i i = 1) :
    extract a (fun i j => C (A i j)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [extract, hdiag]
  · rcases lt_or_gt_of_ne hij with hij' | hji
    · have hw : a j - a i ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (ha hij'))
      simp [extract, Polynomial.coeff_C, hw, hij]
    · simp [extract, hA i j hji, hij]

end NilBohr.WeightedMatrices
end
end

/-! ## FiniteDifferences -/

/-!
# Scalar finite differences for the nil-Bohr recurrence argument

This file formalizes scalar ingredients used in Section 3.4 and the polynomial-rounding
argument of Alweiss--Farhangi, arXiv:2610.16605v4. In particular, integrality is always
integrality of a real value, not integrality of all polynomial coefficients.
-/

section

namespace NilBohr

/-- A real number is integral if it is the image of an integer. -/
def IsIntegralReal (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = x

namespace IsIntegralReal

theorem zero : IsIntegralReal 0 := ⟨0, by norm_num⟩

theorem intCast (z : ℤ) : IsIntegralReal (z : ℝ) := ⟨z, rfl⟩

theorem add {x y : ℝ} (hx : IsIntegralReal x) (hy : IsIntegralReal y) :
    IsIntegralReal (x + y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a + b, by push_cast; rfl⟩

theorem neg {x : ℝ} (hx : IsIntegralReal x) : IsIntegralReal (-x) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨-a, by push_cast; rfl⟩

theorem sub {x y : ℝ} (hx : IsIntegralReal x) (hy : IsIntegralReal y) :
    IsIntegralReal (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem mul {x y : ℝ} (hx : IsIntegralReal x) (hy : IsIntegralReal y) :
    IsIntegralReal (x * y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a * b, by push_cast; rfl⟩

theorem zsmul {x : ℝ} (hx : IsIntegralReal x) (z : ℤ) :
    IsIntegralReal (z • x) := by
  simpa only [zsmul_eq_mul] using (intCast z).mul hx

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, IsIntegralReal (f i)) : IsIntegralReal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The elementary rigidity fact used in the rounding lemma. -/
theorem eq_zero_of_abs_lt_one {x : ℝ} (hx : IsIntegralReal x) (hsmall : |x| < 1) :
    x = 0 := by
  rcases hx with ⟨z, rfl⟩
  have hz : (-1 : ℝ) < (z : ℝ) ∧ (z : ℝ) < 1 := abs_lt.mp hsmall
  have hz' : (-1 : ℤ) < z ∧ z < 1 := by exact_mod_cast hz
  have : z = 0 := by omega
  simp [this]

end IsIntegralReal

/-- Integrality of the finitely many samples implies integrality of their finite difference. -/
theorem fwdDiff_iter_integral_of_samples (f : ℝ → ℝ) (h x : ℝ) (n : ℕ)
    (hf : ∀ i ≤ n, IsIntegralReal (f (x + i • h))) :
    IsIntegralReal (((fwdDiff h)^[n]) f x) := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply IsIntegralReal.sum
  intro i hi
  exact (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).zsmul _

/-- Explicit forward-difference recursion, with the shift outside the iterated operator. -/
theorem fwdDiff_iter_succ_apply (f : ℝ → ℝ) (h x : ℝ) (n : ℕ) :
    ((fwdDiff h)^[n + 1]) f x =
      ((fwdDiff h)^[n]) f (x + h) - ((fwdDiff h)^[n]) f x := by
  rw [Function.iterate_succ_apply']
  rfl

/-- A uniform sample bound gives the standard power-of-two bound for a finite difference. -/
theorem abs_fwdDiff_iter_le_of_samples (f : ℝ → ℝ) (h x B : ℝ) (n : ℕ)
    (hf : ∀ i ≤ n, |f (x + i • h)| ≤ B) :
    |((fwdDiff h)^[n]) f x| ≤ (2 : ℝ) ^ n * B := by
  induction n generalizing x with
  | zero => simpa using hf 0 (Nat.zero_le 0)
  | succ n ih =>
      rw [fwdDiff_iter_succ_apply]
      have hleft : |((fwdDiff h)^[n]) f (x + h)| ≤ (2 : ℝ) ^ n * B := by
        apply ih
        intro i hi
        have hs := hf (i + 1) (by omega)
        simpa only [add_nsmul, one_nsmul, add_assoc, add_left_comm, add_comm] using hs
      have hright : |((fwdDiff h)^[n]) f x| ≤ (2 : ℝ) ^ n * B :=
        ih x fun i hi => hf i (by omega)
      calc
        |((fwdDiff h)^[n]) f (x + h) - ((fwdDiff h)^[n]) f x| ≤
            |((fwdDiff h)^[n]) f (x + h)| + |((fwdDiff h)^[n]) f x| := abs_sub _ _
        _ ≤ 2 ^ n * B + 2 ^ n * B := add_le_add hleft hright
        _ = 2 ^ (n + 1) * B := by ring

/-- A positive-order finite difference is unchanged by subtracting a constant. -/
theorem fwdDiff_iter_sub_const (f : ℝ → ℝ) (h c : ℝ) (n : ℕ) (hn : 0 < n) :
    ((fwdDiff h)^[n]) (fun x => f x - c) = ((fwdDiff h)^[n]) f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  congr 1
  funext x
  simp only [fwdDiff]
  ring

/-- Interval bounds give a power-of-two bound independently of the interval's location. -/
theorem abs_fwdDiff_iter_le_of_interval (f : ℝ → ℝ) (h x a ξ : ℝ) (n : ℕ)
    (hn : 0 < n) (hf : ∀ i ≤ n, f (x + i • h) ∈ Set.Icc a (a + ξ)) :
    |((fwdDiff h)^[n]) f x| ≤ (2 : ℝ) ^ n * ξ := by
  rw [← fwdDiff_iter_sub_const f h a n hn]
  apply abs_fwdDiff_iter_le_of_samples
  intro i hi
  obtain ⟨hlo, hhi⟩ := hf i hi
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- An integral finite difference of samples in a sufficiently short interval vanishes. -/
theorem fwdDiff_iter_eq_zero_of_integral_of_interval (f : ℝ → ℝ)
    (h x a ξ : ℝ) (n : ℕ) (hn : 0 < n)
    (hint : IsIntegralReal (((fwdDiff h)^[n]) f x))
    (hf : ∀ i ≤ n, f (x + i • h) ∈ Set.Icc a (a + ξ))
    (hsmall : (2 : ℝ) ^ n * ξ < 1) :
    ((fwdDiff h)^[n]) f x = 0 := by
  apply hint.eq_zero_of_abs_lt_one
  exact lt_of_le_of_lt (abs_fwdDiff_iter_le_of_interval f h x a ξ n hn hf) hsmall

/-- A degree upper bound, including the zero polynomial, forces the next difference to vanish. -/
theorem polynomial_fwdDiff_iter_eq_zero (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) :
    ((fwdDiff (1 : ℝ))^[d + 1]) p.eval = 0 := by
  exact Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)

/-- Iterated differences respect subtraction. -/
theorem fwdDiff_iter_sub (f g : ℝ → ℝ) (h : ℝ) (n : ℕ) :
    ((fwdDiff h)^[n]) (fun x => f x - g x) =
      fun x => ((fwdDiff h)^[n]) f x - ((fwdDiff h)^[n]) g x := by
  have heq : (fun x => f x - g x) = f + (-1 : ℝ) • g := by
    ext x
    simp [sub_eq_add_neg]
  rw [heq, fwdDiff_iter_add, fwdDiff_iter_const_smul]
  ext x
  simp [sub_eq_add_neg]

/-- The scalar rigidity step in Lemma 3.2: integral errors against a degree-`d`
polynomial make the next difference integral, and a short common interval makes it zero. -/
theorem polynomial_rounding_difference_eq_zero (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (r : ℝ → ℝ) (x a ξ : ℝ)
    (herr : ∀ i ≤ d + 1, IsIntegralReal (r (x + i) - p.eval (x + i)))
    (hbox : ∀ i ≤ d + 1, r (x + i) ∈ Set.Icc a (a + ξ))
    (hsmall : (2 : ℝ) ^ (d + 1) * ξ < 1) :
    ((fwdDiff (1 : ℝ))^[d + 1]) r x = 0 := by
  have hint := fwdDiff_iter_integral_of_samples (fun y => r y - p.eval y) 1 x
    (d + 1) (by simpa using herr)
  rw [fwdDiff_iter_sub, polynomial_fwdDiff_iter_eq_zero p d hdeg] at hint
  simp only [Pi.zero_apply, sub_zero] at hint
  apply fwdDiff_iter_eq_zero_of_integral_of_interval r 1 x a ξ (d + 1)
    (by omega) hint
  · simpa using hbox
  · exact hsmall

/-- Integrality of the first degree-plus-one values forces factorial integrality of the
leading coefficient. This is equation (3.12), with the actual degree. -/
theorem factorial_mul_leadingCoeff_integral (p : Polynomial ℝ)
    (hp : ∀ i ≤ p.natDegree, IsIntegralReal (p.eval (i : ℝ))) :
    IsIntegralReal ((p.natDegree.factorial : ℝ) * p.leadingCoeff) := by
  have hint := fwdDiff_iter_integral_of_samples p.eval 1 0 p.natDegree (by
    intro i hi
    simpa using hp i hi)
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial] at hint
  simpa [mul_comm] using hint

/-- The same factorial integrality statement for a prescribed degree upper bound. -/
theorem factorial_mul_coeff_integral (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d)
    (hp : ∀ i ≤ d, IsIntegralReal (p.eval (i : ℝ))) :
    IsIntegralReal ((d.factorial : ℝ) * p.coeff d) := by
  rcases lt_or_eq_of_le hdeg with hlt | heq
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    exact IsIntegralReal.zero
  · subst d
    simpa only [Polynomial.coeff_natDegree] using factorial_mul_leadingCoeff_integral p hp

/-- An integral initial value and integral first differences propagate in both directions
along the integers. In particular, negative integer arguments are not omitted. -/
theorem integral_on_int_of_integral_fwdDiff (f : ℝ → ℝ)
    (hzero : IsIntegralReal (f 0))
    (hdiff : ∀ z : ℤ, IsIntegralReal (fwdDiff (1 : ℝ) f (z : ℝ))) :
    ∀ z : ℤ, IsIntegralReal (f (z : ℝ)) := by
  intro z
  refine Int.inductionOn' z 0 ?_ ?_ ?_
  · simpa using hzero
  · intro k _ hk
    have heq : f ((k + 1 : ℤ) : ℝ) = f (k : ℝ) + fwdDiff 1 f (k : ℝ) := by
      simp only [fwdDiff, Int.cast_add, Int.cast_one]
      ring
    rw [heq]
    exact hk.add (hdiff k)
  · intro k _ hk
    have heq : f ((k - 1 : ℤ) : ℝ) =
        f (k : ℝ) - fwdDiff 1 f ((k - 1 : ℤ) : ℝ) := by
      simp only [fwdDiff, Int.cast_sub, Int.cast_one, sub_add_cancel]
      ring
    rw [heq]
    exact hk.sub (hdiff (k - 1))

/-- Vanishing high differences and an integral initial block imply integrality on all
integers. This form does not assume that `f` itself is an ordinary polynomial. -/
theorem integral_on_int_of_vanishing_difference (f : ℝ → ℝ) (d : ℕ)
    (hvanish : ((fwdDiff (1 : ℝ))^[d + 1]) f = 0)
    (hsamples : ∀ i ≤ d, IsIntegralReal (f (i : ℝ))) :
    ∀ z : ℤ, IsIntegralReal (f (z : ℝ)) := by
  induction d generalizing f with
  | zero =>
      apply integral_on_int_of_integral_fwdDiff f (by simpa using hsamples 0 (by omega))
      intro z
      have hz := congrFun hvanish (z : ℝ)
      simp only [Nat.zero_add, Function.iterate_one, Pi.zero_apply] at hz
      rw [hz]
      exact IsIntegralReal.zero
  | succ d ih =>
      apply integral_on_int_of_integral_fwdDiff f (by simpa using hsamples 0 (by omega))
      apply ih (fwdDiff (1 : ℝ) f)
      · simpa only [Function.iterate_succ_apply] using hvanish
      · intro i hi
        have hnext := hsamples (i + 1) (by omega)
        have hcurrent := hsamples i (by omega)
        simpa only [fwdDiff, Nat.cast_add, Nat.cast_one] using hnext.sub hcurrent

/-- A real polynomial of degree at most `d` which is integral at `0,...,d` is integral
at every integer. This includes the negative integers and requires no assumption on
the integrality of its monomial coefficients. -/
theorem polynomial_integral_on_int_of_initial_samples (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d)
    (hsamples : ∀ i ≤ d, IsIntegralReal (p.eval (i : ℝ))) :
    ∀ z : ℤ, IsIntegralReal (p.eval (z : ℝ)) := by
  exact integral_on_int_of_vanishing_difference p.eval d
    (polynomial_fwdDiff_iter_eq_zero p d hdeg) hsamples

/-- Separate the last sample in the finite-difference formula. Its coefficient is one. -/
theorem fwdDiff_iter_eq_partial_sum (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    ((fwdDiff (1 : ℝ))^[n]) f x =
      (∑ i ∈ Finset.range n,
        ((-1 : ℤ) ^ (n - i) * n.choose i) • f (x + i)) + f (x + n) := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ]
  simp

/-- A finite sequence is determined by its first `d + 1` values and its vanishing
differences of order `d + 1`. This is the uniqueness step in finite interpolation. -/
theorem finite_sequence_zero_of_differences (f : ℝ → ℝ) (d M : ℕ)
    (hstart : ∀ i ≤ d, f (i : ℝ) = 0)
    (hdiff : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) f (i : ℝ) = 0) :
    ∀ i < M, f (i : ℝ) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hnd : n ≤ d
      · exact hstart n hnd
      · let b := n - (d + 1)
        have hbn : b + (d + 1) = n := by dsimp [b]; omega
        have hz := hdiff b (by omega)
        rw [fwdDiff_iter_eq_partial_sum] at hz
        have hsum : (∑ i ∈ Finset.range (d + 1),
            ((-1 : ℤ) ^ (d + 1 - i) * (d + 1).choose i) • f ((b : ℝ) + i)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hin : b + i < n := by have := Finset.mem_range.mp hi; omega
          have hfi := ih (b + i) hin (by omega)
          rw [← Nat.cast_add, hfi, smul_zero]
        rw [hsum, zero_add, ← Nat.cast_add, hbn] at hz
        exact hz

/-- Two finite sequences with the same initial block and vanishing high differences agree. -/
theorem finite_sequences_eq_of_differences (f g : ℝ → ℝ) (d M : ℕ)
    (hstart : ∀ i ≤ d, f (i : ℝ) = g (i : ℝ))
    (hf : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) f (i : ℝ) = 0)
    (hg : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) g (i : ℝ) = 0) :
    ∀ i < M, f (i : ℝ) = g (i : ℝ) := by
  have hzero := finite_sequence_zero_of_differences (fun x => f x - g x) d M
    (by intro i hi; simp [hstart i hi]) (by
      intro i hi
      rw [fwdDiff_iter_sub]
      simp only [hf i hi, hg i hi, sub_self])
  intro i hi
  exact sub_eq_zero.mp (hzero i hi)

/-- A finite block with vanishing differences of order `d + 1` agrees with an ordinary
polynomial of degree at most `d`. -/
theorem finite_polynomial_interpolation (f : ℝ → ℝ) (d M : ℕ)
    (hdiff : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) f (i : ℝ) = 0) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ i < M, q.eval (i : ℝ) = f (i : ℝ) := by
  classical
  let q := Lagrange.interpolate (Finset.range (d + 1)) (fun i : ℕ => (i : ℝ))
    (fun i => f (i : ℝ))
  have hinj : Set.InjOn (fun i : ℕ => (i : ℝ)) (Finset.range (d + 1)) := by
    intro i _ j _ hij
    change (i : ℝ) = (j : ℝ) at hij
    exact_mod_cast hij
  have hdegree : q.degree ≤ (d : WithBot ℕ) := by
    simpa only [q, Finset.card_range, Nat.add_sub_cancel] using
      Lagrange.degree_interpolate_le (fun i : ℕ => f (i : ℝ)) hinj
  have hnat : q.natDegree ≤ d := Polynomial.natDegree_le_of_degree_le hdegree
  refine ⟨q, hnat, ?_⟩
  apply finite_sequences_eq_of_differences q.eval f d M
  · intro i hi
    exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_range.mpr (by omega))
  · intro i _
    have hz := congrFun (polynomial_fwdDiff_iter_eq_zero q d hnat) (i : ℝ)
    simpa using hz
  · exact hdiff

/-- The scalar polynomial-rounding construction: a short-interval representative sequence
modulo an ordinary polynomial has an ordinary polynomial lift, with globally integer-valued
correction and factorial-integral top coefficient. -/
theorem scalar_polynomial_rounding (p : Polynomial ℝ) (d M : ℕ)
    (hdeg : p.natDegree ≤ d) (hM : d < M) (r : ℝ → ℝ) (a ξ : ℝ)
    (herr : ∀ i < M, IsIntegralReal (r (i : ℝ) - p.eval (i : ℝ)))
    (hbox : ∀ i < M, r (i : ℝ) ∈ Set.Icc a (a + ξ))
    (hsmall : (2 : ℝ) ^ (d + 1) * ξ < 1) :
    ∃ q c : Polynomial ℝ,
      q.natDegree ≤ d ∧ c.natDegree ≤ d ∧ p + c = q ∧
      (∀ i < M, q.eval (i : ℝ) = r (i : ℝ)) ∧
      (∀ z : ℤ, IsIntegralReal (c.eval (z : ℝ))) ∧
      IsIntegralReal ((d.factorial : ℝ) * c.coeff d) := by
  have hdiff : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) r (i : ℝ) = 0 := by
    intro i hi
    apply polynomial_rounding_difference_eq_zero p d hdeg r (i : ℝ) a ξ
    · intro j hj
      simpa only [← Nat.cast_add] using herr (i + j) (by omega)
    · intro j hj
      simpa only [← Nat.cast_add] using hbox (i + j) (by omega)
    · exact hsmall
  obtain ⟨q, hq, hmatch⟩ := finite_polynomial_interpolation r d M hdiff
  let c := q - p
  have hc : c.natDegree ≤ d := (Polynomial.natDegree_sub_le _ _).trans (max_le hq hdeg)
  have hcinit : ∀ i ≤ d, IsIntegralReal (c.eval (i : ℝ)) := by
    intro i hi
    simpa only [c, Polynomial.eval_sub, hmatch i (by omega)] using herr i (by omega)
  refine ⟨q, c, hq, hc, ?_, hmatch,
    polynomial_integral_on_int_of_initial_samples c d hc hcinit,
    factorial_mul_coeff_integral c d hc hcinit⟩
  dsimp [c]
  ring

/-- Regression example for the distinction emphasized in Section 3.4:
`(t²-t)/2` is integer-valued at every integer, including negative integers. -/
theorem binomial_two_values_integral (z : ℤ) :
    IsIntegralReal (((z : ℝ) ^ 2 - (z : ℝ)) / 2) := by
  let p : Polynomial ℝ := (Polynomial.X ^ 2 - Polynomial.X) * Polynomial.C (1 / 2)
  have hp : p.natDegree ≤ 2 := by
    dsimp [p]
    compute_degree
  have hinit : ∀ i : ℕ, i ≤ 2 → IsIntegralReal (p.eval (i : ℝ)) := by
    intro i hi
    interval_cases i <;> norm_num [p, IsIntegralReal]
  have hz := polynomial_integral_on_int_of_initial_samples p 2 hp hinit z
  simpa [p, div_eq_mul_inv] using hz

/-- The leading coefficient in the preceding integer-valued example is not integral. -/
theorem half_not_integral : ¬ IsIntegralReal (1 / 2 : ℝ) := by
  intro h
  have hz := h.eq_zero_of_abs_lt_one (by norm_num)
  norm_num at hz

end NilBohr
end

/-! ## PolynomialRounding -/

/-!
# Polynomial rounding for upper unitriangular matrices

This file supplies the triangular induction in Lemma 3.2. The input includes
integer unitriangular corrections at the sampled times; the separate existence
of a chosen fundamental-domain representative is not assumed as an axiom.
-/

section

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
end
end

/-! ## CanonicalRepresentative -/

/-!
# Half-open-box representatives for upper unitriangular matrices

Integer unitriangular right corrections put every strict upper coordinate
in a prescribed half-open interval of length one. This is the elementary
triangular coordinate construction; no quotient-space theorem is assumed.
-/

section

noncomputable section

namespace NilBohr.CanonicalRepresentative

open Matrix WeightedMatrices PolynomialRounding
open scoped BigOperators

variable {n : ℕ}

def InUnitBox (lo A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i < j → A i j ∈ Set.Ico (lo i j) (lo i j + 1)

theorem shifted_floor_mem_Ico (x lo : ℝ) :
    x - (⌊x - lo⌋ : ℝ) ∈ Set.Ico lo (lo + 1) := by
  constructor
  · linarith [Int.floor_le (x - lo)]
  · linarith [Int.lt_floor_add_one (x - lo)]

theorem integralMatrix_one : IntegralMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro i j
  by_cases hij : i = j
  · simpa [Matrix.one_apply, hij] using IsIntegralReal.intCast (1 : ℤ)
  · simpa [Matrix.one_apply, hij] using IsIntegralReal.zero

/-- Existence of a right integer unitriangular correction into any translated
half-open unit box. Choosing every lower endpoint to be `-1/2` gives the
centered fundamental-domain convention. -/
theorem correction_exists (A lo : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧ InUnitBox lo (A * C) := by
  classical
  have hstage : ∀ g : ℕ, ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧
      ∀ i j : Fin n, n ≤ i.val + g → i < j →
        (A * C) i j ∈ Set.Ico (lo i j) (lo i j + 1) := by
    intro g
    induction g with
    | zero =>
      refine ⟨1, unitUpper_one, integralMatrix_one, ?_⟩
      intro i j hrow hij
      have hi := i.isLt
      omega
    | succ g ih =>
      obtain ⟨C, hC, hiC, hbC⟩ := ih
      let C' : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        if i.val + g + 1 = n then
          if i < j then - (⌊(A * C) i j - C i j - lo i j⌋ : ℝ) else C i j
        else C i j
      refine ⟨C', ?_, ?_, ?_⟩
      · constructor
        · intro i j hji
          simp only [C']
          split_ifs with hrow hij
          · exact (lt_asymm hij hji).elim
          · exact hC.1 i j hji
          · exact hC.1 i j hji
        · intro i
          simp [C', hC.2 i]
      · intro i j
        simp only [C']
        split_ifs with hrow hij
        · exact (IsIntegralReal.intCast _).neg
        · exact hiC i j
        · exact hiC i j
      · intro i j hrow hij
        have hmatch : ∀ k, i < k → C' k j = C k j := by
          intro k hik
          have hik' : i.val < k.val := hik
          have hk : ¬ k.val + g + 1 = n := by omega
          simp [C', hk]
        have hsplit := mul_entry_sub_eq A C' C hA i j hmatch
        by_cases hnew : i.val + g + 1 = n
        · have hc : C' i j = - (⌊(A * C) i j - C i j - lo i j⌋ : ℝ) := by
            simp [C', hnew, hij]
          rw [hc] at hsplit
          have heq : (A * C') i j =
              ((A * C) i j - C i j) -
                (⌊((A * C) i j - C i j) - lo i j⌋ : ℝ) := by linarith
          rw [heq]
          exact shifted_floor_mem_Ico _ _
        · have hc : C' i j = C i j := by simp [C', hnew]
          rw [hc] at hsplit
          have heq : (A * C') i j = (A * C) i j := by linarith
          rw [heq]
          exact hbC i j (by omega) hij
  obtain ⟨C, hC, hiC, hbC⟩ := hstage n
  exact ⟨C, hC, hiC, fun i j hij => hbC i j (by omega) hij⟩

end NilBohr.CanonicalRepresentative
end
end

/-! ## CanonicalRepresentatives -/

/-!
# Integer reduction of unitriangular matrices

The first theorem is the backward-substitution construction for a single
column. All bounds use the exact half-open interval [-1/2,1/2).
-/

section

noncomputable section

namespace NilBohr

open scoped BigOperators
open WeightedMatrices
open PolynomialRounding CanonicalRepresentative

theorem centered_round_bounds (x : ℝ) :
    -(1 / 2 : ℝ) ≤ x - (round x : ℝ) ∧ x - (round x : ℝ) < 1 / 2 := by
  have h₁ := round_le_add_half x
  have h₂ := sub_half_lt_round x
  constructor <;> linarith

/-- Backward substitution with integer rounding for an arbitrary affine
upper-unitriangular system. -/
theorem integer_reduce_upper (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Upper A) (hdiag : ∀ i, A i i = 1) (b : Fin n → ℝ) :
    ∃ z : Fin n → ℤ, ∀ i : Fin n,
      -(1 / 2 : ℝ) ≤ b i + ∑ k, A i k * (z k : ℝ) ∧
      b i + ∑ k, A i k * (z k : ℝ) < 1 / 2 := by
  induction n with
  | zero =>
      exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
      let A' : Matrix (Fin n) (Fin n) ℝ := fun i j => A i.succ j.succ
      have hA' : Upper A' := by
        intro i j hji
        exact hA i.succ j.succ (by simpa using hji)
      have hdiag' : ∀ i, A' i i = 1 := fun i => hdiag i.succ
      obtain ⟨zt, hzt⟩ := ih A' hA' hdiag' (fun i => b i.succ)
      let x : ℝ := b 0 + ∑ k : Fin n, A 0 k.succ * (zt k : ℝ)
      let z : Fin (n + 1) → ℤ := Fin.cons (-round x) zt
      refine ⟨z, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have heq : b 0 + ∑ k, A 0 k * (z k : ℝ) = x - (round x : ℝ) := by
          rw [Fin.sum_univ_succ]
          simp only [z, Fin.cons_zero, Fin.cons_succ, Int.cast_neg, hdiag, one_mul]
          dsimp [x]
          ring
        rw [heq]
        exact centered_round_bounds x
      · have hzero : A j.succ 0 = 0 := hA j.succ 0 (Fin.succ_pos j)
        simpa only [Fin.sum_univ_succ, z, Fin.cons_zero, Fin.cons_succ,
          hzero, zero_mul, zero_add, A'] using hzt j

theorem integralMatrix_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : IntegralMatrix A) (hB : IntegralMatrix B) : IntegralMatrix (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact IsIntegralReal.sum _ _ (fun k _ => (hA i k).mul (hB k j))

/-- An integral unitriangular matrix has an integral unitriangular right inverse.
This follows directly from reduction into [0,1), so no Lie/group theorem is
needed. -/
theorem integral_unitUpper_rightInverse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (hiA : IntegralMatrix A) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧ A * C = 1 := by
  obtain ⟨C, hC, hiC, hbox⟩ := correction_exists A 0 hA
  refine ⟨C, hC, hiC, ?_⟩
  have hAC := unitUpper_mul A C hA hC
  have hiAC := integralMatrix_mul A C hiA hiC
  ext i j
  by_cases hij : i = j
  · subst j
    simpa using hAC.2 i
  · rcases lt_or_gt_of_ne hij with hij' | hji
    · have hb := hbox i j hij'
      have hlo : 0 ≤ (A * C) i j := by simpa using hb.1
      have hhi : (A * C) i j < 1 := by simpa using hb.2
      have hz : (A * C) i j = 0 :=
        (hiAC i j).eq_zero_of_abs_lt_one (by rw [abs_of_nonneg hlo]; exact hhi)
      simpa [hij] using hz
    · simpa [hij] using hAC.1 i j hji

/-- Uniqueness of the integer correction into the chosen half-open unit box.
This also proves uniqueness of the canonical representative, with no generic
quotient-space or fundamental-domain result assumed. -/
theorem canonical_correction_unique {n : ℕ}
    (A B C lo : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (hB : UnitUpper B) (hC : UnitUpper C)
    (hiB : IntegralMatrix B) (hiC : IntegralMatrix C)
    (hbB : InUnitBox lo (A * B)) (hbC : InUnitBox lo (A * C)) : B = C := by
  have hstage : ∀ g : ℕ, ∀ i j : Fin n, n ≤ i.val + g → B i j = C i j := by
    intro g
    induction g with
    | zero =>
        intro i j hi
        have := i.isLt
        omega
    | succ g ih =>
        intro i j hi
        by_cases hij : i = j
        · subst j
          rw [hB.2 i, hC.2 i]
        · rcases lt_or_gt_of_ne hij with hij' | hji
          · have hmatch : ∀ k, i < k → B k j = C k j := by
              intro k hik
              exact ih k j (by have hval : i.val < k.val := hik; omega)
            have hsplit := mul_entry_sub_eq A B C hA i j hmatch
            have hbb := hbB i j hij'
            have hbc := hbC i j hij'
            have hsmall : |B i j - C i j| < 1 := by
              apply abs_lt.mpr
              constructor <;> linarith [hbb.1, hbb.2, hbc.1, hbc.2]
            exact sub_eq_zero.mp (((hiB i j).sub (hiC i j)).eq_zero_of_abs_lt_one hsmall)
          · rw [hB.1 i j hji, hC.1 i j hji]
  ext i j
  exact hstage n i j (by omega)

end NilBohr
end
end

/-! ## SizeFunction -/

/-!
# The sum-of-squares size function on the unitriangular quotient

The size is the infimum, over integer unitriangular right corrections, of
the sum of squares of strict upper entries. Finite sublevel sets will turn
this infimum into a locally finite minimum.
-/

section

noncomputable section

namespace NilBohr.SizeFunction

open Matrix WeightedMatrices PolynomialRounding CanonicalRepresentative
open scoped BigOperators Topology

variable {n : ℕ}

abbrev Lattice (n : ℕ) :=
  {C : Matrix (Fin n) (Fin n) ℝ // UnitUpper C ∧ IntegralMatrix C}

abbrev Unitriangular (n : ℕ) := {A : Matrix (Fin n) (Fin n) ℝ // UnitUpper A}

def latticeOne (n : ℕ) : Lattice n :=
  ⟨1, unitUpper_one, integralMatrix_one⟩

instance : Inhabited (Lattice n) := ⟨latticeOne n⟩

def energy (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then (A i j) ^ 2 else 0

def size (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ C : Lattice n, energy (A * C.val)

theorem energy_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ energy A := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> positivity

theorem continuous_energy : Continuous (energy (n := n)) := by
  unfold energy
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro j hj
  split_ifs <;> fun_prop

theorem entry_sq_le_energy (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (hij : i < j) : (A i j) ^ 2 ≤ energy A := by
  have h₁ : (A i j) ^ 2 ≤ ∑ k : Fin n, if i < k then (A i k) ^ 2 else 0 := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
      show 0 ≤ (if i < k then (A i k) ^ 2 else 0) by split_ifs <;> positivity)
      (Finset.mem_univ j)
    simpa only [hij, ite_eq_left] using h
  apply h₁.trans
  unfold energy
  apply Finset.single_le_sum (f := fun k : Fin n =>
    ∑ l : Fin n, if k < l then (A k l) ^ 2 else 0)
  · intro k hk
    apply Finset.sum_nonneg
    intro l hl
    split_ifs <;> positivity
  · exact Finset.mem_univ i

theorem entry_abs_le_energy_add_one (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (i j : Fin n) : |A i j| ≤ energy A + 1 := by
  rcases lt_trichotomy i j with hij | hij | hji
  · have hs := entry_sq_le_energy A i j hij
    have hsq := sq_nonneg (|A i j| - 1)
    have ha := abs_nonneg (A i j)
    have heq := sq_abs (A i j)
    nlinarith
  · subst j
    simpa [hA.2 i] using energy_nonneg A
  · simp only [hA.1 i j hji, abs_zero]
    linarith [energy_nonneg A]

theorem det_eq_one (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    A.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hA.1]
  simp [hA.2]

theorem adjugate_mul_eq_one (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    A.adjugate * A = 1 := by
  rw [Matrix.adjugate_mul, det_eq_one A hA, one_smul]

/-- The integer points of a bounded real interval form a finite set. -/
theorem finite_integral_interval (B : ℝ) :
    Set.Finite {x : ℝ | IsIntegralReal x ∧ |x| ≤ B} := by
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hfinite : (Set.Icc (-(N : ℤ)) (N : ℤ)).Finite := Set.finite_Icc _ _
  apply (hfinite.image (fun z : ℤ => (z : ℝ))).subset
  rintro x ⟨⟨z, rfl⟩, hx⟩
  refine ⟨z, ?_, rfl⟩
  have hz : |(z : ℝ)| ≤ (N : ℝ) := hx.trans hN.le
  constructor
  · exact_mod_cast (abs_le.mp hz).1
  · exact_mod_cast (abs_le.mp hz).2

/-- Entrywise bounded integer unitriangular matrices form a finite set. -/
theorem finite_lattice_box (B : ℝ) :
    Set.Finite {C : Lattice n | ∀ i j, |C.val i j| ≤ B} := by
  have hrow : Set.Finite {f : Fin n → ℝ |
      ∀ j, IsIntegralReal (f j) ∧ |f j| ≤ B} :=
    Set.Finite.pi' (fun _ => finite_integral_interval B)
  have hmatrix : Set.Finite {C : Matrix (Fin n) (Fin n) ℝ |
      ∀ i j, IsIntegralReal (C i j) ∧ |C i j| ≤ B} :=
    Set.Finite.pi' (fun _ => hrow)
  have hpre := Set.Finite.preimage (f := fun C : Lattice n => C.val)
    Subtype.val_injective.injOn hmatrix
  apply hpre.subset
  intro C hC i j
  exact ⟨C.property.2 i j, hC i j⟩

def adjugateBudget (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |A.adjugate i j|

theorem continuous_adjugateBudget : Continuous (adjugateBudget (n := n)) := by
  unfold adjugateBudget
  fun_prop

theorem row_sum_le_adjugateBudget (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, |A.adjugate i j| ≤ adjugateBudget A := by
  unfold adjugateBudget
  apply Finset.single_le_sum (f := fun k : Fin n => ∑ j : Fin n, |A.adjugate k j|)
  · intro k hk
    exact Finset.sum_nonneg (fun j hj => abs_nonneg _)
  · exact Finset.mem_univ i

/-- A low-energy correction is entrywise bounded by the adjugate of the
original matrix. This gives a finite set of candidates uniformly on bounded
sets of matrices and adjugates. -/
theorem correction_entry_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (C : Lattice n) (B K : ℝ)
    (henergy : energy (A * C.val) ≤ B) (hadj : adjugateBudget A ≤ K)
    (i j : Fin n) : |C.val i j| ≤ K * (B + 1) := by
  have hB : 0 ≤ B := (energy_nonneg _).trans henergy
  have hAC : UnitUpper (A * C.val) := unitUpper_mul A C.val hA C.property.1
  have hcancel : A.adjugate * (A * C.val) = C.val := by
    rw [← Matrix.mul_assoc, adjugate_mul_eq_one A hA, Matrix.one_mul]
  calc
    |C.val i j| = |∑ k, A.adjugate i k * (A * C.val) k j| := by
      rw [← Matrix.mul_apply, hcancel]
    _ ≤ ∑ k, |A.adjugate i k * (A * C.val) k j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |A.adjugate i k| * |(A * C.val) k j| := by simp only [abs_mul]
    _ ≤ ∑ k, |A.adjugate i k| * (B + 1) := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (entry_abs_le_energy_add_one _ hAC k j).trans (by linarith)
    _ = (∑ k, |A.adjugate i k|) * (B + 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ K * (B + 1) := mul_le_mul_of_nonneg_right
      ((row_sum_le_adjugateBudget A i).trans hadj) (by linarith)

theorem finite_energy_sublevel (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (B : ℝ) :
    Set.Finite {C : Lattice n | energy (A * C.val) ≤ B} := by
  apply (finite_lattice_box (adjugateBudget A * (B + 1))).subset
  intro C hC i j
  exact correction_entry_bound A hA C B (adjugateBudget A) hC le_rfl i j

theorem energy_range_bddBelow (A : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow (Set.range (fun C : Lattice n => energy (A * C.val))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨C, rfl⟩
  exact energy_nonneg _

theorem size_le (A : Matrix (Fin n) (Fin n) ℝ) (C : Lattice n) :
    size A ≤ energy (A * C.val) := ciInf_le (energy_range_bddBelow A) C

theorem size_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ size A :=
  le_ciInf (fun _C => energy_nonneg _)

/-- The defining infimum is attained. The finite-sublevel argument does not
use any unproved lattice compactness or quotient theorem. -/
theorem exists_minimizer (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    ∃ C : Lattice n, size A = energy (A * C.val) := by
  classical
  let S := {C : Lattice n | energy (A * C.val) ≤ energy A}
  have hS : S.Finite := finite_energy_sublevel A hA (energy A)
  have hSne : S.Nonempty := by
    refine ⟨latticeOne n, ?_⟩
    change energy (A * (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ energy A
    simp
  obtain ⟨C, hC, hmin⟩ := Set.exists_min_image S
    (fun D : Lattice n => energy (A * D.val)) hS hSne
  refine ⟨C, le_antisymm (size_le A C) ?_⟩
  apply le_ciInf
  intro D
  by_cases hD : energy (A * D.val) ≤ energy A
  · exact hmin D hD
  · exact hC.trans (le_of_not_ge hD)

theorem exists_minimizer_in_box (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (B K : ℝ)
    (henergy : energy A ≤ B) (hadj : adjugateBudget A ≤ K) :
    ∃ C : Lattice n, (∀ i j, |C.val i j| ≤ K * (B + 1)) ∧
      size A = energy (A * C.val) := by
  obtain ⟨C, hC⟩ := exists_minimizer A hA
  refine ⟨C, ?_, hC⟩
  apply correction_entry_bound A hA C B K _ hadj
  rw [← hC]
  exact (size_le A (latticeOne n)).trans (by simpa [latticeOne] using henergy)

/-- One finite set of lattice corrections contains a minimizer at every
point of a compact set of unitriangular matrices. -/
theorem finite_selection_on_compact (K : Set (Matrix (Fin n) (Fin n) ℝ))
    (hK : IsCompact K) (hunit : ∀ A ∈ K, UnitUpper A) :
    ∃ s : Finset (Lattice n), ∀ A ∈ K,
      ∃ C ∈ s, size A = energy (A * C.val) := by
  classical
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_energy.continuousOn
  obtain ⟨T, hT⟩ := hK.bddAbove_image continuous_adjugateBudget.continuousOn
  let S := {C : Lattice n | ∀ i j, |C.val i j| ≤ T * (B + 1)}
  have hS : S.Finite := finite_lattice_box _
  refine ⟨hS.toFinset, ?_⟩
  intro A hA
  obtain ⟨C, hC, heq⟩ := exists_minimizer_in_box A (hunit A hA) B T
    (hB (Set.mem_image_of_mem energy hA))
    (hT (Set.mem_image_of_mem adjugateBudget hA))
  exact ⟨C, hS.mem_toFinset.mpr hC, heq⟩

/-- Whenever one finite set contains a minimizer, the size equals the usual
finite minimum over that set. -/
theorem size_eq_finset_inf (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Lattice n)) (hs : s.Nonempty)
    (hselect : ∃ C ∈ s, size A = energy (A * C.val)) :
    size A = s.inf' hs (fun C => energy (A * C.val)) := by
  apply le_antisymm
  · exact Finset.le_inf' hs _ (fun C hC => size_le A C)
  · obtain ⟨C, hC, heq⟩ := hselect
    rw [heq]
    exact Finset.inf'_le _ hC

/-- The size function is continuous along every continuous family of
unitriangular matrices. Locally, an explicit bound on the adjugate and on
the identity-correction energy leaves only finitely many candidates. -/
theorem continuous_size_comp {X : Type*} [TopologicalSpace X]
    (A : X → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A)
    (hunit : ∀ x, UnitUpper (A x)) : Continuous (fun x => size (A x)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  let B := energy (A x) + 1
  let K := adjugateBudget (A x) + 1
  let S := {C : Lattice n | ∀ i j, |C.val i j| ≤ K * (B + 1)}
  have hS : S.Finite := finite_lattice_box _
  let s := hS.toFinset
  have hselect : ∀ y, energy (A y) ≤ B → adjugateBudget (A y) ≤ K →
      ∃ C ∈ s, size (A y) = energy (A y * C.val) := by
    intro y hyE hyK
    obtain ⟨C, hC, heq⟩ := exists_minimizer_in_box (A y) (hunit y) B K hyE hyK
    exact ⟨C, hS.mem_toFinset.mpr hC, heq⟩
  have hs : s.Nonempty := by
    obtain ⟨C, hC, _⟩ := hselect x (by dsimp [B]; linarith) (by dsimp [K]; linarith)
    exact ⟨C, hC⟩
  have hbounds : ∀ᶠ y in 𝓝 x, energy (A y) ≤ B ∧ adjugateBudget (A y) ≤ K := by
    apply Filter.Eventually.and
    · exact (continuous_energy.comp hA).continuousAt.eventually_le_const
        (by dsimp [B]; linarith)
    · exact (continuous_adjugateBudget.comp hA).continuousAt.eventually_le_const
        (by dsimp [K]; linarith)
  have hlocal : (fun y => size (A y)) =ᶠ[𝓝 x]
      (fun y => s.inf' hs (fun C => energy (A y * C.val))) := by
    filter_upwards [hbounds] with y hy
    exact size_eq_finset_inf (A y) s hs (hselect y hy.1 hy.2)
  have hcont : Continuous (fun y => s.inf' hs (fun C => energy (A y * C.val))) := by
    apply Continuous.finset_inf'_apply hs
    intro C hC
    exact continuous_energy.comp (hA.matrix_mul continuous_const)
  exact hcont.continuousAt.congr_of_eventuallyEq hlocal

theorem continuous_size : Continuous (fun A : Unitriangular n => size A.val) :=
  continuous_size_comp Subtype.val continuous_subtype_val (fun A => A.property)

theorem size_le_size_mul (A : Matrix (Fin n) (Fin n) ℝ) (B : Lattice n) :
    size A ≤ size (A * B.val) := by
  apply le_ciInf
  intro C
  let BC : Lattice n := ⟨B.val * C.val,
    unitUpper_mul _ _ B.property.1 C.property.1,
    integralMatrix_mul _ _ B.property.2 C.property.2⟩
  simpa only [BC, Matrix.mul_assoc] using size_le A BC

/-- Right multiplication by an integral unitriangular matrix does not change
the size. Thus the function genuinely descends to the right lattice quotient. -/
theorem size_mul_lattice (A : Matrix (Fin n) (Fin n) ℝ) (B : Lattice n) :
    size (A * B.val) = size A := by
  apply le_antisymm _ (size_le_size_mul A B)
  obtain ⟨C, hC, hiC, hBC⟩ :=
    integral_unitUpper_rightInverse B.val B.property.1 B.property.2
  calc
    size (A * B.val) ≤ size ((A * B.val) * C) :=
      size_le_size_mul (A * B.val) ⟨C, hC, hiC⟩
    _ = size A := by rw [Matrix.mul_assoc, hBC, Matrix.mul_one]

/-- A dimension-only upper bound, obtained from the centered canonical
representative. The bound counts all `n²` slots, so is deliberately slightly
weaker than counting only the strict upper slots. -/
theorem size_le_dimension_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) : size A ≤ (n : ℝ) ^ 2 / 4 := by
  obtain ⟨C, hC, hiC, hbC⟩ :=
    correction_exists A (fun _ _ => -(1 / 2 : ℝ)) hA
  calc
    size A ≤ energy (A * C) := size_le A ⟨C, hC, hiC⟩
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases hij : i < j
      · simp only [ite_eq_left hij]
        have hb := hbC i j hij
        change -(1 / 2 : ℝ) ≤ (A * C) i j ∧
          (A * C) i j < -(1 / 2 : ℝ) + 1 at hb
        nlinarith [sq_nonneg ((A * C) i j + 1 / 2),
          mul_nonneg (show 0 ≤ (A * C) i j + 1 / 2 by linarith)
            (show 0 ≤ 1 / 2 - (A * C) i j by linarith)]
      · simp [hij]
    _ = (n : ℝ) ^ 2 / 4 := by simp; ring

/-- The ambient double sum is exactly the sum over strict upper coordinates. -/
theorem energy_eq_sum_strictUpper (A : Matrix (Fin n) (Fin n) ℝ) :
    energy A = ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2},
      (A ij.val.1 ij.val.2) ^ 2 := by
  classical
  unfold energy
  rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
    if ij.1 < ij.2 then (A ij.1 ij.2) ^ 2 else 0)]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The exact upper bound `ν / 4` from the paper, where `ν` is the
number of strict upper-triangular coordinates, not the number of matrix slots. -/
theorem size_le_strictUpper_dimension_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) :
    size A ≤ (Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} : ℝ) / 4 := by
  classical
  obtain ⟨C, hC, hiC, hbC⟩ :=
    correction_exists A (fun _ _ => -(1 / 2 : ℝ)) hA
  calc
    size A ≤ energy (A * C) := size_le A ⟨C, hC, hiC⟩
    _ = ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2},
        ((A * C) ij.val.1 ij.val.2) ^ 2 := energy_eq_sum_strictUpper _
    _ ≤ ∑ _ij : {ij : Fin n × Fin n // ij.1 < ij.2}, (1 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro ij hij
      have hb := hbC ij.val.1 ij.val.2 ij.property
      change -(1 / 2 : ℝ) ≤ (A * C) ij.val.1 ij.val.2 ∧
        (A * C) ij.val.1 ij.val.2 < -(1 / 2 : ℝ) + 1 at hb
      nlinarith [mul_nonneg
        (show 0 ≤ (A * C) ij.val.1 ij.val.2 + 1 / 2 by linarith)
        (show 0 ≤ 1 / 2 - (A * C) ij.val.1 ij.val.2 by linarith)]
    _ = (Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} : ℝ) / 4 := by
      simp [div_eq_mul_inv]

end NilBohr.SizeFunction
end
end

/-! ## Interpolation -/

/-!
# Polynomial interpolation estimates

Scalar interpolation estimates used in Lemma 3.6 of Alweiss--Farhangi,
arXiv:2610.16605v4. The top-coefficient estimate keeps the explicit constant
`2^w * w^w / w!` appearing in the paper.
-/

section

namespace NilBohr

open Polynomial

/-- The order-`d` unit-step difference of a polynomial of degree at most `d`.
The statement includes polynomials whose actual degree is smaller than `d`. -/
theorem polynomial_fwdDiff_iter_eq_coeff (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (x : ℝ) :
    ((fwdDiff (1 : ℝ))^[d]) p.eval x = (d.factorial : ℝ) * p.coeff d := by
  rcases lt_or_eq_of_le hdeg with hlt | heq
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp
  · subst d
    rw [Polynomial.fwdDiff_iter_degree_eq_factorial]
    simp [Polynomial.coeff_natDegree, mul_comm]

/-- Scaling the input does not increase a polynomial's degree. -/
theorem natDegree_comp_C_mul_X_le (p : Polynomial ℝ) (h : ℝ) :
    (p.comp (C h * X)).natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [Polynomial.comp_C_mul_X_coeff,
    Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

/-- Arbitrary-step finite differences at zero extract the top coefficient. -/
theorem polynomial_fwdDiff_iter_eq_coeff_step (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (h : ℝ) :
    ((fwdDiff h)^[d]) p.eval 0 = (d.factorial : ℝ) * h ^ d * p.coeff d := by
  let q : Polynomial ℝ := p.comp (C h * X)
  have hq : q.natDegree ≤ d := (natDegree_comp_C_mul_X_le p h).trans hdeg
  have hscale : ((fwdDiff h)^[d]) p.eval 0 =
      ((fwdDiff (1 : ℝ))^[d]) q.eval 0 := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    apply Finset.sum_congr rfl
    intro i hi
    apply congrArg (fun y : ℝ => ((-1 : ℤ) ^ (d - i) * d.choose i) • y)
    simp only [zero_add, nsmul_eq_mul, mul_one, q, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_comm h (i : ℝ)]
  rw [hscale, polynomial_fwdDiff_iter_eq_coeff q d hq 0]
  simp [q, Polynomial.comp_C_mul_X_coeff]
  ring

/-- The factorial-scaled top coefficient is bounded using `d+1` equally spaced samples. -/
theorem abs_coeff_mul_factorial_mul_pow_le_of_samples
    (p : Polynomial ℝ) (d : ℕ) (hdeg : p.natDegree ≤ d) (h B : ℝ)
    (hh : 0 ≤ h) (hsamples : ∀ i ≤ d, |p.eval (i * h)| ≤ B) :
    (d.factorial : ℝ) * h ^ d * |p.coeff d| ≤ 2 ^ d * B := by
  have hbound := abs_fwdDiff_iter_le_of_samples p.eval h 0 B d (by
    intro i hi
    simpa only [zero_add, nsmul_eq_mul] using hsamples i hi)
  rw [polynomial_fwdDiff_iter_eq_coeff_step p d hdeg h] at hbound
  simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (d.factorial : ℝ) by positivity),
    abs_of_nonneg (pow_nonneg hh d)] using hbound

/-- Lemma 3.6(ii): an explicit bound for the top coefficient from a bound on
the real interval `[0,J]`. All degree, positivity and endpoint hypotheses
are explicit. -/
theorem abs_coeff_le_of_bounded_interval
    (p : Polynomial ℝ) (w : ℕ) (hdeg : p.natDegree ≤ w) (hw : 0 < w)
    (J B : ℝ) (hJ : 0 < J)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) J, |p.eval t| ≤ B) :
    |p.coeff w| ≤ ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) *
      B / J ^ w := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hs : 0 < J / (w : ℝ) := div_pos hJ hwR
  have hfac : (0 : ℝ) < (w.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos w
  have hest := abs_coeff_mul_factorial_mul_pow_le_of_samples p w hdeg
    (J / (w : ℝ)) B hs.le (by
      intro i hi
      apply hbound
      constructor
      · positivity
      · have hiR : (i : ℝ) ≤ (w : ℝ) := by exact_mod_cast hi
        calc
          (i : ℝ) * (J / (w : ℝ)) ≤ (w : ℝ) * (J / (w : ℝ)) :=
            mul_le_mul_of_nonneg_right hiR hs.le
          _ = J := by field_simp [hwR.ne'])
  have hden : 0 < (w.factorial : ℝ) * (J / (w : ℝ)) ^ w :=
    mul_pos hfac (pow_pos hs w)
  have hquot : |p.coeff w| ≤ (2 : ℝ) ^ w * B /
      ((w.factorial : ℝ) * (J / (w : ℝ)) ^ w) := by
    apply (le_div_iff₀ hden).2
    nlinarith [hest]
  calc
    |p.coeff w| ≤ (2 : ℝ) ^ w * B /
        ((w.factorial : ℝ) * (J / (w : ℝ)) ^ w) := hquot
    _ = ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * B / J ^ w := by
      rw [div_pow]
      field_simp [hJ.ne', hwR.ne', hfac.ne']

/-- Lagrange interpolation at the fixed integer nodes `0,...,D`, evaluated at a real point. -/
theorem eval_eq_sum_lagrange_integer_nodes (p : Polynomial ℝ) (D : ℕ)
    (hdeg : p.natDegree ≤ D) (u : ℝ) :
    p.eval u = ∑ j ∈ Finset.range (D + 1), p.eval (j : ℝ) *
      (Lagrange.basis (Finset.range (D + 1)) (fun n : ℕ => (n : ℝ)) j).eval u := by
  have hinj : Set.InjOn (fun n : ℕ => (n : ℝ)) (↑(Finset.range (D + 1))) := by
    intro i hi j hj hij
    change (i : ℝ) = (j : ℝ) at hij
    exact_mod_cast hij
  have hd : p.degree < ((Finset.range (D + 1)).card : WithBot ℕ) := by
    simp only [Finset.card_range]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hp := Lagrange.eq_interpolate hinj hd
  have he := congrArg (fun q : Polynomial ℝ => q.eval u) hp
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] using he

/-- Fixed-node Lagrange interpolation bounds oscillation near zero uniformly over
all degree-`D` polynomials whose integer-node values are bounded by `1/2`. -/
theorem exists_near_zero_uniform_eval_sub_lt (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
      (∀ j ≤ D, |p.eval (j : ℝ)| ≤ 1 / 2) →
      ∀ u : ℝ, |u| < δ → |p.eval u - p.eval 0| < ρ := by
  let b : ℕ → Polynomial ℝ :=
    fun j => Lagrange.basis (Finset.range (D + 1)) (fun n : ℕ => (n : ℝ)) j
  let S : ℝ → ℝ := fun u => ∑ j ∈ Finset.range (D + 1), |(b j).eval u - (b j).eval 0|
  have hc : Continuous S := by
    apply continuous_finsetSum
    intro j hj
    exact ((b j).continuous.sub continuous_const).abs
  have hc0 : ContinuousAt S 0 := hc.continuousAt
  have hS0 : S 0 = 0 := by simp [S]
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc0 (2 * ρ) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro p hdeg hnode u hu
  have hSu : S u < 2 * ρ := by
    have hh := hnear (by simpa [Real.dist_eq] using hu)
    rw [Real.dist_eq, hS0, sub_zero] at hh
    exact (le_abs_self (S u)).trans_lt hh
  have heq : p.eval u - p.eval 0 =
      ∑ j ∈ Finset.range (D + 1), p.eval (j : ℝ) * ((b j).eval u - (b j).eval 0) := by
    rw [eval_eq_sum_lagrange_integer_nodes p D hdeg u,
      eval_eq_sum_lagrange_integer_nodes p D hdeg 0, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [b]
    ring
  have hsum : |p.eval u - p.eval 0| ≤ (1 / 2 : ℝ) * S u := by
    rw [heq]
    calc
      |∑ j ∈ Finset.range (D + 1), p.eval (j : ℝ) * ((b j).eval u - (b j).eval 0)| ≤
          ∑ j ∈ Finset.range (D + 1), |p.eval (j : ℝ) * ((b j).eval u - (b j).eval 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (D + 1), (1 / 2 : ℝ) * |(b j).eval u - (b j).eval 0| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hnode j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (abs_nonneg _)
      _ = (1 / 2 : ℝ) * S u := by rw [Finset.mul_sum]
  linarith

/-- Lemma 3.6(i): bounded consecutive integer samples force uniformly small
displacement on any prescribed initial real interval. The sample count depends
only on the degree bound, the interval and the requested displacement. -/
theorem exists_samples_force_initial_flatness (D : ℕ) (T ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : ℕ, D + 2 ≤ M ∧ ∀ p : Polynomial ℝ, p.natDegree ≤ D →
      (∀ n : ℕ, n < M → |p.eval (n : ℝ)| ≤ 1 / 2) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, |p.eval t - p.eval 0| < ρ := by
  obtain ⟨δ, hδ, hflat⟩ := exists_near_zero_uniform_eval_sub_lt D ρ hρ
  obtain ⟨H, hH⟩ := exists_nat_gt (max 1 (T / δ))
  have hHone : (1 : ℝ) < H := lt_of_le_of_lt (le_max_left _ _) hH
  have hHpos : (0 : ℝ) < H := lt_trans zero_lt_one hHone
  have hscale : T < (H : ℝ) * δ := by
    exact (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hH)
  refine ⟨max (D + 2) (D * H + 1), le_max_left _ _, ?_⟩
  intro p hdeg hnode t ht
  let q : Polynomial ℝ := p.comp (C (H : ℝ) * X)
  have hq : q.natDegree ≤ D := (natDegree_comp_C_mul_X_le p (H : ℝ)).trans hdeg
  have hqnode : ∀ j ≤ D, |q.eval (j : ℝ)| ≤ 1 / 2 := by
    intro j hj
    have hjH : j * H < max (D + 2) (D * H + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.mul_le_mul_right H hj)) (le_max_right _ _)
    simpa [q, Polynomial.eval_comp, Nat.cast_mul, mul_comm] using hnode (j * H) hjH
  have hu : |t / (H : ℝ)| < δ := by
    rw [abs_of_nonneg (div_nonneg ht.1 hHpos.le)]
    apply (div_lt_iff₀ hHpos).mpr
    nlinarith [ht.2, hscale]
  have hf := hflat q hq hqnode (t / (H : ℝ)) hu
  simpa [q, Polynomial.eval_comp, hHpos.ne', mul_div_cancel₀] using hf

/-- A bound on the unit interval bounds every polynomial coefficient by one
constant depending only on the degree bound. This is the coefficient-boundedness
ingredient in the compactness argument preceding Lemma 3.5. -/
theorem exists_uniform_coeff_bound_on_unit_interval (D : ℕ) :
    ∃ C > (0 : ℝ), ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
      ∀ B : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t| ≤ B) →
      ∀ j : ℕ, |p.coeff j| ≤ C * B := by
  let nodes : ℕ → ℝ := fun i => (i : ℝ) / (D + 1 : ℕ)
  let b : ℕ → Polynomial ℝ := Lagrange.basis (Finset.range (D + 1)) nodes
  let c : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (D + 1), |(b i).coeff j|
  let C : ℝ := 1 + ∑ j ∈ Finset.range (D + 1), c j
  have hc : ∀ j, 0 ≤ c j := by
    intro j
    exact Finset.sum_nonneg fun i hi => abs_nonneg _
  have hC : 0 < C := by
    have hs : 0 ≤ ∑ j ∈ Finset.range (D + 1), c j := Finset.sum_nonneg fun j hj => hc j
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro p hdeg B hbound j
  have hB : 0 ≤ B := (abs_nonneg (p.eval 0)).trans (hbound 0 (by simp))
  by_cases hj : j ≤ D
  · have hD : (0 : ℝ) < (D + 1 : ℕ) := by positivity
    have hinj : Set.InjOn nodes (↑(Finset.range (D + 1))) := by
      intro i hi k hk hik
      dsimp [nodes] at hik
      have heq : (i : ℝ) = (k : ℝ) := (div_left_inj' hD.ne').mp hik
      exact_mod_cast heq
    have hd : p.degree < ((Finset.range (D + 1)).card : WithBot ℕ) := by
      simp only [Finset.card_range]
      exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hdeg)
    have hpoly := Lagrange.eq_interpolate hinj hd
    have hcoeff : p.coeff j = ∑ i ∈ Finset.range (D + 1), p.eval (nodes i) * (b i).coeff j := by
      have he := congrArg (fun q : Polynomial ℝ => q.coeff j) hpoly
      simpa only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul] using he
    have hnode : ∀ i ∈ Finset.range (D + 1), |p.eval (nodes i)| ≤ B := by
      intro i hi
      apply hbound
      have hiR : (i : ℝ) ≤ (D + 1 : ℕ) := by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hi))
      dsimp [nodes]
      constructor
      · positivity
      · exact (div_le_one hD).mpr hiR
    have hsmall : |p.coeff j| ≤ B * c j := by
      rw [hcoeff]
      calc
        |∑ i ∈ Finset.range (D + 1), p.eval (nodes i) * (b i).coeff j| ≤
            ∑ i ∈ Finset.range (D + 1), |p.eval (nodes i) * (b i).coeff j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (D + 1), B * |(b i).coeff j| := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hnode i hi) (abs_nonneg _)
        _ = B * c j := by rw [Finset.mul_sum]
    have hjmem : j ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hcC : c j ≤ C := by
      have hs := Finset.single_le_sum (fun k hk => hc k) hjmem
      dsimp [C]
      linarith
    exact hsmall.trans (by nlinarith)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_of_not_ge hj)),
      abs_zero]
    exact mul_nonneg hC.le hB

end NilBohr
end

/-! ## CoefficientCompactness -/

/-!
# Compactness of normalized polynomial-curve families

The coefficient-space compactness assertion in Section 3.6 of
Alweiss--Farhangi, arXiv:2610.16605v4. A curve has a finite collection
of coordinates, each an ordinary polynomial of degree at most `D`.
The coordinates are represented by their coefficient arrays, so the
ambient space is an explicit finite-dimensional real vector space.
-/

section

noncomputable section

namespace NilBohr

open Polynomial

variable {ι : Type*} [Fintype ι]

/-- The scalar polynomial represented by a length-`D+1` coefficient vector. -/
def coefficientPolynomial (D : ℕ) (a : Fin (D + 1) → ℝ) : Polynomial ℝ := by
  classical
  exact Polynomial.ofFn (D + 1) a

/-- Evaluation of a polynomial curve with finitely many real coordinates. -/
def coefficientCurve (D : ℕ) (a : ι → Fin (D + 1) → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => ∑ j : Fin (D + 1), a i j * t ^ (j : ℕ)

theorem coefficientPolynomial_natDegree_le (D : ℕ) (a : Fin (D + 1) → ℝ) :
    (coefficientPolynomial D a).natDegree ≤ D := by
  classical
  exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) a)

@[simp]
theorem coefficientPolynomial_coeff (D : ℕ) (a : Fin (D + 1) → ℝ) (j : Fin (D + 1)) :
    (coefficientPolynomial D a).coeff (j : ℕ) = a j := by
  classical
  exact Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt

theorem coefficientPolynomial_eval (D : ℕ) (a : Fin (D + 1) → ℝ) (t : ℝ) :
    (coefficientPolynomial D a).eval t = ∑ j : Fin (D + 1), a j * t ^ (j : ℕ) := by
  classical
  simp only [coefficientPolynomial, Polynomial.ofFn_eq_sum_monomial,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial]

omit [Fintype ι] in
/-- Joint continuity in all polynomial coefficients and the real time. -/
theorem continuous_coefficientCurve (D : ℕ) :
    Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => coefficientCurve D z.1 z.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ =>
    ∑ j : Fin (D + 1), z.1 i j * z.2 ^ (j : ℕ))
  apply continuous_finsetSum
  intro j hj
  have hi : Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hij : Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => z.1 i j) :=
    (continuous_apply j).comp hi
  exact hij.mul (continuous_snd.pow (j : ℕ))

omit [Fintype ι] in
theorem continuous_coefficientCurve_at (D : ℕ) (t : ℝ) :
    Continuous (fun a : ι → Fin (D + 1) → ℝ => coefficientCurve D a t) :=
  (continuous_coefficientCurve (ι := ι) D).comp (continuous_id.prodMk continuous_const)

/-- The normalized family `K` from (3.16), in concrete coefficient coordinates. -/
def normalizedPolynomialCurves (D : ℕ) (ρ : ℝ) : Set (ι → Fin (D + 1) → ℝ) :=
  {a | (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖coefficientCurve D a t‖ ≤ 1) ∧
    ‖coefficientCurve D a 1 - coefficientCurve D a 0‖ = ρ}

theorem isClosed_normalizedPolynomialCurves (D : ℕ) (ρ : ℝ) :
    IsClosed (normalizedPolynomialCurves (ι := ι) D ρ) := by
  have hbound : IsClosed {a : ι → Fin (D + 1) → ℝ |
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖coefficientCurve D a t‖ ≤ 1} := by
    have hclosed : IsClosed (⋂ (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1),
        {a : ι → Fin (D + 1) → ℝ | ‖coefficientCurve D a t‖ ≤ 1}) :=
      isClosed_iInter fun t => isClosed_iInter fun ht =>
        isClosed_le (continuous_coefficientCurve_at (ι := ι) D t).norm continuous_const
    simpa only [Set.ofPred_forall] using hclosed
  have hendpoint : IsClosed {a : ι → Fin (D + 1) → ℝ |
      ‖coefficientCurve D a 1 - coefficientCurve D a 0‖ = ρ} :=
    isClosed_eq ((continuous_coefficientCurve_at (ι := ι) D 1).sub
      (continuous_coefficientCurve_at (ι := ι) D 0)).norm continuous_const
  exact hbound.inter hendpoint

/-- The concrete normalized polynomial family is compact. This includes the
paper's matrix curves after indexing their off-diagonal coordinates by `ι`. -/
theorem isCompact_normalizedPolynomialCurves (D : ℕ) (ρ : ℝ) :
    IsCompact (normalizedPolynomialCurves (ι := ι) D ρ) := by
  classical
  obtain ⟨C, hC, hcoeff⟩ := exists_uniform_coeff_bound_on_unit_interval D
  apply (isCompact_closedBall (0 : ι → Fin (D + 1) → ℝ) C).of_isClosed_subset
    (isClosed_normalizedPolynomialCurves D ρ)
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hC.le).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hC.le).mpr
  intro j
  have hpbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(coefficientPolynomial D (a i)).eval t| ≤ (1 : ℝ) := by
    intro t ht
    rw [coefficientPolynomial_eval]
    have hi := norm_le_pi_norm (coefficientCurve D a t) i
    have hall := ha.1 t ht
    simpa only [coefficientCurve, Real.norm_eq_abs] using hi.trans hall
  have hh := hcoeff (coefficientPolynomial D (a i))
    (coefficientPolynomial_natDegree_le D (a i)) 1 hpbound (j : ℕ)
  simpa only [coefficientPolynomial_coeff, mul_one, Real.norm_eq_abs] using hh

end NilBohr
end
end

/-! ## PolynomialOscillation -/

/-!
# Nonconstancy of finite polynomial selections

This file isolates the finite-root argument in Lemma 3.4 of
Alweiss--Farhangi, arXiv:2610.16605v4. A function selecting at each point
one of finitely many nonconstant polynomials cannot be constant on a
nondegenerate interval. In the paper the selecting function is a
finite minimum of squared-coordinate polynomials.
-/

section

namespace NilBohr

open Polynomial

/-- A finite sum of squares of real polynomials is nonconstant whenever at
least one summand is nonconstant. The proof extracts the coefficient at twice
the largest coordinate degree, so no cancellation of the top degree is hidden. -/
theorem natDegree_sum_squares_pos {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ℝ) (h : ∃ i ∈ s, 0 < (p i).natDegree) :
    0 < (∑ i ∈ s, (p i) ^ 2).natDegree := by
  classical
  obtain ⟨i, hi, hiPos⟩ := h
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun k => (p k).natDegree) ⟨i, hi⟩
  have hD : 0 < (p j).natDegree := hiPos.trans_le (hmax i hi)
  have hpj : p j ≠ 0 := by
    intro hzero
    simp only [hzero, Polynomial.natDegree_zero] at hD
    exact (lt_irrefl 0) hD
  have htop : (p j).coeff (p j).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hpj
  have hcoeff : (∑ k ∈ s, (p k) ^ 2).coeff ((p j).natDegree + (p j).natDegree) =
      ∑ k ∈ s, ((p k).coeff (p j).natDegree) ^ 2 := by
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro k hk
    rw [pow_two, Polynomial.coeff_mul_add_eq_of_natDegree_le (hmax k hk) (hmax k hk),
      pow_two]
  have hpos : 0 < (∑ k ∈ s, (p k) ^ 2).coeff ((p j).natDegree + (p j).natDegree) := by
    rw [hcoeff]
    apply Finset.sum_pos' (fun k hk => sq_nonneg _)
    exact ⟨j, hj, sq_pos_of_ne_zero htop⟩
  exact (Nat.add_pos_left hD _).trans_le (Polynomial.le_natDegree_of_ne_zero hpos.ne')

/-- A level set of a nonconstant real polynomial is finite. -/
theorem finite_polynomial_level_set (p : Polynomial ℝ) (hp : 0 < p.natDegree) (c : ℝ) :
    Set.Finite {t : ℝ | p.eval t = c} := by
  have hne : p - C c ≠ 0 := by
    intro heq
    have hpC : p = C c := sub_eq_zero.mp heq
    rw [hpC, Polynomial.natDegree_C] at hp
    exact (lt_irrefl 0) hp
  simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    using Polynomial.finite_setOfPred_isRoot hne

/-- Finitely many nonconstant polynomials cannot cover an interval with one
prescribed level set. The witnessing point lies in the open interval. -/
theorem exists_avoiding_finite_polynomial_levels {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ℝ) (hp : ∀ i ∈ s, 0 < (p i).natDegree)
    (a b c : ℝ) (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ i ∈ s, (p i).eval t ≠ c := by
  classical
  let bad : Set ℝ := ⋃ i ∈ (↑s : Set ι), {t : ℝ | (p i).eval t = c}
  have hbad : bad.Finite := by
    apply s.finite_toSet.biUnion
    intro i hi
    exact finite_polynomial_level_set (p i) (hp i hi) c
  obtain ⟨t, ht, hnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finite hbad
  refine ⟨t, ht, ?_⟩
  intro i hi heq
  apply hnot
  simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
  exact ⟨i, hi, heq⟩

/-- The abstract finite-minimum nonconstancy argument of Lemma 3.4.
No regularity of the selecting function is needed. -/
theorem finite_polynomial_selection_not_constant {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ℝ) (hp : ∀ i ∈ s, 0 < (p i).natDegree)
    (a b : ℝ) (hab : a < b) (F : ℝ → ℝ)
    (hselect : ∀ t ∈ Set.Icc a b, ∃ i ∈ s, F t = (p i).eval t) :
    ¬ ∃ c : ℝ, ∀ t ∈ Set.Icc a b, F t = c := by
  rintro ⟨c, hc⟩
  obtain ⟨t, ht, havoid⟩ := exists_avoiding_finite_polynomial_levels s p hp a b c hab
  have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨i, hi, heq⟩ := hselect t ht'
  exact havoid i hi (heq.symm.trans (hc t ht'))

/-- The compactness mechanism behind the uniform oscillation bound (3.17).
Continuity in the family parameter, and nonconstancy of each member, give one
positive oscillation lower bound for the entire compact family. The assumptions
are explicit: applying this to the paper's family still requires constructing
that family and proving its compactness. -/
theorem compact_family_uniform_oscillation {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun x => f x t))
    (hvar : ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1,
      ∃ v ∈ Set.Icc (0 : ℝ) 1, f x u ≠ f x v) :
    ∃ η > (0 : ℝ), ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1,
      ∃ v ∈ Set.Icc (0 : ℝ) 1, η ≤ |f x u - f x v| := by
  classical
  let U : ℕ → Set X := fun n =>
    ⋃ (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 1),
    ⋃ (v : ℝ) (_ : v ∈ Set.Icc (0 : ℝ) 1),
      {x : X | 1 / (n + 1 : ℝ) < |f x u - f x v|}
  have hUopen : ∀ n, IsOpen (U n) := by
    intro n
    apply isOpen_iUnion
    intro u
    apply isOpen_iUnion
    intro hu
    apply isOpen_iUnion
    intro v
    apply isOpen_iUnion
    intro hv
    exact isOpen_lt continuous_const ((hcont u hu).sub (hcont v hv)).abs
  have hcover : K ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨u, hu, v, hv, hne⟩ := hvar x hx
    have hpos : 0 < |f x u - f x v| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨n, u, hu, v, hv, hn⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUopen hcover
  let N : ℕ := s.sup id
  refine ⟨1 / (N + 1 : ℝ), by positivity, ?_⟩
  intro x hx
  have hxU := hs hx
  simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq] at hxU
  obtain ⟨n, hn, u, hu, v, hv, hlt⟩ := hxU
  refine ⟨u, hu, v, hv, ?_⟩
  have hnN : n ≤ N := Finset.le_sup (f := id) hn
  have hnR : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnN 1
  exact (one_div_le_one_div_of_le (by positivity) hnR).trans hlt.le

end NilBohr
end

/-! ## MatrixPolynomialOscillation -/

/-!
# Polynomial energy and unitriangular coordinates

The sum of squares in the lattice-minimum size function cannot be constant
along a nonconstant polynomial unitriangular curve, even after multiplication
by any fixed unitriangular matrix. This supplies the algebraic part of
Lemma 3.4 and the coordinate chart needed for the normalized compact family.
-/

section

noncomputable section

namespace NilBohr.MatrixPolynomialOscillation

open Polynomial Matrix WeightedMatrices PolynomialRounding
open scoped BigOperators

variable {n : ℕ}

/-- Coordinates strictly above the diagonal. -/
abbrev OffDiagonal (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- The standard affine coordinate chart of the unitriangular group. -/
def coordinateMatrix {R : Type*} [Zero R] [One R]
    (x : OffDiagonal n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if h : i < j then x ⟨(i, j), h⟩ else if i = j then 1 else 0

theorem unitUpper_coordinateMatrix {R : Type*} [Zero R] [One R]
    (x : OffDiagonal n → R) : UnitUpper (coordinateMatrix x) := by
  constructor
  · intro i j hji
    simp [coordinateMatrix, not_lt_of_ge hji.le, ne_of_gt hji]
  · intro i
    simp [coordinateMatrix]

theorem coordinateMatrix_injective {R : Type*} [Zero R] [One R] :
    Function.Injective (coordinateMatrix (n := n) (R := R)) := by
  intro x y h
  funext ij
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) R => A ij.val.1 ij.val.2) h
  simpa only [coordinateMatrix, dite_eq_left ij.property] using he

theorem continuous_coordinateMatrix :
    Continuous (coordinateMatrix (n := n) (R := ℝ)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hij : i < j
  · simpa only [coordinateMatrix, dite_eq_left hij] using
      (continuous_apply (⟨(i, j), hij⟩ : OffDiagonal n))
  · simp only [coordinateMatrix, dite_eq_right hij]
    exact continuous_const

/-- Right multiplication by a unitriangular matrix is injective. The proof
uses only triangular back-substitution, not a chosen inverse. -/
theorem mul_right_injective_unitUpper {R : Type*} [Ring R]
    (C : Matrix (Fin n) (Fin n) R) (hC : UnitUpper C) :
    Function.Injective (fun A : Matrix (Fin n) (Fin n) R => A * C) := by
  have hzero : ∀ A : Matrix (Fin n) (Fin n) R, A * C = 0 → A = 0 := by
    intro A hA
    have hentry : ∀ m : ℕ, ∀ j : Fin n, j.val = m → ∀ i, A i j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro j hj i
        have hm := congrArg (fun B : Matrix (Fin n) (Fin n) R => B i j) hA
        rw [Matrix.mul_apply, Finset.sum_eq_single j] at hm
        · simpa only [hC.2 j, mul_one, Matrix.zero_apply] using hm
        · intro k hk hkj
          by_cases hlt : k < j
          · rw [ih k.val (by have hk : k.val < j.val := hlt; omega) k rfl i, zero_mul]
          · have hjk : j < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hkj)
            rw [hC.1 k j hjk, mul_zero]
        · simp
    ext i j
    exact hentry j.val j rfl i
  intro A B h
  change A * C = B * C at h
  have hz : (A - B) * C = 0 := by rw [sub_mul, h, sub_self]
  exact sub_eq_zero.mp (hzero (A - B) hz)

def constantMatrix (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] := fun i j => Polynomial.C (C i j)

theorem unitUpper_constantMatrix (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : UnitUpper C) : UnitUpper (constantMatrix C) := by
  constructor
  · intro i j hji
    simp [constantMatrix, hC.1 i j hji]
  · intro i
    simp [constantMatrix, hC.2 i]

@[simp] theorem evalMat_constantMatrix (C : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    evalMat (constantMatrix C) t = C := by
  ext i j
  simp [constantMatrix, evalMat]

/-- Some strictly upper entry stays nonconstant after every fixed
unitriangular right translation of a nonconstant polynomial curve. -/
theorem exists_pos_natDegree_mul_constant
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : UnitUpper C)
    (u v : ℝ) (huv : evalMat Q u ≠ evalMat Q v) :
    ∃ i j : Fin n, i < j ∧ 0 < ((Q * constantMatrix C) i j).natDegree := by
  by_contra! h
  apply huv
  apply mul_right_injective_unitUpper C hC
  change evalMat Q u * C = evalMat Q v * C
  suffices heq : evalMat (Q * constantMatrix C) u = evalMat (Q * constantMatrix C) v by
    simpa only [evalMat_mul, evalMat_constantMatrix] using heq
  have hprod := unitUpper_mul Q (constantMatrix C) hQ (unitUpper_constantMatrix C hC)
  ext i j
  by_cases hij : i < j
  · have hp := Polynomial.eq_C_of_natDegree_le_zero (h i j hij)
    change ((Q * constantMatrix C) i j).eval u = ((Q * constantMatrix C) i j).eval v
    rw [hp]
    simp only [Polynomial.eval_C]
  · rcases lt_or_eq_of_le (le_of_not_gt hij) with hji | hji
    · simp [evalMat, hprod.1 i j hji]
    · subst j
      simp [evalMat, hprod.2 i]

/-- The polynomial whose values are the squared strictly-upper coordinate
norms used by the size function. -/
def energyPolynomial (Q : Matrix (Fin n) (Fin n) ℝ[X]) : ℝ[X] :=
  ∑ i, ∑ j, if i < j then (Q i j) ^ 2 else 0

theorem energyPolynomial_natDegree_pos
    (Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hQ : ∃ i j : Fin n, i < j ∧ 0 < (Q i j).natDegree) :
    0 < (energyPolynomial Q).natDegree := by
  classical
  let p : Fin n × Fin n → ℝ[X] := fun ij => if ij.1 < ij.2 then Q ij.1 ij.2 else 0
  have hp : ∃ ij ∈ (Finset.univ : Finset (Fin n × Fin n)), 0 < (p ij).natDegree := by
    obtain ⟨i, j, hij, hdeg⟩ := hQ
    exact ⟨(i, j), Finset.mem_univ _, by simpa [p, hij] using hdeg⟩
  have hid : energyPolynomial Q = ∑ ij : Fin n × Fin n, (p ij) ^ 2 := by
    simp only [energyPolynomial, Fintype.sum_prod_type, p]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp
  rw [hid]
  exact natDegree_sum_squares_pos Finset.univ p hp

theorem translated_energyPolynomial_natDegree_pos
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : UnitUpper C)
    (u v : ℝ) (huv : evalMat Q u ≠ evalMat Q v) :
    0 < (energyPolynomial (Q * constantMatrix C)).natDegree :=
  energyPolynomial_natDegree_pos _ (exists_pos_natDegree_mul_constant Q hQ C hC u v huv)

theorem eval_energyPolynomial (Q : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    (energyPolynomial Q).eval t =
      ∑ i, ∑ j, if i < j then (evalMat Q t i j) ^ 2 else 0 := by
  simp only [energyPolynomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> simp [evalMat]

/-- Polynomial matrices associated to the coefficient chart. -/
def coefficientMatrix (D : ℕ) (a : OffDiagonal n → Fin (D + 1) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  coordinateMatrix (fun ij => coefficientPolynomial D (a ij))

theorem evalMat_coefficientMatrix (D : ℕ) (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (t : ℝ) :
    evalMat (coefficientMatrix D a) t = coordinateMatrix (coefficientCurve D a t) := by
  ext i j
  simp only [coefficientMatrix, evalMat, coordinateMatrix]
  split_ifs <;> simp [coefficientCurve, coefficientPolynomial_eval]

theorem normalized_coefficientMatrix_endpoints_distinct (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (ha : a ∈ normalizedPolynomialCurves D ρ) :
    evalMat (coefficientMatrix D a) 0 ≠ evalMat (coefficientMatrix D a) 1 := by
  intro heq
  rw [evalMat_coefficientMatrix, evalMat_coefficientMatrix] at heq
  have heq' := coordinateMatrix_injective heq
  have hnorm := ha.2
  rw [heq', sub_self, norm_zero] at hnorm
  linarith

/-- A finite selection of translated energy polynomials cannot stay
constant on any nondegenerate real interval. Continuity of the selection
is not needed for this purely algebraic assertion. -/
theorem finite_energy_selection_varies
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (u v : ℝ) (huv : evalMat Q u ≠ evalMat Q v)
    (S : Finset (Matrix (Fin n) (Fin n) ℝ)) (hS : ∀ C ∈ S, UnitUpper C)
    (a b : ℝ) (hab : a < b) (F : ℝ → ℝ)
    (hselect : ∀ t ∈ Set.Icc a b, ∃ C ∈ S,
      F t = ∑ i, ∑ j, if i < j then ((evalMat Q t * C) i j) ^ 2 else 0) :
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, F s ≠ F t := by
  have hpos : ∀ C ∈ S, 0 < (energyPolynomial (Q * constantMatrix C)).natDegree := by
    intro C hC
    exact translated_energyPolynomial_natDegree_pos Q hQ C (hS C hC) u v huv
  have hsel : ∀ t ∈ Set.Icc a b, ∃ C ∈ S,
      F t = (energyPolynomial (Q * constantMatrix C)).eval t := by
    intro t ht
    obtain ⟨C, hC, heq⟩ := hselect t ht
    refine ⟨C, hC, ?_⟩
    simpa only [eval_energyPolynomial, evalMat_mul, evalMat_constantMatrix] using heq
  have hn := finite_polynomial_selection_not_constant S
    (fun C => energyPolynomial (Q * constantMatrix C)) hpos a b hab F hsel
  by_contra! h
  apply hn
  refine ⟨F a, ?_⟩
  intro t ht
  exact (h a ⟨le_rfl, hab.le⟩ t ht).symm

/-- In the normalized coefficient family, the positive endpoint displacement
supplies the nonconstant-curve hypothesis in `finite_energy_selection_varies`. -/
theorem normalized_finite_energy_selection_varies
    (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (ha : a ∈ normalizedPolynomialCurves D ρ)
    (S : Finset (Matrix (Fin n) (Fin n) ℝ)) (hS : ∀ C ∈ S, UnitUpper C)
    (F : (OffDiagonal n → ℝ) → ℝ)
    (hselect : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ C ∈ S,
      F (coefficientCurve D a t) =
        ∑ i, ∑ j, if i < j then
          ((coordinateMatrix (coefficientCurve D a t) * C) i j) ^ 2 else 0) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      F (coefficientCurve D a u) ≠ F (coefficientCurve D a v) := by
  apply finite_energy_selection_varies (coefficientMatrix D a)
    (unitUpper_coordinateMatrix _) 0 1
    (normalized_coefficientMatrix_endpoints_distinct D ρ hρ a ha)
    S hS 0 1 zero_lt_one (fun t => F (coefficientCurve D a t))
  simpa only [evalMat_coefficientMatrix] using hselect

end NilBohr.MatrixPolynomialOscillation
end
end

/-! ## UniformSampling -/

/-!
# Real-parameter meshes and shell sampling

Analytic ingredients in Lemma 3.5 of Alweiss--Farhangi,
arXiv:2610.16605v4. The mesh parameter is a positive real number, not
an integer. The shell argument keeps a strict margin from boundaries.
-/

section

namespace NilBohr

/-- A point within a quarter-shell of its midpoint has the expected shell index. -/
theorem floor_eq_of_near_shell_midpoint (h y : ℝ) (hh : 0 < h) (z : ℤ)
    (hy : |y - ((z : ℝ) + 1 / 2) * h| < h / 4) :
    Int.floor (y / h) = z := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hy
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hh).mpr
    nlinarith
  · apply (div_lt_iff₀ hh).mpr
    nlinarith

/-- The lower integer mesh approximates every point of `[0,1]`, including
the right endpoint, for an arbitrary positive real mesh parameter. -/
theorem floor_mesh_approximation (T u : ℝ) (hT : 0 < T)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let j := Nat.floor (T * u)
    j ≤ Nat.floor T ∧ (j : ℝ) / T ∈ Set.Icc (0 : ℝ) 1 ∧
      |(j : ℝ) / T - u| < 1 / T := by
  let j := Nat.floor (T * u)
  have hjlo : (j : ℝ) ≤ T * u := Nat.floor_le (mul_nonneg hT.le hu.1)
  have hjhi : T * u < (j : ℝ) + 1 := Nat.lt_floor_add_one (T * u)
  have hju : (j : ℝ) / T ≤ u := (div_le_iff₀ hT).mpr (by nlinarith)
  refine ⟨Nat.floor_mono (by nlinarith [hu.2]), ⟨by positivity, hju.trans hu.2⟩, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hju)]
  calc
    u - (j : ℝ) / T = (T * u - (j : ℝ)) / T := by
      field_simp
    _ < 1 / T := div_lt_div_of_pos_right (by linarith) hT

/-- Uniform continuity on a compact family gives a single mesh threshold
which samples every shell midpoint available in that family. The conclusion
uses exact consecutive integer shell indices, which in particular covers
all residue colors modulo `r`. -/
theorem compact_family_samples_shell_midpoints {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : X × ℝ => f z.1 z.2)
      (K ×ˢ Set.Icc (0 : ℝ) 1))
    (r : ℕ) (h : ℝ) (hh : 0 < h)
    (hmid : ∀ x ∈ K, ∃ z : ℤ, ∀ s : ℕ, s < r →
      ∃ u ∈ Set.Icc (0 : ℝ) 1, f x u = ((z : ℝ) + s + 1 / 2) * h) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ∈ K, ∀ T : ℝ, T₀ ≤ T →
      ∃ z : ℤ, ∀ s : ℕ, s < r → ∃ j : ℕ, j ≤ Nat.floor T ∧
        Int.floor (f x ((j : ℝ) / T) / h) = z + s := by
  have huc := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (h / 4) (by positivity)
  refine ⟨max 1 (1 / δ + 1), le_max_left _ _, ?_⟩
  intro x hx T hTlarge
  have hTone : 1 ≤ T := (le_max_left _ _).trans hTlarge
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one hTone
  have hTδ : 1 / δ < T := by
    have := (le_max_right 1 (1 / δ + 1)).trans hTlarge
    linarith
  have hmesh : 1 / T < δ := by
    apply (div_lt_iff₀ hT).mpr
    have hmul := (div_lt_iff₀ hδ).mp hTδ
    nlinarith
  obtain ⟨z, hz⟩ := hmid x hx
  refine ⟨z, ?_⟩
  intro s hs
  obtain ⟨u, hu, hvalue⟩ := hz s hs
  let j := Nat.floor (T * u)
  obtain ⟨hj, hju, hdist⟩ := floor_mesh_approximation T u hT hu
  refine ⟨j, hj, ?_⟩
  have hnear : |f x ((j : ℝ) / T) - f x u| < h / 4 := by
    have hh' := hclose (x, (j : ℝ) / T) ⟨hx, hju⟩ (x, u) ⟨hx, hu⟩
      (by
        simp only [Prod.dist_eq, dist_self, Real.dist_eq]
        rw [max_eq_right (abs_nonneg ((j : ℝ) / T - u))]
        exact hdist.trans hmesh)
    simpa only [Real.dist_eq] using hh'
  apply floor_eq_of_near_shell_midpoint h (f x ((j : ℝ) / T)) hh (z + s)
  simpa only [hvalue, Int.cast_add, Int.cast_natCast] using hnear

/-- Sufficient oscillation forces a continuous curve to pass through midpoints
of `r` consecutive shells. -/
theorem shell_midpoints_of_oscillation (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (r : ℕ) (hr : 1 ≤ r) (h : ℝ) (hh : 0 < h)
    (hvar : ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f u - f v|) :
    ∃ z : ℤ, ∀ s : ℕ, s < r → ∃ t ∈ Set.Icc (0 : ℝ) 1,
      f t = ((z : ℝ) + s + 1 / 2) * h := by
  obtain ⟨u, hu, v, hv, huv⟩ := hvar
  have hordered : ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ f b - f a := by
    rcases le_total (f u) (f v) with hle | hle
    · refine ⟨u, hu, v, hv, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at huv
      linarith
    · exact ⟨v, hv, u, hu, by simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using huv⟩
  obtain ⟨a, ha, b, hb, hwidth⟩ := hordered
  let z : ℤ := Int.floor (f a / h) + 1
  have hz : (z : ℝ) = (Int.floor (f a / h) : ℝ) + 1 := by simp [z]
  have hfloor : (Int.floor (f a / h) : ℝ) * h ≤ f a :=
    (le_div_iff₀ hh).mp (Int.floor_le (f a / h))
  have hnext : f a < ((Int.floor (f a / h) : ℝ) + 1) * h :=
    (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (f a / h))
  refine ⟨z, ?_⟩
  intro s hs
  have hsR : (s : ℝ) ≤ r := by exact_mod_cast hs.le
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlower : f a ≤ ((z : ℝ) + s + 1 / 2) * h := by
    rw [hz]
    have hpos := mul_nonneg (show (0 : ℝ) ≤ s + 1 / 2 by positivity) hh.le
    nlinarith
  have hupper : ((z : ℝ) + s + 1 / 2) * h ≤ f b := by
    rw [hz]
    have hsr := mul_le_mul_of_nonneg_right (show (s : ℝ) + 3 / 2 ≤ r + 2 by linarith) hh.le
    have hrr := mul_le_mul_of_nonneg_right (show (r : ℝ) + 2 ≤ 20 * r by linarith) hh.le
    nlinarith
  exact isPreconnected_Icc.intermediate_value ha hb hcont ⟨hlower, hupper⟩

/-- Abstract form of the analytic part of Lemma 3.5: every sufficiently fine
real-parameter mesh of every curve in the compact family hits `r` consecutive
shell indices. -/
theorem compact_family_uniform_shell_sampling {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : X × ℝ => f z.1 z.2)
      (K ×ˢ Set.Icc (0 : ℝ) 1))
    (r : ℕ) (hr : 1 ≤ r) (h : ℝ) (hh : 0 < h)
    (hvar : ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f x u - f x v|) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ∈ K, ∀ T : ℝ, T₀ ≤ T →
      ∃ z : ℤ, ∀ s : ℕ, s < r → ∃ j : ℕ, j ≤ Nat.floor T ∧
        Int.floor (f x ((j : ℝ) / T) / h) = z + s := by
  apply compact_family_samples_shell_midpoints K hK f hcont r h hh
  intro x hx
  have hg : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
  have hfx : ContinuousOn (f x) (Set.Icc (0 : ℝ) 1) :=
    hcont.comp hg.continuousOn (fun t ht => ⟨hx, ht⟩)
  exact shell_midpoints_of_oscillation (f x) hfx r hr h hh (hvar x hx)

/-- Any consecutive block of `r` integer shell indices contains every residue
class modulo `r`. -/
theorem consecutive_shell_indices_cover_residues (z : ℤ) (r : ℕ) (hr : 0 < r)
    (c : ℕ) (hc : c < r) :
    ∃ s : ℕ, s < r ∧ (z + s) % (r : ℤ) = (c : ℤ) := by
  let s : ℕ := (((c : ℤ) - z) % (r : ℤ)).toNat
  have hrZ : (0 : ℤ) < r := by exact_mod_cast hr
  have hnonneg : 0 ≤ ((c : ℤ) - z) % (r : ℤ) := Int.emod_nonneg _ hrZ.ne'
  have hs : s < r := (Int.toNat_lt_of_ne_zero hr.ne').mpr (Int.emod_lt_of_pos _ hrZ)
  have hcast : (s : ℤ) = ((c : ℤ) - z) % (r : ℤ) := Int.toNat_of_nonneg hnonneg
  refine ⟨s, hs, ?_⟩
  rw [hcast, Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt]
  · exact Int.natCast_nonneg c
  · exact_mod_cast hc

/-- Full abstract all-color sampling statement of Lemma 3.5. The actual
polynomial family and the actual size function remain parameters, with
compactness, continuity, and the oscillation bound required explicitly. -/
theorem compact_family_uniform_all_color_sampling {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : X × ℝ => f z.1 z.2)
      (K ×ˢ Set.Icc (0 : ℝ) 1))
    (r : ℕ) (hr : 1 ≤ r) (h : ℝ) (hh : 0 < h)
    (hvar : ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f x u - f x v|) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ∈ K, ∀ T : ℝ, T₀ ≤ T →
      ∀ c : ℕ, c < r → ∃ j : ℕ, j ≤ Nat.floor T ∧
        Int.floor (f x ((j : ℝ) / T) / h) % (r : ℤ) = (c : ℤ) := by
  obtain ⟨T₀, hT₀, hsample⟩ := compact_family_uniform_shell_sampling K hK f hcont r hr h hh hvar
  refine ⟨T₀, hT₀, ?_⟩
  intro x hx T hT c hc
  obtain ⟨z, hz⟩ := hsample x hx T hT
  obtain ⟨s, hs, hcolor⟩ := consecutive_shell_indices_cover_residues z r (by omega) c hc
  obtain ⟨j, hj, hindex⟩ := hz s hs
  exact ⟨j, hj, by rw [hindex]; exact hcolor⟩

end NilBohr
end

/-! ## FirstExit -/

/-!
# The real first-exit argument

The scalar topological step of Proposition 3.7 in Alweiss--Farhangi,
arXiv:2610.16605v4. First exit is taken at a real time, not rounded to
an integer. The sampling hypothesis is isolated explicitly from the
topological deduction.
-/

section

namespace NilBohr

/-- A continuous function which reaches a level above its initial value has
a first real crossing, and stays below that level up to the crossing. -/
theorem exists_first_real_crossing (f : ℝ → ℝ) (hf : Continuous f)
    (ρ J : ℝ) (hstart : f 0 < ρ)
    (hcross : ∃ u ∈ Set.Icc (0 : ℝ) J, ρ ≤ f u) :
    ∃ T ∈ Set.Icc (0 : ℝ) J, f T = ρ ∧
      ∀ u ∈ Set.Icc (0 : ℝ) T, f u ≤ ρ := by
  classical
  let A : Set ℝ := Set.Icc 0 J ∩ {t : ℝ | f t = ρ}
  have hAcompact : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  have hAnonempty : A.Nonempty := by
    obtain ⟨u, hu, hfu⟩ := hcross
    have hroot := intermediate_value_Icc hu.1 hf.continuousOn ⟨hstart.le, hfu⟩
    obtain ⟨t, ht, hft⟩ := hroot
    exact ⟨t, ⟨⟨ht.1, ht.2.trans hu.2⟩, hft⟩⟩
  obtain ⟨T, hT, hmin⟩ := hAcompact.exists_isMinOn hAnonempty continuousOn_id
  refine ⟨T, hT.1, hT.2, ?_⟩
  intro u hu
  by_contra hbad
  have hfu : ρ < f u := lt_of_not_ge hbad
  have hroot := intermediate_value_Icc hu.1 hf.continuousOn ⟨hstart.le, hfu.le⟩
  obtain ⟨v, hv, hfv⟩ := hroot
  have hvA : v ∈ A := ⟨⟨hv.1, hv.2.trans (hu.2.trans hT.1.2)⟩, hfv⟩
  have hTv : T ≤ v := hmin hvA
  have huT : u = T := le_antisymm hu.2 (hTv.trans hv.2)
  rw [huT, hT.2] at hfu
  exact (lt_irrefl ρ) hfu

/-- A strict initial bound forces every first crossing to occur after the
prescribed initial time. -/
theorem first_real_crossing_after_initial_interval (f : ℝ → ℝ) (hf : Continuous f)
    (ρ J T₀ : ℝ) (hstart : f 0 < ρ)
    (hinitial : ∀ t ∈ Set.Icc (0 : ℝ) T₀, f t < ρ)
    (hcross : ∃ u ∈ Set.Icc (0 : ℝ) J, ρ ≤ f u) :
    ∃ T ∈ Set.Icc (0 : ℝ) J, T₀ < T ∧ f T = ρ ∧
      ∀ u ∈ Set.Icc (0 : ℝ) T, f u ≤ ρ := by
  obtain ⟨T, hT, hlevel, hbefore⟩ := exists_first_real_crossing f hf ρ J hstart hcross
  refine ⟨T, hT, ?_, hlevel, hbefore⟩
  by_contra hbad
  have hsmall := hinitial T ⟨hT.1, le_of_not_gt hbad⟩
  rw [hlevel] at hsmall
  exact (lt_irrefl ρ) hsmall

/-- The omitted-color contradiction using a first *real* crossing. The
sampling hypothesis need only hold for curves stopped exactly at the first
crossing, and its sample range is explicitly `0,...,floor(T)`. -/
theorem no_real_excursion_of_omitted_color {Color : Type*}
    (f : ℝ → ℝ) (hf : Continuous f) (ρ J T₀ : ℝ)
    (hstart : f 0 < ρ)
    (hinitial : ∀ t ∈ Set.Icc (0 : ℝ) T₀, f t < ρ)
    (color : ℕ → Color) (omitted : Color)
    (hsample : ∀ T ∈ Set.Icc (0 : ℝ) J, T₀ < T → f T = ρ →
      (∀ u ∈ Set.Icc (0 : ℝ) T, f u ≤ ρ) →
      ∃ j : ℕ, j ≤ Nat.floor T ∧ color j = omitted)
    (homit : ∀ j : ℕ, j ≤ Nat.floor J → color j ≠ omitted) :
    ∀ t ∈ Set.Icc (0 : ℝ) J, f t < ρ := by
  intro t ht
  by_contra hbad
  have hcross : ∃ u ∈ Set.Icc (0 : ℝ) J, ρ ≤ f u := ⟨t, ht, le_of_not_gt hbad⟩
  obtain ⟨T, hT, hlarge, hlevel, hbefore⟩ :=
    first_real_crossing_after_initial_interval f hf ρ J T₀ hstart hinitial hcross
  obtain ⟨j, hj, hcolor⟩ := hsample T hT hlarge hlevel hbefore
  exact homit j (hj.trans (Nat.floor_mono hT.2)) hcolor

end NilBohr
end

/-! ## NormalizedColoring -/

/-!
# Shell coloring and confinement of polynomial curves

This file connects the concrete compact coefficient family, uniform
all-color sampling, initial flatness, and the real first-exit argument.
The size function `F` is an explicit parameter: its continuity and
nonconstancy on normalized curves remain hypotheses, rather than being
assumed silently or encoded as axioms.
-/

section

noncomputable section

namespace NilBohr

variable {ι : Type*} [Fintype ι]

/-- Rescaling real time in coefficient coordinates. -/
def rescaleCoefficients (D : ℕ) (a : ι → Fin (D + 1) → ℝ) (T : ℝ) :
    ι → Fin (D + 1) → ℝ := fun i j => a i j * T ^ (j : ℕ)

omit [Fintype ι] in
theorem coefficientCurve_rescale (D : ℕ) (a : ι → Fin (D + 1) → ℝ) (T u : ℝ) :
    coefficientCurve D (rescaleCoefficients D a T) u = coefficientCurve D a (T * u) := by
  ext i
  simp only [coefficientCurve, rescaleCoefficients, mul_pow, mul_assoc]

omit [Fintype ι] in
theorem continuous_coefficientCurve_time (D : ℕ) (a : ι → Fin (D + 1) → ℝ) :
    Continuous (coefficientCurve D a) :=
  (continuous_coefficientCurve D).comp (continuous_const.prodMk continuous_id)

/-- A curve stopped at an escape radius at most `1/2`, starting in the
half-unit ball and staying within that radius, rescales into the concrete
normalized compact family. -/
theorem rescale_mem_normalizedPolynomialCurves (D : ℕ)
    (a : ι → Fin (D + 1) → ℝ) (ρ T : ℝ) (hT : 0 ≤ T) (hρ : ρ ≤ 1 / 2)
    (hstart : ‖coefficientCurve D a 0‖ ≤ 1 / 2)
    (hlevel : ‖coefficientCurve D a T - coefficientCurve D a 0‖ = ρ)
    (hbefore : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖coefficientCurve D a t - coefficientCurve D a 0‖ ≤ ρ) :
    rescaleCoefficients D a T ∈ normalizedPolynomialCurves D ρ := by
  constructor
  · intro u hu
    rw [coefficientCurve_rescale]
    have hTu : T * u ∈ Set.Icc (0 : ℝ) T :=
      ⟨mul_nonneg hT hu.1, by nlinarith [hu.2]⟩
    calc
      ‖coefficientCurve D a (T * u)‖ ≤
          ‖coefficientCurve D a (T * u) - coefficientCurve D a 0‖ +
            ‖coefficientCurve D a 0‖ := norm_le_norm_sub_add _ _
      _ ≤ ρ + 1 / 2 := add_le_add (hbefore (T * u) hTu) hstart
      _ ≤ 1 := by linarith
  · simpa only [coefficientCurve_rescale, mul_one, mul_zero] using hlevel

/-- Existence of one uniform shell width and mesh threshold for the concrete
normalized coefficient family. `F` is required to be continuous and to
separate two points on every curve in that family. -/
theorem normalized_family_uniform_sampling (D : ℕ) (ρ : ℝ)
    (F : (ι → ℝ) → ℝ) (hF : Continuous F)
    (hvar : ∀ a ∈ normalizedPolynomialCurves (ι := ι) D ρ,
      ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
        F (coefficientCurve D a u) ≠ F (coefficientCurve D a v))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ a ∈ normalizedPolynomialCurves (ι := ι) D ρ,
        ∀ T : ℝ, T₀ ≤ T → ∀ c : ℕ, c < r →
          ∃ j : ℕ, j ≤ Nat.floor T ∧
            Int.floor (F (coefficientCurve D a ((j : ℝ) / T)) / h) % (r : ℤ) = c := by
  let K := normalizedPolynomialCurves (ι := ι) D ρ
  let f := fun (a : ι → Fin (D + 1) → ℝ) (t : ℝ) => F (coefficientCurve D a t)
  have hK : IsCompact K := isCompact_normalizedPolynomialCurves D ρ
  have hparam : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun a => f a t) := by
    intro t ht
    exact hF.comp (continuous_coefficientCurve_at D t)
  obtain ⟨η, hη, hosc⟩ := compact_family_uniform_oscillation K hK f hparam hvar
  let h : ℝ := η / (20 * r)
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hh : 0 < h := div_pos hη (by positivity)
  have hwidth : (20 : ℝ) * r * h = η := by
    dsimp [h]
    field_simp
  have hcont : Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => f z.1 z.2) :=
    hF.comp (continuous_coefficientCurve D)
  have hosc' : ∀ a ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f a u - f a v| := by
    simpa only [hwidth] using hosc
  obtain ⟨T₀, hT₀, hsamp⟩ :=
    compact_family_uniform_all_color_sampling K hK f hcont.continuousOn r hr h hh hosc'
  exact ⟨h, hh, T₀, hT₀, hsamp⟩

/-- The initial-flatness estimate applied simultaneously to every coordinate
of a polynomial curve. -/
theorem coefficientCurve_initial_flatness (D : ℕ) (T₀ ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : ℕ, D + 2 ≤ M ∧ ∀ a : ι → Fin (D + 1) → ℝ,
      (∀ n : ℕ, n < M → ‖coefficientCurve D a n‖ ≤ 1 / 2) →
      ∀ t ∈ Set.Icc (0 : ℝ) T₀,
        ‖coefficientCurve D a t - coefficientCurve D a 0‖ < ρ := by
  obtain ⟨M, hM, hflat⟩ := exists_samples_force_initial_flatness D T₀ ρ hρ
  refine ⟨M, hM, ?_⟩
  intro a ha t ht
  apply (pi_norm_lt_iff hρ).mpr
  intro i
  have hsamples : ∀ n : ℕ, n < M → |(coefficientPolynomial D (a i)).eval (n : ℝ)| ≤ 1 / 2 := by
    intro n hn
    have hcoord := (norm_le_pi_norm (coefficientCurve D a n) i).trans (ha n hn)
    simpa only [coefficientPolynomial_eval, coefficientCurve, Real.norm_eq_abs] using hcoord
  have hh := hflat (coefficientPolynomial D (a i))
    (coefficientPolynomial_natDegree_le D (a i)) hsamples t ht
  simpa only [Pi.sub_apply, coefficientCurve, Real.norm_eq_abs, coefficientPolynomial_eval] using hh

/-- The analytic confinement mechanism of Proposition 3.7, now on concrete
polynomial coefficient arrays. One omitted shell color prevents any real
excursion, provided the fixed number of initial samples are canonical-size.
Continuity and polynomial-curve nonconstancy of `F` are still explicit
mathematical hypotheses, not axioms. -/
theorem polynomial_curve_confinement_from_omitted_color
    (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (F : (ι → ℝ) → ℝ) (hF : Continuous F)
    (hvar : ∀ a ∈ normalizedPolynomialCurves (ι := ι) D ρ,
      ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
        F (coefficientCurve D a u) ≠ F (coefficientCurve D a v))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ a : ι → Fin (D + 1) → ℝ, ∀ J : ℝ,
        (∀ n : ℕ, n < M → ‖coefficientCurve D a n‖ ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (F (coefficientCurve D a j) / h) % (r : ℤ) ≠ c) →
          ∀ t ∈ Set.Icc (0 : ℝ) J, ‖coefficientCurve D a t‖ ≤ 1 / 2 + ρ := by
  obtain ⟨h, hh, T₀, hT₀, hsamp⟩ := normalized_family_uniform_sampling D ρ F hF hvar r hr
  obtain ⟨M, hM, hflat⟩ := coefficientCurve_initial_flatness (ι := ι) D T₀ ρ hρ
  refine ⟨h, hh, M, hM, ?_⟩
  intro a J hsamples c hc homit
  let displacement : ℝ → ℝ := fun t => ‖coefficientCurve D a t - coefficientCurve D a 0‖
  have hdiscont : Continuous displacement :=
    ((continuous_coefficientCurve_time D a).sub continuous_const).norm
  have hstart : ‖coefficientCurve D a 0‖ ≤ 1 / 2 := by
    simpa only [Nat.cast_zero] using hsamples 0 (by omega)
  have hzero : displacement 0 < ρ := by simpa [displacement] using hρ
  have hinitial : ∀ t ∈ Set.Icc (0 : ℝ) T₀, displacement t < ρ := hflat a hsamples
  have hsmall : ∀ t ∈ Set.Icc (0 : ℝ) J, displacement t < ρ := by
    apply no_real_excursion_of_omitted_color displacement hdiscont ρ J T₀ hzero hinitial
      (fun j => Int.floor (F (coefficientCurve D a j) / h) % (r : ℤ)) (c : ℤ) ?_ homit
    intro T hTJ hlarge hlevel hbefore
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hlarge.le)
    have hmem := rescale_mem_normalizedPolynomialCurves D a ρ T hT.le hρhalf hstart hlevel hbefore
    obtain ⟨j, hj, hcolor⟩ := hsamp (rescaleCoefficients D a T) hmem T hlarge.le c hc
    refine ⟨j, hj, ?_⟩
    simpa only [coefficientCurve_rescale, mul_div_cancel₀ _ hT.ne'] using hcolor
  intro t ht
  calc
    ‖coefficientCurve D a t‖ ≤ displacement t + ‖coefficientCurve D a 0‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ 1 / 2 + ρ := by linarith [hsmall t ht]

end NilBohr
end
end

/-! ## ActualSizeColoring -/

/-!
# The actual lattice-size shell coloring

This file instantiates the abstract analytic confinement mechanism with the
actual lattice-minimum size function, with no remaining continuity or
oscillation hypotheses. It also changes between polynomial matrices and
their finite coefficient arrays.
-/

section

noncomputable section

namespace NilBohr.ActualSizeColoring

open Polynomial Matrix WeightedMatrices PolynomialRounding
open MatrixPolynomialOscillation SizeFunction
open scoped BigOperators

variable {n : ℕ}

/-- The actual size function in strictly-upper coordinates. -/
def coordinateSize (x : OffDiagonal n → ℝ) : ℝ := size (coordinateMatrix x)

theorem continuous_coordinateSize : Continuous (coordinateSize (n := n)) :=
  continuous_size_comp coordinateMatrix continuous_coordinateMatrix unitUpper_coordinateMatrix

/-- Lemma 3.4 for every normalized polynomial curve. Finite lattice
candidates are obtained from compactness of the actual curve image. -/
theorem normalized_coordinateSize_varies (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (ha : a ∈ normalizedPolynomialCurves D ρ) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      coordinateSize (coefficientCurve D a u) ≠ coordinateSize (coefficientCurve D a v) := by
  classical
  let curve : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => coordinateMatrix (coefficientCurve D a t)
  let K := curve '' Set.Icc (0 : ℝ) 1
  have hcurve : Continuous curve :=
    continuous_coordinateMatrix.comp (continuous_coefficientCurve_time D a)
  have hK : IsCompact K := isCompact_Icc.image hcurve
  have hunit : ∀ A ∈ K, UnitUpper A := by
    rintro _ ⟨t, ht, rfl⟩
    exact unitUpper_coordinateMatrix _
  obtain ⟨S, hS⟩ := finite_selection_on_compact K hK hunit
  let T := S.image (fun C : Lattice n => C.val)
  apply normalized_finite_energy_selection_varies D ρ hρ a ha T ?_ coordinateSize ?_
  · intro C hC
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC
    exact C.property.1
  · intro t ht
    obtain ⟨C, hC, heq⟩ := hS (curve t) (Set.mem_image_of_mem curve ht)
    refine ⟨C.val, Finset.mem_image.mpr ⟨C, hC, rfl⟩, ?_⟩
    exact heq

/-- The actual lattice-size shell coloring has uniform confinement for
degree-bounded polynomial curves. This theorem has no abstract hypotheses
on the size function: continuity and nonconstancy are proved above. -/
theorem actual_size_curve_confinement (D : ℕ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ a : OffDiagonal n → Fin (D + 1) → ℝ, ∀ J : ℝ,
        (∀ k : ℕ, k < M → ‖coefficientCurve D a k‖ ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (coordinateSize (coefficientCurve D a j) / h) % (r : ℤ) ≠ c) →
          ∀ t ∈ Set.Icc (0 : ℝ) J, ‖coefficientCurve D a t‖ ≤ 1 / 2 + ρ :=
  polynomial_curve_confinement_from_omitted_color D ρ hρ hρhalf coordinateSize
    continuous_coordinateSize (normalized_coordinateSize_varies D ρ hρ) r hr

/-- Read the strictly-upper coordinates of a matrix. -/
def matrixCoordinates {R : Type*} (A : Matrix (Fin n) (Fin n) R) : OffDiagonal n → R :=
  fun ij => A ij.val.1 ij.val.2

theorem coordinateMatrix_matrixCoordinates {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    coordinateMatrix (matrixCoordinates A) = A := by
  ext i j
  by_cases hij : i < j
  · simp [coordinateMatrix, matrixCoordinates, hij]
  · rcases lt_or_eq_of_le (le_of_not_gt hij) with hji | hji
    · simp [coordinateMatrix, hij, ne_of_gt hji, hA.1 i j hji]
    · subst j
      simp [coordinateMatrix, hA.2 i]

theorem coefficientPolynomial_of_coeff (D : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ D) :
    coefficientPolynomial D (fun j => p.coeff (j : ℕ)) = p := by
  classical
  ext j
  by_cases hj : j < D + 1
  · simp only [coefficientPolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · rw [coefficientPolynomial, Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

def matrixCoefficients (D : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ[X]) :
    OffDiagonal n → Fin (D + 1) → ℝ := fun ij j => (Q ij.val.1 ij.val.2).coeff j

theorem coefficientCurve_matrixCoefficients (D : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D) (t : ℝ) :
    coefficientCurve D (matrixCoefficients D Q) t = matrixCoordinates (evalMat Q t) := by
  funext ij
  have hp := coefficientPolynomial_of_coeff D (Q ij.val.1 ij.val.2)
    (hdeg ij.val.1 ij.val.2 ij.property)
  have he := congrArg (fun p : ℝ[X] => p.eval t) hp
  simpa only [coefficientPolynomial_eval, coefficientCurve, matrixCoefficients,
    matrixCoordinates, evalMat] using he

theorem coordinateSize_matrixCoefficients (D : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (hdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D) (t : ℝ) :
    coordinateSize (coefficientCurve D (matrixCoefficients D Q) t) = size (evalMat Q t) := by
  rw [coefficientCurve_matrixCoefficients D Q hdeg t, coordinateSize,
    coordinateMatrix_matrixCoordinates _ (unitUpper_evalMat Q hQ t)]

/-- Matrix version of the confinement step in Proposition 3.7. A fixed
initial block of half-unit representatives and one omitted shell color
force all strictly-upper entries into `[-3/4,3/4]` on the entire real interval. -/
theorem actual_size_polynomial_matrix_confinement (D : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ Q : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper Q →
        (∀ i j, i < j → (Q i j).natDegree ≤ D) → ∀ J : ℝ,
        (∀ k : ℕ, k < M → ∀ i j, i < j → |evalMat Q k i j| ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c) →
          ∀ t ∈ Set.Icc (0 : ℝ) J, ∀ i j, i < j → |evalMat Q t i j| ≤ 3 / 4 := by
  obtain ⟨h, hh, M, hM, hconf⟩ :=
    actual_size_curve_confinement (n := n) D (1 / 4) (by norm_num) (by norm_num) r hr
  refine ⟨h, hh, M, hM, ?_⟩
  intro Q hQ hdeg J hsamples c hc homit t ht i j hij
  have hsamples' : ∀ k : ℕ, k < M →
      ‖coefficientCurve D (matrixCoefficients D Q) k‖ ≤ 1 / 2 := by
    intro k hk
    rw [coefficientCurve_matrixCoefficients D Q hdeg]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    intro ij
    exact hsamples k hk ij.val.1 ij.val.2 ij.property
  have homit' : ∀ j : ℕ, j ≤ Nat.floor J →
      Int.floor (coordinateSize (coefficientCurve D (matrixCoefficients D Q) j) / h) %
        (r : ℤ) ≠ c := by
    simpa only [coordinateSize_matrixCoefficients D Q hQ hdeg] using homit
  have hbound := hconf (matrixCoefficients D Q) J hsamples' c hc homit' t ht
  rw [coefficientCurve_matrixCoefficients D Q hdeg] at hbound
  have hcoord := (norm_le_pi_norm (matrixCoordinates (evalMat Q t))
    (⟨(i, j), hij⟩ : OffDiagonal n)).trans hbound
  norm_num [matrixCoordinates, Real.norm_eq_abs] at hcoord ⊢
  exact hcoord

/-- The same actual shell coloring simultaneously bounds every prescribed
positive leading degree by `O(J⁻ʷ)`. A degree smaller than `w` is allowed,
in which case the extracted coefficient is zero. -/
theorem actual_size_polynomial_matrix_coefficient_bound (D : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ Q : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper Q →
        (∀ i j, i < j → (Q i j).natDegree ≤ D) → ∀ J : ℝ, 0 < J →
        (∀ k : ℕ, k < M → ∀ i j, i < j → |evalMat Q k i j| ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c) →
          ∀ i j, i < j → ∀ w : ℕ, 0 < w → (Q i j).natDegree ≤ w →
            |(Q i j).coeff w| ≤
              ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4) / J ^ w := by
  obtain ⟨h, hh, M, hM, hconf⟩ := actual_size_polynomial_matrix_confinement (n := n) D r hr
  refine ⟨h, hh, M, hM, ?_⟩
  intro Q hQ hdeg J hJ hsamples c hc homit i j hij w hw hdegw
  apply abs_coeff_le_of_bounded_interval (Q i j) w hdegw hw J (3 / 4) hJ
  intro t ht
  exact hconf Q hQ hdeg J hsamples c hc homit t ht i j hij

end NilBohr.ActualSizeColoring
end
end

/-! ## FiniteVanDerWaerden -/

/-!
# A uniform finite-interval version of van der Waerden's theorem

The existing Hales--Jewett theorem supplies a finite dimension before a coloring
is chosen. Summing the letters of its words gives the bounded arithmetic
progression required in Section 3.7 of Alweiss--Farhangi, arXiv:2610.16605v4.

Unlike an application of the infinite-coloring version of van der Waerden's
theorem, the bound here is uniform over all colorings.
-/

section

namespace NilBohr

open Finset Combinatorics
open scoped BigOperators

namespace CombinatorialLine

variable {ι : Type*} [Fintype ι] {M : ℕ}

/-- The number of variable positions of a combinatorial line. -/
def step (l : Combinatorics.Line (Fin M) ι) : ℕ :=
  (Finset.univ.filter fun i => l.idxFun i = none).card

/-- The contribution of the fixed positions to the sum of the letters. -/
def base (l : Combinatorics.Line (Fin M) ι) : ℕ :=
  ∑ i, ((l.idxFun i).map Fin.val).getD 0

/-- Nondegeneracy of the combinatorial line gives a strictly positive AP step. -/
theorem step_pos (l : Combinatorics.Line (Fin M) ι) : 0 < step l := by
  classical
  obtain ⟨i, hi⟩ := l.proper
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

/-- Summing the letters maps a combinatorial line to an arithmetic progression. -/
theorem sum_eq_base_add_mul (l : Combinatorics.Line (Fin M) ι) (j : Fin M) :
    (∑ i, (l j i).val) = base l + j.val * step l := by
  classical
  have hentry (i : ι) : (l j i).val =
      ((l.idxFun i).map Fin.val).getD 0 + if l.idxFun i = none then j.val else 0 := by
    cases hi : l.idxFun i with
    | none => simp [hi]
    | some a => simp [hi]
  simp_rw [hentry]
  rw [Finset.sum_add_distrib]
  congr 1
  simp [step, Finset.sum_ite, mul_comm]

/-- Every word has sum bounded by the dimension times the largest letter. -/
theorem sum_le_card_mul_pred (v : ι → Fin M) :
    (∑ i, (v i).val) ≤ Fintype.card ι * (M - 1) := by
  calc
    (∑ i, (v i).val) ≤ ∑ _i : ι, (M - 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (v i).isLt
      omega
    _ = Fintype.card ι * (M - 1) := by simp

end CombinatorialLine

/-- Uniform finite van der Waerden theorem. The bound `W` is chosen before the coloring;
the progression starts at a nonnegative integer and has a strictly positive difference. -/
theorem finite_vanDerWaerden (κ : Type*) [Finite κ] (M : ℕ) (hM : 0 < M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → κ,
      ∃ b q : ℕ, 0 < q ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b := by
  classical
  obtain ⟨ι, inst, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin M) κ
  let _ : Fintype ι := inst
  refine ⟨Fintype.card ι * (M - 1) + 1, by omega, ?_⟩
  intro c
  obtain ⟨l, color, hl⟩ := hι (fun v => c (∑ i, (v i).val))
  let b := CombinatorialLine.base l
  let q := CombinatorialLine.step l
  have hq : 0 < q := CombinatorialLine.step_pos l
  have hsum (j : Fin M) : (∑ i, (l j i).val) = b + j.val * q :=
    CombinatorialLine.sum_eq_base_add_mul l j
  have hmono : ∀ j : ℕ, j < M → c (b + j * q) = color := by
    intro j hj
    rw [← hsum ⟨j, hj⟩]
    exact hl ⟨j, hj⟩
  have hbound : b + (M - 1) * q ≤ Fintype.card ι * (M - 1) := by
    let j : Fin M := ⟨M - 1, by omega⟩
    have hb := CombinatorialLine.sum_le_card_mul_pred (l j)
    rw [hsum j] at hb
    exact hb
  refine ⟨b, q, hq, by omega, ?_⟩
  intro j hj
  have hb : c b = color := by simpa using hmono 0 hM
  exact (hmono j hj).trans hb.symm

/-- The numerical-color version used for the auxiliary box coloring in the paper. -/
theorem finite_vanDerWaerden_fin (r M : ℕ) (hM : 0 < M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → Fin r,
      ∃ b q : ℕ, 0 < q ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b :=
  finite_vanDerWaerden (Fin r) M hM

/-- For progressions of length at least two, both the start and the step are bounded by
the same `W`. This makes the bounded-step denominator clearing in Section 3.7 explicit. -/
theorem finite_vanDerWaerden_bounded_step (r M : ℕ) (hM : 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → Fin r,
      ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b := by
  obtain ⟨W, hW, h⟩ := finite_vanDerWaerden_fin r M (by omega)
  refine ⟨W, hW, ?_⟩
  intro c
  obtain ⟨b, q, hq, hend, hmono⟩ := h c
  have hqle : q ≤ (M - 1) * q := by
    calc
      q = 1 * q := by simp
      _ ≤ (M - 1) * q := Nat.mul_le_mul_right q (by omega)
  exact ⟨b, q, by omega, hq, by omega, hend, hmono⟩

/-- A positive-start version, for the convention that the ambient integers start at one. -/
theorem finite_vanDerWaerden_positive_start (r M : ℕ) (hM : 0 < M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → Fin r,
      ∃ b q : ℕ, 0 < b ∧ 0 < q ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b := by
  obtain ⟨W, hW, h⟩ := finite_vanDerWaerden_fin r M hM
  refine ⟨W + 1, by omega, ?_⟩
  intro c
  obtain ⟨b, q, hq, hend, hmono⟩ := h (fun n => c (n + 1))
  refine ⟨b + 1, q, by omega, hq, by omega, ?_⟩
  intro j hj
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmono j hj

end NilBohr
end

/-! ## BoxProgression -/

/-!
# A uniform progression in one small box

This is the auxiliary finite-box coloring in Proposition 3.7. The finite
van der Waerden bound is chosen before the real sequence. The progression
has a positive, uniformly bounded difference, and every coordinate stays
in an interval of width `1/P` along its first `M` sampled points.
-/

section

noncomputable section

namespace NilBohr.BoxProgression

/-- A bounded scalar determines one of finitely many equal-width bins.
The extra endpoint bin allows the closed input interval `[-1/2,1/2]`. -/
def boxIndex (P : ℕ) (x : ℝ) (hx : |x| ≤ 1 / 2) : Fin (P + 1) :=
  ⟨Nat.floor ((P : ℝ) * (x + 1 / 2)), by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    have hhi := (abs_le.mp hx).2
    nlinarith [Nat.cast_nonneg (α := ℝ) P]⟩

theorem boxIndex_interval (P : ℕ) (hP : 0 < P) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    x ∈ Set.Icc ((boxIndex P x hx).val / (P : ℝ) - 1 / 2)
      ((boxIndex P x hx).val / (P : ℝ) - 1 / 2 + 1 / P) := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hxlo := (abs_le.mp hx).1
  have hnonneg : 0 ≤ (P : ℝ) * (x + 1 / 2) :=
    mul_nonneg hPR.le (by linarith)
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one ((P : ℝ) * (x + 1 / 2))
  change x ∈ Set.Icc
    ((Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) / P - 1 / 2)
    ((Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) / P - 1 / 2 + 1 / P)
  have hlo' : (Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) / P ≤ x + 1 / 2 := by
    apply (div_le_iff₀ hPR).mpr
    nlinarith
  have hhi' : x + 1 / 2 <
      ((Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) + 1) / P := by
    apply (lt_div_iff₀ hPR).mpr
    nlinarith
  rw [add_div] at hhi'
  constructor <;> linarith

/-- Uniform extraction of a bounded-step progression lying in one fine
coordinate box. The number of coordinates, `P`, and `M` determine `W`,
independently of every value of the sequence. -/
theorem finite_box_progression (ι : Type*) [Fintype ι]
    (P M : ℕ) (hP : 0 < P) (hM : 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∀ R : ℕ → ι → ℝ,
      (∀ k i, |R k i| ≤ 1 / 2) →
      ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
        ∃ lo : ι → ℝ, ∀ k : ℕ, k < M → ∀ i,
          R (b + k * q) i ∈ Set.Icc (lo i) (lo i + 1 / (P : ℝ)) := by
  classical
  obtain ⟨W, hW, hmono⟩ := finite_vanDerWaerden (ι → Fin (P + 1)) M (by omega)
  refine ⟨W, hW, ?_⟩
  intro R hR
  let coloring : ℕ → ι → Fin (P + 1) := fun k i => boxIndex P (R k i) (hR k i)
  obtain ⟨b, q, hq, hend, hconstant⟩ := hmono coloring
  have hqle : q ≤ (M - 1) * q := by
    calc
      q = 1 * q := by simp
      _ ≤ (M - 1) * q := Nat.mul_le_mul_right q (by omega)
  refine ⟨b, q, by omega, hq, by omega, hend,
    (fun i => ((coloring b i).val : ℝ) / P - 1 / 2), ?_⟩
  intro k hk i
  have hindex := congrArg (fun f : ι → Fin (P + 1) => (f i).val) (hconstant k hk)
  have hb := boxIndex_interval P hP (R (b + k * q) i) (hR (b + k * q) i)
  change R (b + k * q) i ∈ Set.Icc
    (((coloring (b + k * q) i).val : ℝ) / P - 1 / 2)
    (((coloring (b + k * q) i).val : ℝ) / P - 1 / 2 + 1 / P) at hb
  simpa only [hindex] using hb

end NilBohr.BoxProgression
end
end

/-! ## BoundedStepRounding -/

/-!
# Bounded-step polynomial rounding

The auxiliary box coloring is applied to centered canonical representatives,
then the polynomial-rounding lemma lifts the finite integer corrections to
one integer-valued polynomial matrix. All bounds are chosen before the
coefficients of the original polynomial matrix.
-/

section

noncomputable section

namespace NilBohr.BoundedStepRounding

open Polynomial Matrix WeightedMatrices PolynomialRounding
open CanonicalRepresentative MatrixPolynomialOscillation ActualSizeColoring
open BoxProgression SizeFunction
open scoped BigOperators

variable {n : ℕ}

theorem unitUpper_affine (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (b q : ℝ) : UnitUpper (affine A b q) := by
  refine ⟨upper_affine A hA.1 b q, ?_⟩
  intro i
  simp [affine, hA.2 i]

theorem evalMat_affine (A : Matrix (Fin n) (Fin n) ℝ[X]) (b q t : ℝ) :
    evalMat (affine A b q) t = evalMat A (b + q * t) := by
  ext i j
  simp only [evalMat, affine, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [add_comm]

/-- Uniform bounded-step extraction and polynomial rounding. The resulting
lift is initially canonical-size; the correction is integer-valued on all
integers, allowing lattice-size invariance on the entire later interval. -/
theorem bounded_step_polynomial_rounding (D M : ℕ) (hM : D + 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧
      ∀ a : Fin n → ℕ, Monotone a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
        ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
          ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
            UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
            IntegerValued C ∧ affine A (b : ℝ) (q : ℝ) * C = Q ∧
            (∀ k : ℕ, k < M → ∀ i j, i < j → |evalMat Q k i j| ≤ 1 / 2) ∧
            (∀ z : ℤ, size (evalMat Q z) = size (evalMat A ((b : ℝ) + q * z))) ∧
            ∀ i j, IsIntegralReal (((a j - a i).factorial : ℝ) *
              (C i j).coeff (a j - a i)) := by
  classical
  let P : ℕ := 2 ^ (D + 2)
  have hP : 0 < P := by positivity
  obtain ⟨W, hW, hextract⟩ := finite_box_progression (OffDiagonal n) P M hP (by omega)
  refine ⟨W, hW, ?_⟩
  intro a ha hD A hA hdA
  have hrepresentatives : ∀ t : ℝ, ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧
        InUnitBox (fun _ _ => -(1 / 2 : ℝ)) (evalMat A t * C) := by
    intro t
    exact correction_exists _ _ (unitUpper_evalMat A hA t)
  choose Γ hΓunit hΓint hΓbox using hrepresentatives
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => evalMat A t * Γ t
  have hR : ∀ t : ℝ, ∀ i j, i < j → |R t i j| ≤ 1 / 2 := by
    intro t i j hij
    have hb := hΓbox t i j hij
    change -(1 / 2 : ℝ) ≤ R t i j ∧ R t i j < -(1 / 2 : ℝ) + 1 at hb
    exact abs_le.mpr ⟨hb.1, by linarith [hb.2]⟩
  obtain ⟨b, q, hb, hq, hqW, hend, lo, hbox⟩ :=
    hextract (fun k => matrixCoordinates (R k))
      (fun k ij => hR k ij.val.1 ij.val.2 ij.property)
  let A' := affine A (b : ℝ) (q : ℝ)
  let Γ' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => Γ ((b : ℝ) + q * t)
  let R' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => R ((b : ℝ) + q * t)
  let lower : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => if hij : i < j then lo ⟨(i, j), hij⟩ else 0
  have hprod : ∀ k < M, evalMat A' (k : ℝ) * Γ' (k : ℝ) = R' (k : ℝ) := by
    intro k hk
    dsimp [A', Γ', R', R]
    rw [evalMat_affine]
  have hsmall : ∀ i j, i < j →
      (2 : ℝ) ^ (a j - a i + 1) * (1 / (P : ℝ)) < 1 := by
    intro i j hij
    rw [mul_one_div, div_lt_one (by exact_mod_cast hP)]
    simp only [P, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num) (by have := hD i j hij; omega)
  have hbox' : ∀ i j, i < j → ∀ k < M,
      R' (k : ℝ) i j ∈ Set.Icc (lower i j) (lower i j + 1 / (P : ℝ)) := by
    intro i j hij k hk
    have hb := hbox k hk (⟨(i, j), hij⟩ : OffDiagonal n)
    simpa only [R', lower, dite_eq_left hij, matrixCoordinates,
      Nat.cast_add, Nat.cast_mul, mul_comm (q : ℝ) (k : ℝ)] using hb
  obtain ⟨C, Q, hC, hQ, hdC, hdQ, hiC, hCQ, hmC, hmQ, hfac⟩ :=
    polynomial_rounding a ha A' (unitUpper_affine A hA _ _)
      (degreeBound_affine a A hdA _ _) M Γ' R'
      (fun k hk => hΓunit _) (fun k hk => hΓint _) hprod lower (1 / (P : ℝ))
      (by intro i j hij; have := hD i j hij; omega) hbox' hsmall
  refine ⟨b, q, hb, hq, hqW, hend, C, Q, hC, hQ, hdC, hdQ, hiC, hCQ, ?_, ?_, hfac⟩
  · intro k hk i j hij
    rw [hmQ k hk]
    exact hR _ i j hij
  · intro z
    rw [← hCQ, evalMat_mul]
    let hlat : Lattice n := ⟨evalMat C z, unitUpper_evalMat C hC z, hiC z⟩
    rw [show evalMat C (z : ℝ) = hlat.val from rfl, size_mul_lattice]
    dsimp only [A']
    rw [evalMat_affine]

end NilBohr.BoundedStepRounding
end
end

/-! ## LeadingCoefficientControl -/

/-!
# Denominator clearing and leading-coefficient control

The algebraic and coefficient-estimate part of Proposition 3.7. The polynomial
rounding factorization and the real-interval bound are explicit hypotheses;
the shell-coloring and first-exit arguments producing them are not assumed
silently. Factorial divisibility gives an actual integral matrix, not merely
an integer-valued polynomial whose monomial coefficients might be rational.
-/

section

noncomputable section

namespace NilBohr.LeadingCoefficientControl

open Polynomial Matrix WeightedMatrices PolynomialRounding

variable {n : ℕ}

theorem upper_extract (a : Fin n → ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : Upper A) : Upper (extract a A) := by
  intro i j hji
  simp [extract, hA i j hji]

theorem upper_dilate (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Upper A) : Upper (dilate a u A) := by
  intro i j hji
  simp [dilate, hA i j hji]

theorem unitUpper_extract (a : Fin n → ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) :
    UnitUpper (extract a A) := by
  refine ⟨upper_extract a A hA.1, ?_⟩
  intro i
  simp [extract, hA.2 i]

theorem unitUpper_dilate (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    UnitUpper (dilate a u A) := by
  refine ⟨upper_dilate a u A hA.1, ?_⟩
  intro i
  simp [dilate, hA.2 i]

theorem unitUpper_affine (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (b q : ℝ) : UnitUpper (affine A b q) := by
  refine ⟨upper_affine A hA.1 b q, ?_⟩
  intro i
  simp [affine, hA.2 i]

/-- Clearing denominators of an integer-valued polynomial's prescribed
top-degree coefficient. The degree-zero case is included. -/
theorem scaled_coeff_integral (p : Polynomial ℝ) (w D z : ℕ)
    (hdeg : p.natDegree ≤ w) (hwD : w ≤ D) (hz : D.factorial ∣ z)
    (hp : ∀ i ≤ w, IsIntegralReal (p.eval (i : ℝ))) :
    IsIntegralReal ((z : ℝ) ^ w * p.coeff w) := by
  have hc := factorial_mul_coeff_integral p w hdeg hp
  by_cases hw : w = 0
  · simpa [hw] using hc
  · have hfac : w.factorial ∣ z :=
      (Nat.factorial_dvd_factorial hwD).trans hz
    have hpower : w.factorial ∣ z ^ w :=
      hfac.trans (dvd_pow_self z hw)
    obtain ⟨u, hu⟩ := hpower
    have hreal : (z : ℝ) ^ w = (w.factorial : ℝ) * (u : ℝ) := by
      exact_mod_cast hu
    have hi := (IsIntegralReal.intCast (u : ℤ)).mul hc
    simp only [Int.cast_natCast] at hi
    convert hi using 1
    rw [hreal]
    ring

/-- The matrix `δ_z τ(C)` is integral once `D!` divides `z`. -/
theorem dilate_extract_integral (a : Fin n → ℕ)
    (C : Matrix (Fin n) (Fin n) ℝ[X]) (hdeg : DegreeBound a C)
    (hC : IntegerValued C) (D z : ℕ)
    (hweights : ∀ i j, a j - a i ≤ D) (hz : D.factorial ∣ z) :
    IntegralMatrix (dilate a (z : ℝ) (extract a C)) := by
  intro i j
  apply scaled_coeff_integral (C i j) (a j - a i) D z (hdeg i j) (hweights i j) hz
  intro k hk
  simpa only [evalMat, Int.cast_natCast] using hC (k : ℤ) i j

/-- Exact equation (3.30) followed by dilation: no noncommutative cross
term is discarded. The slope and the clearing factor combine to `z*q`. -/
theorem extracted_factorization (a : Fin n → ℕ) (ha : Monotone a)
    (p C Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hp : Upper p) (hC : Upper C)
    (hdegp : DegreeBound a p) (hdegC : DegreeBound a C)
    (b q z : ℝ) (hq : q ≠ 0) (hfactor : affine p b q * C = Q) :
    dilate a (z * q) (extract a p) * dilate a z (extract a C) =
      dilate a z (extract a Q) := by
  have he := congrArg (extract a) hfactor
  rw [extract_mul a ha (affine p b q) C (upper_affine p hp b q) hC
    (degreeBound_affine a p hdegp b q) hdegC,
    extract_affine a p hdegp b q hq] at he
  have hd := congrArg (dilate a z) he
  rw [dilate_mul a ha z _ _
    (upper_dilate a q _ (upper_extract a p hp)) (upper_extract a C hC),
    dilate_dilate] at hd
  exact hd

/-- The explicit weight-dependent coordinate bound after coefficient
extraction and dilation. This is the estimate preceding (3.25). -/
theorem dilated_coeff_bound (a : Fin n → ℕ) (ha : StrictMono a)
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hdegQ : DegreeBound a Q)
    (J B z : ℝ) (hJ : 0 < J) (hz : 0 ≤ z)
    (hbound : ∀ i j, i < j → ∀ t ∈ Set.Icc (0 : ℝ) J, |(Q i j).eval t| ≤ B)
    (i j : Fin n) (hij : i < j) :
    |dilate a z (extract a Q) i j| ≤
      ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
        ((a j - a i).factorial : ℝ)) * B * (z / J) ^ (a j - a i) := by
  let w := a j - a i
  have hw : 0 < w := Nat.sub_pos_of_lt (ha hij)
  have hc := abs_coeff_le_of_bounded_interval (Q i j) w (hdegQ i j) hw
    J B hJ (hbound i j hij)
  change |z ^ w * (Q i j).coeff w| ≤ _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hz w)]
  calc
    z ^ w * |(Q i j).coeff w| ≤ z ^ w *
        (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * B / J ^ w) :=
      mul_le_mul_of_nonneg_left hc (pow_nonneg hz w)
    _ = _ := by rw [div_pow]; ring

/-- The final algebraic portion of Proposition 3.7, conditional on precisely
the factorization and real-interval confinement obtained earlier in its proof. -/
theorem leading_coefficient_control (a : Fin n → ℕ) (ha : StrictMono a)
    (p C Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hp : UnitUpper p) (hC : UnitUpper C)
    (hdegp : DegreeBound a p) (hdegC : DegreeBound a C) (hint : IntegerValued C)
    (D z : ℕ) (hweights : ∀ i j, a j - a i ≤ D) (hz : D.factorial ∣ z)
    (b q J B : ℝ) (hq : q ≠ 0) (hJ : 0 < J)
    (hfactor : affine p b q * C = Q)
    (hbound : ∀ i j, i < j → ∀ t ∈ Set.Icc (0 : ℝ) J, |(Q i j).eval t| ≤ B) :
    ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
      dilate a ((z : ℝ) * q) (extract a p) * γ = E ∧
      ∀ i j, i < j → |E i j| ≤
        ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
          ((a j - a i).factorial : ℝ)) * B * ((z : ℝ) / J) ^ (a j - a i) := by
  have hQ : UnitUpper Q := by
    rw [← hfactor]
    exact unitUpper_mul _ _ (unitUpper_affine p hp b q) hC
  have hdegQ : DegreeBound a Q := by
    rw [← hfactor]
    exact degreeBound_mul a ha.monotone _ _ (upper_affine p hp.1 b q) hC.1
      (degreeBound_affine a p hdegp b q) hdegC
  refine ⟨dilate a (z : ℝ) (extract a C), dilate a (z : ℝ) (extract a Q),
    unitUpper_dilate a _ _ (unitUpper_extract a C hC),
    dilate_extract_integral a C hdegC hint D z hweights hz,
    unitUpper_dilate a _ _ (unitUpper_extract a Q hQ), ?_, ?_⟩
  · exact extracted_factorization a ha.monotone p C Q hp.1 hC.1
      hdegp hdegC b q (z : ℝ) hq hfactor
  · exact dilated_coeff_bound a ha Q hdegQ J B (z : ℝ) hJ (Nat.cast_nonneg z) hbound

end NilBohr.LeadingCoefficientControl
end
end

/-! ## UniformMatrixApproximation -/

/-!
# Uniform matrix approximation from an omitted shell color

The uniform parameters are chosen before the weights and polynomial
coefficients. The first theorem assembles bounded-step rounding, actual
lattice-size invariance, and the full real-interval coefficient estimate.
-/

section

noncomputable section

namespace NilBohr.UniformMatrixApproximation

open Polynomial Matrix WeightedMatrices PolynomialRounding
open ActualSizeColoring BoundedStepRounding SizeFunction
open scoped BigOperators

variable {n : ℕ}

/-- Every integer sample in the fixed rescaled interval maps back into the
original `k`-term interval, uniformly over the bounded start and step. -/
theorem bounded_affine_sample_lt (W k b q j : ℕ) (hW : 0 < W)
    (hk : 2 * W + 1 ≤ k) (hb : b < W) (hq : q < W)
    (hj : j ≤ Nat.floor (((k : ℝ) - 1) / (2 * W))) : b + q * j < k := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hkR : 2 * (W : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hbR : (b : ℝ) ≤ W := by exact_mod_cast hb.le
  have hqR : (q : ℝ) ≤ W := by exact_mod_cast hq.le
  have hJ : 0 ≤ ((k : ℝ) - 1) / (2 * W) :=
    div_nonneg (by linarith) (by positivity)
  have hjR : (j : ℝ) ≤ ((k : ℝ) - 1) / (2 * W) :=
    (show (j : ℝ) ≤ Nat.floor (((k : ℝ) - 1) / (2 * W)) by exact_mod_cast hj).trans
      (Nat.floor_le hJ)
  have hidentity : (W : ℝ) * (((k : ℝ) - 1) / (2 * W)) = ((k : ℝ) - 1) / 2 := by
    field_simp
  have hbound : (b : ℝ) + q * j ≤ (W : ℝ) + W * (((k : ℝ) - 1) / (2 * W)) :=
    add_le_add hbR (mul_le_mul hqR hjR (Nat.cast_nonneg j) hWR.le)
  rw [hidentity] at hbound
  have hfinal : (b : ℝ) + q * j < k := by linarith
  exact_mod_cast hfinal

/-- The uniform analytic and rounding conclusion underlying Proposition 3.7.
The shell width and bounded-step constant are independent of all polynomial
coefficients and of the weight pattern (apart from its common bound `D`).
No abstract size-function or compact-family hypotheses remain. -/
theorem uniform_rounded_coefficient_bound (D r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ W : ℕ, 0 < W ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, 2 * W + 1 ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧
        ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
          UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
          IntegerValued C ∧ affine A (b : ℝ) (q : ℝ) * C = Q ∧
          ∀ i j, i < j →
            |extract a Q i j| ≤
              ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
                  ((a j - a i).factorial : ℝ)) * (3 / 4) /
                (((k : ℝ) - 1) / (2 * W)) ^ (a j - a i) := by
  obtain ⟨h, hh, M, hM, hcoeff⟩ :=
    actual_size_polynomial_matrix_coefficient_bound (n := n) D r hr
  obtain ⟨W, hW, hround⟩ := bounded_step_polynomial_rounding (n := n) D M hM
  refine ⟨h, hh, W, hW, ?_⟩
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨b, q, hb, hq, hqW, _, C, Q, hC, hQ, hdC, hdQ, hiC, hprod,
      hsamples, hsize, _⟩ := hround a ha.monotone hD A hA hdA
  refine ⟨b, q, hb, hq, hqW, C, Q, hC, hQ, hdC, hdQ, hiC, hprod, ?_⟩
  let J : ℝ := ((k : ℝ) - 1) / (2 * W)
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hkR : 2 * (W : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hJ : 0 < J := by dsimp [J]; apply div_pos <;> linarith
  have hQdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D := by
    intro i j hij
    exact (hdQ i j).trans (hD i j hij)
  have homitQ : ∀ j : ℕ, j ≤ Nat.floor J →
      Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c := by
    intro j hj
    have hindex := bounded_affine_sample_lt W k b q j hW hk hb hqW hj
    have heq : size (evalMat Q (j : ℝ)) = size (evalMat A ((b + q * j : ℕ) : ℝ)) := by
      simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hsize (j : ℤ)
    rw [heq]
    exact homit (b + q * j) hindex
  intro i j hij
  exact hcoeff Q hQ hQdeg J hJ hsamples c hc homitQ i j hij (a j - a i)
    (Nat.sub_pos_of_lt (ha hij)) (hdQ i j)

/-- Conversion of the real-interval estimate into a `k⁻ʷ` estimate after
any nonnegative bounded dilation. The loss `4W` accounts for both the
bounded step and the `k-1` endpoint convention. -/
theorem dilated_decay_bound (W k z L w : ℕ) (hW : 0 < W)
    (hk : 2 * W + 1 ≤ k) (hz : z ≤ L) (x B : ℝ) (hB : 0 ≤ B)
    (hx : |x| ≤ B / (((k : ℝ) - 1) / (2 * W)) ^ w) :
    |(z : ℝ) ^ w * x| ≤ B * (4 * L * W) ^ w / (k : ℝ) ^ w := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hkR : 2 * (W : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hk2 : (2 : ℝ) ≤ k := by
    have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
    linarith
  have hkpos : (0 : ℝ) < k := by linarith
  let J : ℝ := ((k : ℝ) - 1) / (2 * W)
  have hJ : 0 < J := by dsimp [J]; apply div_pos <;> linarith
  have hidentity : (2 * (W : ℝ)) * J = (k : ℝ) - 1 := by
    dsimp [J]
    field_simp
  have hratio : (z : ℝ) / J ≤ (4 * L * W) / (k : ℝ) := by
    calc
      (z : ℝ) / J ≤ (L : ℝ) / J :=
        div_le_div_of_nonneg_right (by exact_mod_cast hz) hJ.le
      _ ≤ (4 * L * W) / (k : ℝ) := by
        apply (div_le_div_iff₀ hJ hkpos).mpr
        have htwice : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by linarith
        have hmul := mul_le_mul_of_nonneg_left htwice (Nat.cast_nonneg (α := ℝ) L)
        have hscaled := congrArg (fun y : ℝ => (2 * L) * y) hidentity
        nlinarith
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg z) w)]
  calc
    (z : ℝ) ^ w * |x| ≤ (z : ℝ) ^ w * (B / J ^ w) :=
      mul_le_mul_of_nonneg_left hx (pow_nonneg (Nat.cast_nonneg z) w)
    _ = B * ((z : ℝ) / J) ^ w := by
      conv_rhs => rw [div_pow]
      ring
    _ ≤ B * ((4 * L * W) / (k : ℝ)) ^ w :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg z) hJ.le) hratio w) hB
    _ = B * (4 * L * W) ^ w / (k : ℝ) ^ w := by rw [div_pow]; ring

/-- A common factor clears all factorial denominators for every positive
step below `W`. The quotient factor is also bounded by the common factor. -/
theorem common_clearing_factor (D W q : ℕ) (hq : 0 < q) (hqW : q < W) :
    ∃ z : ℕ, D.factorial ∣ z ∧ z * q = D.factorial * W.factorial ∧
      z ≤ D.factorial * W.factorial := by
  obtain ⟨t, ht⟩ := Nat.dvd_factorial hq hqW.le
  let z := D.factorial * t
  have hz : z * q = D.factorial * W.factorial := by
    rw [ht]
    dsimp [z]
    ring
  refine ⟨z, dvd_mul_right _ _, hz, ?_⟩
  calc
    z = z * 1 := by simp
    _ ≤ z * q := Nat.mul_le_mul_left z (by omega)
    _ = D.factorial * W.factorial := hz

/-- Proposition 3.7's uniform matrix coefficient conclusion, with one
natural dilation factor and one shell width chosen before the weight
pattern, polynomial coefficients, and interval length. The correction is
an actual integral unitriangular matrix. -/
theorem uniform_matrix_approximation (D r : ℕ) (hr : 1 ≤ r) :
    ∃ L : ℕ, 0 < L ∧ ∃ h > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∃ B : ℕ → ℝ, (∀ w, 0 < B w) ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, k₀ ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (L : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤ B (a j - a i) / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨h, hh, W, hW, huniform⟩ := uniform_rounded_coefficient_bound (n := n) D r hr
  let L := D.factorial * W.factorial
  let B : ℕ → ℝ := fun w =>
    (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)) *
      (4 * L * W) ^ w + 1
  refine ⟨L, by dsimp [L]; positivity, h, hh, 2 * W + 1, by omega, B, ?_, ?_⟩
  · intro w
    dsimp [B]
    positivity
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨b, q, hb, hq, hqW, C, Q, hC, hQ, hdC, hdQ, hiC, hprod, hcoeff⟩ :=
    huniform a ha hD A hA hdA k hk c hc homit
  obtain ⟨z, hzdiv, hzq, hzle⟩ := common_clearing_factor D W q hq hqW
  have hzqR : (z : ℝ) * (q : ℝ) = (L : ℝ) := by exact_mod_cast hzq
  have hDall : ∀ i j, a j - a i ≤ D := by
    intro i j
    by_cases hij : i < j
    · exact hD i j hij
    · have hji := ha.monotone (le_of_not_gt hij)
      omega
  let γ := dilate a (z : ℝ) (extract a C)
  let E := dilate a (z : ℝ) (extract a Q)
  refine ⟨γ, E,
    LeadingCoefficientControl.unitUpper_dilate a _ _
      (LeadingCoefficientControl.unitUpper_extract a C hC),
    LeadingCoefficientControl.dilate_extract_integral a C hdC hiC D z hDall hzdiv,
    LeadingCoefficientControl.unitUpper_dilate a _ _
      (LeadingCoefficientControl.unitUpper_extract a Q hQ), ?_, ?_⟩
  · have heq := LeadingCoefficientControl.extracted_factorization a ha.monotone
      A C Q hA.1 hC.1 hdA hdC (b : ℝ) (q : ℝ) (z : ℝ)
      (by exact_mod_cast (Nat.ne_of_gt hq)) hprod
    simpa only [hzqR] using heq
  · intro i j hij
    let w := a j - a i
    let B₀ : ℝ := ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)
    have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
    have hdecay := dilated_decay_bound W k z L w hW hk hzle (extract a Q i j)
      B₀ hB₀ (hcoeff i j hij)
    change |(z : ℝ) ^ w * extract a Q i j| ≤ B w / (k : ℝ) ^ w
    calc
      |(z : ℝ) ^ w * extract a Q i j| ≤ B₀ * (4 * L * W) ^ w / (k : ℝ) ^ w := hdecay
      _ ≤ B w / (k : ℝ) ^ w := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg k) w)
        dsimp [B, B₀]
        linarith

/-- A single positive constant can replace the weight-dependent constants
because all positive weights are bounded by the fixed parameter `D`. -/
theorem uniform_matrix_approximation_common_constant (D r : ℕ) (hr : 1 ≤ r) :
    ∃ L : ℕ, 0 < L ∧ ∃ h > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∃ B : ℝ, 0 < B ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, k₀ ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (L : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤ B / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨L, hL, h, hh, k₀, hk₀, B, hB, happrox⟩ :=
    uniform_matrix_approximation (n := n) D r hr
  let B' := 1 + ∑ w ∈ Finset.range (D + 1), B w
  have hsum : 0 ≤ ∑ w ∈ Finset.range (D + 1), B w :=
    Finset.sum_nonneg (fun w hw => (hB w).le)
  refine ⟨L, hL, h, hh, k₀, hk₀, B', by dsimp [B']; linarith, ?_⟩
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨γ, E, hγ, hiγ, hE, heq, hbound⟩ := happrox a ha hD A hA hdA k hk c hc homit
  refine ⟨γ, E, hγ, hiγ, hE, heq, ?_⟩
  intro i j hij
  apply (hbound i j hij).trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg k) _)
  have hmem : a j - a i ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by have := hD i j hij; omega)
  have hle : B (a j - a i) ≤ ∑ w ∈ Finset.range (D + 1), B w :=
    Finset.single_le_sum (fun w hw => (hB w).le) hmem
  dsimp [B']
  linarith

end NilBohr.UniformMatrixApproximation
end
end

/-! ## Definitions -/

/-!
# Definitions for Alweiss--Farhangi, arXiv:2610.16605v4

These definitions use positive starting points and positive common differences.
The syntactic degree of a special generalized polynomial is the sum of its
positive exponents, including when one of its real coefficients is zero.

`PolychromaticApproximation` is the *statement* of Theorem 1.9, not an axiom.
`MainTheorem.polychromaticApproximation` proves it. The consequences file
keeps the deductions modular, and `Theorems.lean` discharges their hypotheses.
-/

section

noncomputable section

namespace NilBohr

/-- Distance to the nearest integer; mathlib's `round` breaks ties upward. -/
def integerDistance (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- A nonempty special generalized polynomial expression. -/
inductive SpecialGP where
  | atom (coefficient : ℝ) (weight : ℕ) (positive : 0 < weight)
  | nest (coefficient : ℝ) (weight : ℕ) (positive : 0 < weight)
      (tail : SpecialGP)

namespace SpecialGP

/-- The degree attached to the expression, not the minimal degree of its function. -/
def degree : SpecialGP → ℕ
  | atom _ w _ => w
  | nest _ w _ tail => w + tail.degree

/-- Evaluate the nested expression with nearest-integer rounding, ties upward. -/
def eval : SpecialGP → ℝ → ℝ
  | atom a w _, t => a * t ^ w
  | nest a w _ tail, t => a * t ^ w * (round (tail.eval t) : ℝ)

theorem degree_pos (P : SpecialGP) : 0 < P.degree := by
  cases P with
  | atom a w hw => exact hw
  | nest a w hw tail => exact Nat.add_pos_left hw tail.degree

/-- Multiplication of the outermost coefficient only. -/
def scale (q : ℝ) : SpecialGP → SpecialGP
  | atom a w hw => atom (q * a) w hw
  | nest a w hw tail => nest (q * a) w hw tail

@[simp] theorem degree_scale (q : ℝ) (P : SpecialGP) :
    (P.scale q).degree = P.degree := by
  cases P <;> rfl

@[simp] theorem eval_scale (q : ℝ) (P : SpecialGP) (t : ℝ) :
    (P.scale q).eval t = q * P.eval t := by
  cases P <;> simp only [scale, eval] <;> ring

end SpecialGP

/-- The indicated progression does not sample every color. -/
def OmitsColor {r : ℕ} (c : ℕ → Fin r) (a d k : ℕ) : Prop :=
  ∃ e : Fin r, ∀ j : ℕ, j < k → c (a + j * d) ≠ e

/-- Definition 1.2 with two colors and with positive differences. -/
def TwoLarge (S : Set ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c : ℕ → Fin 2,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

/-- The special-generalized-polynomial formulation of nil-Bohr recurrence
in Definition 1.6. This definition does not assert the external nilmanifold
characterization of Huang--Shao--Ye. -/
def NilBohrRecurrent (S : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP,
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ d ∈ S ∧
      ∀ i : Fin m, integerDistance ((P i).eval (d : ℝ)) < ε

/-- Exact quantifier order of Theorem 1.9. In particular, `C` and `k₀` are
chosen before the coefficients, and the coloring is chosen before `k`.
The proposition is proved in `MainTheorem.lean`; defining it here does not
postulate it as an axiom. -/
def PolychromaticApproximation : Prop :=
  ∀ r m D : ℕ, 2 ≤ r → 0 < m → 0 < D →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∃ c : ℕ → Fin r,
          ∀ a d k : ℕ, 0 < a → 0 < d → k₀ ≤ k →
            OmitsColor c a d k →
              ∀ i : Fin m,
                integerDistance ((P i).eval (d : ℝ)) ≤ C / (k : ℝ) ^ (P i).degree

/-- Statement of Lemma 5.1: the approximation constant can be prescribed,
with a threshold still uniform in the coefficients. -/
def ArbitrarilySmallPolychromaticApproximation : Prop :=
  ∀ r m D : ℕ, 2 ≤ r → 0 < m → 0 < D →
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∃ c : ℕ → Fin r,
          ∀ a d k : ℕ, 0 < a → 0 < d → k₀ ≤ k →
            OmitsColor c a d k →
              ∀ i : Fin m,
                integerDistance ((P i).eval (d : ℝ)) ≤ ε / (k : ℝ) ^ (P i).degree

/-- No nonconstant positive-start `k`-term progression is contained in `A`. -/
def APFree (A : Finset ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d →
    (∀ j : ℕ, j < k → a + j * d ∈ A) → False

/-- The restricted progression-free property in (1.3). -/
def RestrictedAPFree (A : Finset ℕ) (B : Set ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → d ∈ B →
    (∀ j : ℕ, j < k → a + j * d ∈ A) → False

/-- The exact coloring implication used in the finite deletion argument. -/
def ColoringFor {r : ℕ} (c : ℕ → Fin r) (B : Set ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → OmitsColor c a d k → d ∈ B

/-- The finite extremal number `r_k(Ω)` from (1.2). -/
def extremalNumber (Ω : Finset ℕ) (k : ℕ) : ℕ := by
  classical
  exact (Ω.powerset.filter fun A => APFree A k).sup Finset.card

/-- The restricted finite extremal number `r_k(Ω;B)` from (1.3). -/
def restrictedExtremalNumber (Ω : Finset ℕ) (B : Set ℕ) (k : ℕ) : ℕ := by
  classical
  exact (Ω.powerset.filter fun A => RestrictedAPFree A B k).sup Finset.card

/-- The shrinking neighborhood `B_k(c)` in Corollary 1.11. -/
def approximationNeighborhood {m : ℕ} (P : Fin m → SpecialGP)
    (c : ℝ) (k : ℕ) : Set ℕ :=
  {d | 0 < d ∧ ∀ i, integerDistance ((P i).eval (d : ℝ)) ≤
    c / (k : ℝ) ^ (P i).degree}

/-- The epsilon--unbounded-subsequence definition of upper density at least
`δ`, using counts in the positive interval `{1,...,N}`. This formulation
avoids assigning a value to a `limsup` of an unbounded or empty sequence. -/
def UpperDensityAtLeast (A : Set ℕ) (δ : ℝ) : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧ 0 < N ∧
      δ - ε ≤ ((Finset.Icc 1 N).filter fun n => n ∈ A).card / (N : ℝ)

/-- The fixed-density Szemeredi-largeness used in Theorem 1.8. -/
def DensityLarge (S : Set ℕ) (δ : ℝ) : Prop :=
  ∀ A : Set ℕ, UpperDensityAtLeast A δ → ∀ k : ℕ, 2 ≤ k →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → a + j * d ∈ A

end NilBohr
end
end

/-! ## MatrixOrbitColoring -/

/-!
# A finite coloring for matrix polynomial orbits

Predilation removes the fixed denominator-clearing factor from Proposition
3.7. The resulting finite coloring controls the weighted leading matrix at
the common difference of every omitted-color arithmetic progression.
-/

section

noncomputable section

namespace NilBohr.MatrixOrbitColoring

open Polynomial Matrix WeightedMatrices PolynomialRounding
open SizeFunction BoundedStepRounding UniformMatrixApproximation

variable {n : ℕ}

/-- The shell residue is an actual element of the finite color set. -/
def shellColor (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Fin r :=
  ⟨(Int.floor (size A / h) % (r : ℤ)).toNat,
    (Int.toNat_lt_of_ne_zero hr.ne').mpr
      (Int.emod_lt_of_pos _ (by exact_mod_cast hr))⟩

theorem shellColor_cast_val (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ((shellColor r hr h A).val : ℤ) = Int.floor (size A / h) % (r : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hr.ne'))

theorem shellColor_ne_iff (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin r) :
    shellColor r hr h A ≠ c ↔ Int.floor (size A / h) % (r : ℤ) ≠ (c.val : ℤ) := by
  constructor
  · intro hne heq
    apply hne
    apply Fin.ext
    have hh := (shellColor_cast_val r hr h A).trans heq
    exact_mod_cast hh
  · intro hne heq
    apply hne
    rw [← shellColor_cast_val r hr h A, heq]

/-- The shell coloring is unchanged by any right integral unitriangular
correction, which is exactly the well-definedness needed on right cosets. -/
theorem shellColor_mul_lattice (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Lattice n) :
    shellColor r hr h (A * C.val) = shellColor r hr h A := by
  apply Fin.ext
  simp only [shellColor, size_mul_lattice]

/-- Weighted dilation of a polynomial matrix, with the scalar represented
as a constant polynomial in every entry. -/
def dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) : Matrix (Fin n) (Fin n) ℝ[X] :=
  fun i j => Polynomial.C (u ^ (a j - a i)) * A i j

theorem unitUpper_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) :
    UnitUpper (dilatePolynomial a u A) := by
  constructor
  · intro i j hji
    simp [dilatePolynomial, hA.1 i j hji]
  · intro i
    simp [dilatePolynomial, hA.2 i]

theorem degreeBound_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : DegreeBound a A) :
    DegreeBound a (dilatePolynomial a u A) := by
  intro i j
  calc
    (Polynomial.C (u ^ (a j - a i)) * A i j).natDegree ≤
        (Polynomial.C (u ^ (a j - a i))).natDegree + (A i j).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ a j - a i := by simpa only [Polynomial.natDegree_C, zero_add] using hA i j

theorem extract_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    extract a (dilatePolynomial a u A) = dilate a u (extract a A) := by
  ext i j
  simp only [extract, dilatePolynomial, dilate, Polynomial.coeff_C_mul]

theorem evalMat_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    evalMat (dilatePolynomial a u A) t = dilate a u (evalMat A t) := by
  ext i j
  simp [evalMat, dilatePolynomial, dilate]

/-- Arithmetic-progression form of the uniform matrix coloring theorem.
The final leading matrix is dilated only by the common difference `d`;
the fixed denominator-clearing factor has been absorbed into the coloring.
All constants precede the weights and polynomial coefficients. -/
theorem matrix_polynomial_orbit_coloring (D r : ℕ) (hr : 1 ≤ r) :
    ∃ B > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∃ coloring : ℕ → Fin r,
      ∀ α d k : ℕ, 0 < d → k₀ ≤ k → OmitsColor coloring α d k →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (d : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤ B / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨L, hL, h, hh, k₀, hk₀, B, hB, happrox⟩ :=
    uniform_matrix_approximation_common_constant (n := n) D r hr
  refine ⟨B, hB, k₀, hk₀, ?_⟩
  intro a ha hD A hA hdA
  have hrpos : 0 < r := by omega
  let A' := dilatePolynomial a (L : ℝ)⁻¹ A
  have hA' : UnitUpper A' := unitUpper_dilatePolynomial a _ A hA
  have hdA' : DegreeBound a A' := degreeBound_dilatePolynomial a _ A hdA
  let coloring : ℕ → Fin r := fun t => shellColor r hrpos h (evalMat A' (t : ℝ))
  refine ⟨coloring, ?_⟩
  intro α d k hd hk homit
  obtain ⟨c, hc⟩ := homit
  let P := affine A' (α : ℝ) (d : ℝ)
  have hP : UnitUpper P := unitUpper_affine A' hA' _ _
  have hdP : DegreeBound a P := degreeBound_affine a A' hdA' _ _
  have hresidue : ∀ j : ℕ, j < k →
      Int.floor (size (evalMat P j) / h) % (r : ℤ) ≠ (c.val : ℤ) := by
    intro j hj
    have hne := (shellColor_ne_iff r hrpos h (evalMat A' ((α + j * d : ℕ) : ℝ)) c).mp (hc j hj)
    simpa only [P, evalMat_affine, Nat.cast_add, Nat.cast_mul,
      mul_comm (d : ℝ) (j : ℝ)] using hne
  obtain ⟨γ, E, hγ, hiγ, hE, heq, hbound⟩ :=
    happrox a ha hD P hP hdP k hk c.val c.isLt hresidue
  refine ⟨γ, E, hγ, hiγ, hE, ?_, hbound⟩
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hscale : (L : ℝ) * (d : ℝ) * (L : ℝ)⁻¹ = d := by field_simp
  have hextract : dilate a (L : ℝ) (extract a P) = dilate a (d : ℝ) (extract a A) := by
    dsimp only [P]
    rw [extract_affine a A' hdA' _ _ hdR]
    dsimp only [A']
    rw [extract_dilatePolynomial, dilate_dilate, dilate_dilate, hscale]
  rwa [hextract] at heq

end NilBohr.MatrixOrbitColoring
end
end

/-! ## LastColumn -/

/-!
# The scalar induction in last-column decoding (Lemma 3.8)

The terminal virtual integer correction is -1, so that the last recurrence
`e = z - x * (-1)` is exactly `e = x + z`.  This formulation isolates the
downward induction from the separate matrix-entry multiplication identity.
-/

section

noncomputable section

namespace NilBohr.LastColumn

/-- Nested nearest-integer multiplication, with a virtual terminal value 1. -/
def nested : List ℝ → ℝ
  | [] => 1
  | x :: xs => x * (round (nested xs) : ℝ)

@[simp] theorem nested_nil : nested [] = 1 := rfl

@[simp] theorem nested_singleton (x : ℝ) : nested [x] = x := by
  simp [nested]

/-- A centered residual identifies the integer correction uniquely. -/
theorem correction_unique (x e : ℝ) (z : ℤ)
    (he : e = x + (z : ℝ))
    (hlower : -(1 / 2 : ℝ) ≤ e) (hupper : e < 1 / 2) :
    z = -round x := by
  have hr : round x = -z := by
    apply round_eq_iff.mpr
    constructor <;> push_cast <;> linarith
  omega

/-- The recursively specified integer correction and centered last-column errors. -/
def Decodes : List ℝ → List ℤ → List ℝ → Prop
  | [], [], [] => True
  | x :: xs, z :: zs, e :: es =>
      Decodes xs zs es ∧
      e = (z : ℝ) - x * ((zs.headD (-1) : ℤ) : ℝ) ∧
      -(1 / 2 : ℝ) ≤ e ∧ e < 1 / 2
  | _, _, _ => False

/-- The scalar downward induction underlying the integer part of Lemma 3.8. -/
theorem decoding_integer (xs : List ℝ) (zs : List ℤ) (es : List ℝ)
    (h : Decodes xs zs es) : zs.headD (-1) = -round (nested xs) := by
  induction xs generalizing zs es with
  | nil =>
      cases zs <;> cases es <;> simp_all [Decodes, nested]
  | cons x xs ih =>
      cases zs with
      | nil => simp [Decodes] at h
      | cons z zs =>
          cases es with
          | nil => simp [Decodes] at h
          | cons e es =>
              rcases h with ⟨htail, he, hlo, hhi⟩
              have htailInt := ih zs es htail
              have he' : e = nested (x :: xs) + (z : ℝ) := by
                rw [he, htailInt]
                simp only [nested, Int.cast_neg]
                ring
              simpa using correction_unique (nested (x :: xs)) e z he' hlo hhi

/-- Last-column decoding, in recurrence form: the residual is the centered
fractional part of the nested expression. -/
theorem decoding_residual (x : ℝ) (xs : List ℝ) (z : ℤ) (zs : List ℤ)
    (e : ℝ) (es : List ℝ) (h : Decodes (x :: xs) (z :: zs) (e :: es)) :
    nested (x :: xs) + (z : ℝ) = e ∧
      |nested (x :: xs) - (round (nested (x :: xs)) : ℝ)| = |e| := by
  rcases h with ⟨htail, he, hlo, hhi⟩
  have htailInt := decoding_integer xs zs es htail
  have he' : e = nested (x :: xs) + (z : ℝ) := by
    rw [he, htailInt]
    simp only [nested, Int.cast_neg]
    ring
  have hz := correction_unique (nested (x :: xs)) e z he' hlo hhi
  constructor
  · exact he'.symm
  · rw [he', hz]
    simp [sub_eq_add_neg]

end NilBohr.LastColumn
end
end

/-! ## MatrixDecoding -/

/-!
# Matrix form of last-column decoding (Lemma 3.8)

The band matrix has first superdiagonal `-x₁,...,-x_(n-1),+x_n`.
The proof reduces its exact matrix-product formula to the already checked
scalar downward induction. Only the last diagonal entry of the integer
matrix is needed; therefore the result applies in particular to every
upper-unitriangular integer correction.
-/

section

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
end
end

/-! ## SpecialGPEncoding -/

/-!
# Signed polynomial-matrix encoding of special generalized polynomials

The positive exponent vector supplies cumulative weights. The signed band
polynomial matrix then encodes the nested nearest-integer expression, with
top-right weight equal to its syntactic degree.
-/

section

noncomputable section

namespace NilBohr.SpecialGP

open Polynomial Matrix WeightedMatrices PolynomialRounding MatrixDecoding
open scoped BigOperators

def exponentVector : (P : SpecialGP) → Fin (P.extraDepth + 1) → ℕ
  | atom _ w _ => fun _ => w
  | nest _ w _ tail => Fin.cons w tail.exponentVector

def coefficientVector : (P : SpecialGP) → Fin (P.extraDepth + 1) → ℝ
  | atom a _ _ => fun _ => a
  | nest a _ _ tail => Fin.cons a tail.coefficientVector

theorem exponentVector_pos (P : SpecialGP) : ∀ i, 0 < P.exponentVector i := by
  induction P with
  | atom a w hw => intro i; exact hw
  | nest a w hw tail ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hw
    · exact ih j

theorem sum_exponentVector (P : SpecialGP) :
    ∑ i, P.exponentVector i = P.degree := by
  induction P with
  | atom a w hw =>
    change (∑ _i : Fin 1, w) = w
    simp
  | nest a w hw tail ih =>
    change (∑ i : Fin (tail.extraDepth + 2), Fin.cons w tail.exponentVector i) =
      w + tail.degree
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ih]

theorem depth_le_degree (P : SpecialGP) : P.extraDepth + 1 ≤ P.degree := by
  induction P with
  | atom a w hw => simp only [extraDepth, degree]; omega
  | nest a w hw tail ih => simp only [extraDepth, degree]; omega

theorem monomialVector_eq (P : SpecialGP) (t : ℝ) :
    P.monomialVector t = fun i => P.coefficientVector i * t ^ P.exponentVector i := by
  induction P with
  | atom a w hw => rfl
  | nest a w hw tail ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun ih j

end NilBohr.SpecialGP

namespace NilBohr.SpecialGPEncoding

/-- There are only finitely many possible dimensions and cumulative weight
vectors for expressions of degree at most `D`. Coefficients do not enter this
type, so taking a maximum over it preserves coefficient-uniform constants. -/
abbrev EncodingPattern (D : ℕ) :=
  Σ d : Fin (D + 1), Fin (d.val + 2) → Fin (D + 1)

instance (D : ℕ) : Finite (EncodingPattern D) := inferInstance

end NilBohr.SpecialGPEncoding

namespace NilBohr.SpecialGPEncoding

open Polynomial Matrix WeightedMatrices PolynomialRounding MatrixDecoding
open scoped BigOperators

variable {n : ℕ}

def cumulative (w : Fin n → ℕ) (i : Fin (n + 1)) : ℕ :=
  ∑ k : Fin n, if k.val < i.val then w k else 0

@[simp] theorem cumulative_zero (w : Fin n → ℕ) : cumulative w 0 = 0 := by
  simp [cumulative]

@[simp] theorem cumulative_last (w : Fin n → ℕ) : cumulative w (Fin.last n) = ∑ k, w k := by
  simp [cumulative]

theorem cumulative_succ (w : Fin n → ℕ) (i : Fin n) :
    cumulative w i.succ = cumulative w i.castSucc + w i := by
  have hterm : ∀ k : Fin n,
      (if k.val < i.succ.val then w k else 0) =
      (if k.val < i.castSucc.val then w k else 0) + (if k = i then w i else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp
    · have hval : k.val ≠ i.val := fun h => hki (Fin.ext h)
      by_cases hlt : k.val < i.val
      · have hlt' : k.val < i.val + 1 := by omega
        simp [hlt, hlt', hki]
      · have hlt' : ¬ k.val < i.val + 1 := by omega
        simp [hlt, hlt', hki]
  simp only [cumulative, hterm, Finset.sum_add_distrib]
  simp

theorem cumulative_step (w : Fin n → ℕ) (i : Fin n) :
    cumulative w i.succ - cumulative w i.castSucc = w i := by
  rw [cumulative_succ]
  omega

theorem cumulative_strictMono (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    StrictMono (cumulative w) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [cumulative_succ]
  exact Nat.lt_add_of_pos_right (hw i)

theorem cumulative_weight_le_sum (w : Fin n → ℕ) (i j : Fin (n + 1)) :
    cumulative w j - cumulative w i ≤ ∑ k, w k := by
  apply (Nat.sub_le _ _).trans
  unfold cumulative
  apply Finset.sum_le_sum
  intro k hk
  split_ifs <;> omega

def polynomialEdge (c : Fin n → ℝ) (w : Fin n → ℕ) (i : Fin n) : ℝ[X] :=
  C (edge c i) * X ^ w i

def polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] :=
  fun i j => Fin.lastCases (if j = Fin.last n then 1 else 0)
    (fun k => (if j = k.castSucc then 1 else 0) +
      (if j = k.succ then polynomialEdge c w k else 0)) i

theorem edge_mul (c f : Fin n → ℝ) (i : Fin n) :
    edge (fun k => c k * f k) i = edge c i * f i := by
  unfold edge
  split_ifs <;> ring

theorem eval_polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ) (t : ℝ) :
    evalMat (polynomialBand c w) t = band (fun i => c i * t ^ w i) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [evalMat, polynomialBand, band, hj]
  · by_cases hjc : j = k.castSucc <;> by_cases hjs : j = k.succ <;>
      simp [evalMat, polynomialBand, band, polynomialEdge, edge_mul, hjc, hjs,
        ne_of_lt k.castSucc_lt_succ, ne_of_gt k.castSucc_lt_succ]

theorem polynomialBand_unitUpper (c : Fin n → ℝ) (w : Fin n → ℕ) :
    UnitUpper (polynomialBand c w) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · intro hji
      simp [polynomialBand, ne_of_lt hji]
    · intro hji
      have hjs : j ≠ k.succ := ne_of_lt (hji.trans k.castSucc_lt_succ)
      simp [polynomialBand, ne_of_lt hji, hjs]
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [polynomialBand]
    · simp [polynomialBand, ne_of_lt k.castSucc_lt_succ]

theorem polynomialBand_degreeBound (c : Fin n → ℝ) (w : Fin n → ℕ) :
    DegreeBound (cumulative w) (polynomialBand c w) := by
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [polynomialBand, hj]
  · by_cases hjc : j = k.castSucc
    · subst j
      simp [polynomialBand, ne_of_lt k.castSucc_lt_succ]
    · by_cases hjs : j = k.succ
      · subst j
        simpa [polynomialBand, hjc, cumulative_step, polynomialEdge] using
          Polynomial.natDegree_C_mul_X_pow_le (edge c k) (w k)
      · simp [polynomialBand, hjc, hjs]

theorem extract_polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ) :
    extract (cumulative w) (polynomialBand c w) = band c := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [extract, polynomialBand, band, hj]
  · by_cases hjc : j = k.castSucc
    · subst j
      simp [extract, polynomialBand, band, ne_of_lt k.castSucc_lt_succ]
    · by_cases hjs : j = k.succ
      · subst j
        simp [extract, polynomialBand, band, hjc, polynomialEdge, cumulative_step]
      · simp [extract, polynomialBand, band, hjc, hjs]

theorem dilate_band (c : Fin n → ℝ) (w : Fin n → ℕ) (t : ℝ) :
    dilate (cumulative w) t (band c) = band (fun i => c i * t ^ w i) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [dilate, band, hj]
  · by_cases hjc : j = k.castSucc
    · subst j
      simp [dilate, band, ne_of_lt k.castSucc_lt_succ]
    · by_cases hjs : j = k.succ
      · subst j
        simp [dilate, band, hjc, cumulative_step, edge_mul, mul_comm]
      · simp [dilate, band, hjc, hjs]

theorem extract_affine_polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ)
    (b q : ℝ) (hq : q ≠ 0) :
    extract (cumulative w) (affine (polynomialBand c w) b q) =
      band (fun i => c i * q ^ w i) := by
  rw [extract_affine _ _ (polynomialBand_degreeBound c w) b q hq,
    extract_polynomialBand, dilate_band]

end NilBohr.SpecialGPEncoding

namespace NilBohr.SpecialGP

open Polynomial Matrix WeightedMatrices PolynomialRounding MatrixDecoding SpecialGPEncoding

def cumulativeWeights (P : SpecialGP) : Fin (P.extraDepth + 2) → ℕ :=
  cumulative P.exponentVector

def polynomialMatrix (P : SpecialGP) :
    Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℝ[X] :=
  polynomialBand P.coefficientVector P.exponentVector

theorem cumulativeWeights_strictMono (P : SpecialGP) : StrictMono P.cumulativeWeights :=
  cumulative_strictMono P.exponentVector P.exponentVector_pos

@[simp] theorem cumulativeWeights_zero (P : SpecialGP) : P.cumulativeWeights 0 = 0 :=
  cumulative_zero _

@[simp] theorem cumulativeWeights_last (P : SpecialGP) :
    P.cumulativeWeights (Fin.last (P.extraDepth + 1)) = P.degree := by
  rw [cumulativeWeights, cumulative_last, sum_exponentVector]

theorem weight_le_degree (P : SpecialGP) (i j : Fin (P.extraDepth + 2)) :
    P.cumulativeWeights j - P.cumulativeWeights i ≤ P.degree := by
  simpa only [cumulativeWeights, sum_exponentVector] using
    cumulative_weight_le_sum P.exponentVector i j

theorem cumulativeWeights_le_degree (P : SpecialGP) (i : Fin (P.extraDepth + 2)) :
    P.cumulativeWeights i ≤ P.degree := by
  simpa only [cumulativeWeights_zero, Nat.sub_zero] using P.weight_le_degree 0 i

@[simp] theorem top_right_weight (P : SpecialGP) :
    P.cumulativeWeights (Fin.last (P.extraDepth + 1)) - P.cumulativeWeights 0 = P.degree := by
  simp

theorem polynomialMatrix_unitUpper (P : SpecialGP) : UnitUpper P.polynomialMatrix :=
  polynomialBand_unitUpper _ _

theorem polynomialMatrix_degreeBound (P : SpecialGP) :
    DegreeBound P.cumulativeWeights P.polynomialMatrix := polynomialBand_degreeBound _ _

theorem eval_polynomialMatrix (P : SpecialGP) (t : ℝ) :
    evalMat P.polynomialMatrix t = band (P.monomialVector t) := by
  rw [polynomialMatrix, eval_polynomialBand, P.monomialVector_eq]

theorem dilate_extract_polynomialMatrix (P : SpecialGP) (t : ℝ) :
    dilate P.cumulativeWeights t (extract P.cumulativeWeights P.polynomialMatrix) =
      band (P.monomialVector t) := by
  rw [polynomialMatrix, cumulativeWeights, extract_polynomialBand, dilate_band,
    P.monomialVector_eq]

theorem extract_affine_polynomialMatrix (P : SpecialGP) (b q : ℝ) (hq : q ≠ 0) :
    extract P.cumulativeWeights (affine P.polynomialMatrix b q) =
      band (P.monomialVector q) := by
  rw [polynomialMatrix, cumulativeWeights, extract_affine_polynomialBand _ _ b q hq,
    P.monomialVector_eq]

/-- The weighted extraction of the encoded polynomial at an affine step
decodes the original nested expression at that step. -/
theorem decoding_extracted_polynomialMatrix (P : SpecialGP) (b q : ℝ) (hq : q ≠ 0)
    (γ : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℤ)
    (E : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℝ)
    (hdiag : γ (Fin.last (P.extraDepth + 1)) (Fin.last (P.extraDepth + 1)) = 1)
    (hprod : extract P.cumulativeWeights (affine P.polynomialMatrix b q) * realMatrix γ = E)
    (hcenter : ∀ i : Fin (P.extraDepth + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (P.extraDepth + 1)) ∧
        E i.castSucc (Fin.last (P.extraDepth + 1)) < 1 / 2) :
    integerDistance (P.eval q) = |E 0 (Fin.last (P.extraDepth + 1))| := by
  rw [P.extract_affine_polynomialMatrix b q hq] at hprod
  exact (P.matrix_decoding q γ E hdiag hprod hcenter).2

def encodingPattern (P : SpecialGP) (D : ℕ) (hP : P.degree ≤ D) :
    SpecialGPEncoding.EncodingPattern D :=
  ⟨⟨P.extraDepth, by have := P.depth_le_degree; omega⟩,
    fun i => ⟨P.cumulativeWeights i, by have := P.cumulativeWeights_le_degree i; omega⟩⟩

theorem encodingPattern_strictMono (P : SpecialGP) (D : ℕ) (hP : P.degree ≤ D) :
    StrictMono (P.encodingPattern D hP).2 := by
  intro i j hij
  exact P.cumulativeWeights_strictMono hij

end NilBohr.SpecialGP
end
end

/-! ## PrincipalIntervals -/

/-!
# Restriction to a contiguous principal interval

Upper-triangular matrix multiplication restricts to every contiguous principal
interval. This supplies the algebra needed to decode several nested expressions
from one matrix without suppressing any cross terms.
-/

section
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
end
end

/-! ## FamilyEncoding -/

/-!
# One weighted polynomial matrix for a finite family

The construction uses disjoint contiguous diagonal blocks. Its dimension
and largest cumulative weight are at most `m * (D + 1)`. This slightly
looser bound avoids a shared-boundary convention while retaining constants
that depend only on the number of expressions and their degree bound.
-/

section

noncomputable section

namespace NilBohr.FamilyEncoding

open Polynomial Matrix WeightedMatrices PolynomialRounding PrincipalIntervals

variable {n m l : ℕ}

def blockSum {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (n + m)) (Fin (n + m)) R :=
  fun i j => Fin.addCases
    (fun x => Fin.addCases (fun y => A x y) (fun _ => 0) j)
    (fun x => Fin.addCases (fun _ => 0) (fun y => B x y) j) i

def appendWeight (L : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ) : Fin (n + m) → ℕ :=
  Fin.addCases a (fun i => L + b i)

theorem blockSum_unitUpper {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (hA : UnitUpper A) (hB : UnitUpper B) : UnitUpper (blockSum A B) := by
  constructor
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hji
        simpa [blockSum] using hA.1 i j (by exact hji)
      · intro hji
        simp [blockSum]
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hji
        simp [blockSum]
      · intro hji
        simpa [blockSum] using hB.1 i j (by simpa using hji)
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [blockSum, hA.2 i]
    · simp [blockSum, hB.2 i]

theorem appendWeight_strictMono (L : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) (hsep : ∀ i, a i < L) :
    StrictMono (appendWeight L a b) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij
      simpa [appendWeight] using ha (by exact hij)
    · intro hij
      simpa [appendWeight] using (hsep i).trans_le (Nat.le_add_right L (b j))
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij
      have hj := j.isLt
      change n + i.val < j.val at hij
      omega
    · intro hij
      have hb' := hb (by simpa using hij)
      simpa [appendWeight] using Nat.add_lt_add_left hb' L

theorem blockSum_degreeBound (L : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (B : Matrix (Fin m) (Fin m) ℝ[X])
    (hA : DegreeBound a A) (hB : DegreeBound b B) :
    DegreeBound (appendWeight L a b) (blockSum A B) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [blockSum, appendWeight] using hA i j
    · simp [blockSum]
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [blockSum]
    · have heq : L + b j - (L + b i) = b j - b i := by omega
      simpa [blockSum, appendWeight, heq] using hB i j

theorem inclusion_castAdd (b : ℕ) (h : b + l ≤ n) (i : Fin l) :
    inclusion (n := n + m) b (by omega) i = (inclusion b h i).castAdd m := by
  apply Fin.ext
  rfl

theorem inclusion_natAdd (b : ℕ) (h : b + l ≤ m) (i : Fin l) :
    inclusion (n := n + m) (n + b) (by omega) i = (inclusion b h i).natAdd n := by
  apply Fin.ext
  simp only [inclusion, Fin.val_natAdd]
  omega

theorem restrict_blockSum_left {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (b : ℕ) (h : b + l ≤ n) :
    restrict b (show b + l ≤ n + m by omega) (blockSum A B) = restrict b h A := by
  ext i j
  simp only [restrict, inclusion_castAdd b h, blockSum, Fin.addCases_left]

theorem restrict_blockSum_right {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (b : ℕ) (h : b + l ≤ m) :
    restrict (n + b) (show n + b + l ≤ n + m by omega) (blockSum A B) =
      restrict b h B := by
  ext i j
  simp only [restrict, inclusion_natAdd b h, blockSum, Fin.addCases_right]

theorem appendWeight_inclusion_left (L : ℕ) (a : Fin n → ℕ) (c : Fin m → ℕ)
    (b : ℕ) (h : b + l ≤ n) (i : Fin l) :
    appendWeight L a c (inclusion b (show b + l ≤ n + m by omega) i) =
      a (inclusion b h i) := by
  rw [inclusion_castAdd b h]
  simp [appendWeight]

theorem appendWeight_inclusion_right (L : ℕ) (a : Fin n → ℕ) (c : Fin m → ℕ)
    (b : ℕ) (h : b + l ≤ m) (i : Fin l) :
    appendWeight L a c (inclusion (n + b) (show n + b + l ≤ n + m by omega) i) =
      L + c (inclusion b h i) := by
  rw [inclusion_natAdd b h]
  simp [appendWeight]

@[simp] theorem inclusion_zero (h : 0 + n ≤ n) (i : Fin n) : inclusion 0 h i = i := by
  apply Fin.ext
  simp [inclusion]

@[simp] theorem restrict_zero {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (h : 0 + n ≤ n) : restrict 0 h A = A := by
  ext i j
  simp [restrict]

/-- A whole finite family is encoded in one matrix, with bounds independent
of every real coefficient. Each expression occupies a contiguous principal
block and retains exactly its original weight differences. -/
theorem family_encoding (m D : ℕ) (P : Fin m → SpecialGP)
    (hP : ∀ k, (P k).degree ≤ D) :
    ∃ N : ℕ, N ≤ m * (D + 1) ∧
      ∃ a : Fin N → ℕ, StrictMono a ∧ (∀ i, a i ≤ m * (D + 1)) ∧
        ∃ A : Matrix (Fin N) (Fin N) ℝ[X], UnitUpper A ∧ DegreeBound a A ∧
          ∀ k : Fin m, ∃ b : ℕ, ∃ h : b + ((P k).extraDepth + 2) ≤ N,
            restrict b h A = (P k).polynomialMatrix ∧
            ∀ i j : Fin ((P k).extraDepth + 2),
              a (inclusion b h j) - a (inclusion b h i) =
                (P k).cumulativeWeights j - (P k).cumulativeWeights i := by
  induction m with
  | zero =>
    refine ⟨0, by simp, Fin.elim0, ?_, ?_, 0, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · constructor <;> intro i <;> exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro k
      exact Fin.elim0 k
  | succ m ih =>
    obtain ⟨N, hN, a, ha, habound, A, hA, hdA, hblocks⟩ :=
      ih (fun k => P k.succ) (fun k => hP k.succ)
    let d := (P 0).extraDepth + 2
    have hd : d ≤ D + 1 := by
      have hdepth := (P 0).depth_le_degree
      have hdegree := hP 0
      dsimp [d]
      omega
    let a' := appendWeight (D + 1) (P 0).cumulativeWeights a
    let A' := blockSum (P 0).polynomialMatrix A
    have hdim : d + N ≤ (m + 1) * (D + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have ha' : StrictMono a' :=
      appendWeight_strictMono _ _ _ (P 0).cumulativeWeights_strictMono ha
        (fun i => lt_of_le_of_lt ((P 0).cumulativeWeights_le_degree i)
          (by have := hP 0; omega))
    have hbound : ∀ i : Fin (d + N), a' i ≤ (m + 1) * (D + 1) := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [a', appendWeight, Fin.addCases_left]
        have hp := (P 0).cumulativeWeights_le_degree i
        have hpD := hP 0
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [a', appendWeight, d, Fin.addCases_right]
        have hi := habound i
        rw [Nat.add_mul, Nat.one_mul]
        omega
    refine ⟨d + N, hdim, a', ha', hbound, A',
      blockSum_unitUpper _ _ (P 0).polynomialMatrix_unitUpper hA,
      blockSum_degreeBound _ _ _ _ _ (P 0).polynomialMatrix_degreeBound hdA, ?_⟩
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · have hleft : 0 + ((P 0).extraDepth + 2) ≤ d := by dsimp [d]; omega
      refine ⟨0, by dsimp [d]; omega, ?_, ?_⟩
      · rw [show A' = blockSum (P 0).polynomialMatrix A from rfl,
          restrict_blockSum_left _ _ 0 hleft, restrict_zero]
      · intro i j
        change appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion 0 _ j) -
            appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion 0 _ i) = _
        rw [appendWeight_inclusion_left _ _ _ 0 hleft,
          appendWeight_inclusion_left _ _ _ 0 hleft]
        simp
    · obtain ⟨b, hb, hblock, hweight⟩ := hblocks k
      refine ⟨d + b, by omega, ?_, ?_⟩
      · rw [show A' = blockSum (P 0).polynomialMatrix A from rfl,
          restrict_blockSum_right _ _ b hb]
        exact hblock
      · intro i j
        change appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion (d + b) _ j) -
            appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion (d + b) _ i) = _
        rw [appendWeight_inclusion_right _ _ _ b hb,
          appendWeight_inclusion_right _ _ _ b hb]
        have hw := hweight i j
        omega

end NilBohr.FamilyEncoding
end
end

/-! ## WeightCongruence -/

/-!
# Changing cumulative weights without changing their differences

Contiguous blocks of a family encoding have cumulative weights shifted by
constants. Extraction and dilation depend only on differences, so these
shifts do not affect their decoded matrices.
-/

section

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
end
end

/-! ## DecodingBridge -/

/-!
# From real integral correction matrices to generalized-polynomial bounds

The approximation construction uses real matrices whose entries are integral.
The exact decoder uses integer matrices. This file bridges those conventions,
including the strict half-unit endpoint needed for nearest-integer rounding.
-/

section
noncomputable section

namespace NilBohr

open Matrix PolynomialRounding

theorem integralMatrix_as_integerMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IntegralMatrix A) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, MatrixDecoding.realMatrix Z = A := by
  classical
  choose Z hZ using hA
  exact ⟨Z, funext fun i => funext fun j => hZ i j⟩

namespace SpecialGP

theorem decoding_of_integral_correction (P : SpecialGP) (t : ℝ)
    (γ E : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℝ)
    (hγ : UnitUpper γ) (hiγ : IntegralMatrix γ)
    (hprod : MatrixDecoding.band (P.monomialVector t) * γ = E)
    (hsmall : ∀ i : Fin (P.extraDepth + 1),
      |E i.castSucc (Fin.last (P.extraDepth + 1))| < 1 / 2) :
    integerDistance (P.eval t) = |E 0 (Fin.last (P.extraDepth + 1))| := by
  obtain ⟨Z, hZ⟩ := integralMatrix_as_integerMatrix γ hiγ
  have hdiag : Z (Fin.last (P.extraDepth + 1)) (Fin.last (P.extraDepth + 1)) = 1 := by
    have heq := congrFun (congrFun hZ (Fin.last (P.extraDepth + 1)))
      (Fin.last (P.extraDepth + 1))
    change (Z _ _ : ℝ) = γ _ _ at heq
    rw [hγ.2] at heq
    exact_mod_cast heq
  have hcenter : ∀ i : Fin (P.extraDepth + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (P.extraDepth + 1)) ∧
      E i.castSucc (Fin.last (P.extraDepth + 1)) < 1 / 2 := by
    intro i
    have hi := abs_lt.mp (hsmall i)
    exact ⟨hi.1.le, hi.2⟩
  exact (P.matrix_decoding t Z E hdiag (by rw [hZ]; exact hprod) hcenter).2

end SpecialGP
end NilBohr
end
end

/-! ## Consequences -/

/-!
# Modular deductions from the main coloring property

`twoLarge_nilBohrRecurrent` formalizes the deduction of Theorem 1.7(i) from
Theorem 1.9. The hypothesis `PolychromaticApproximation` is deliberately
visible in these modular lemmas. `MainTheorem.lean` proves that property,
and `Theorems.lean` supplies the unconditional versions of the consequences.

The finite color-deletion theorem is unconditional once its stated coloring
property is supplied, and applies to arbitrary sets of allowed differences.
-/

section

noncomputable section

open scoped BigOperators

namespace NilBohr

theorem monochromatic_omitsColor (c : ℕ → Fin 2) (a d k : ℕ)
    (hmono : ∀ j : ℕ, j < k → c (a + j * d) = c a) :
    OmitsColor c a d k := by
  let e : Fin 2 := ⟨1 - (c a).val, by have := (c a).isLt; omega⟩
  refine ⟨e, ?_⟩
  intro j hj he
  rw [hmono j hj] at he
  have hv := congrArg Fin.val he
  have hca := (c a).isLt
  dsimp [e] at hv
  omega

/-- A uniform elementary bound used to turn the quantitative estimate into
qualitative simultaneous recurrence. -/
theorem polynomial_decay_lt {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {k w : ℕ} (hk : 2 ≤ k) (hw : 0 < w) (hsize : C / ε < (k : ℝ)) :
    C / (k : ℝ) ^ w < ε := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hpows : ∀ n : ℕ, (1 : ℝ) ≤ (k : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        nlinarith
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  have hkpow : (k : ℝ) ≤ (k : ℝ) ^ (v + 1) := by
    rw [pow_succ]
    nlinarith [hpows v]
  have hsmall : C / (k : ℝ) < ε := by
    apply (div_lt_iff₀ hkpos).2
    have := (div_lt_iff₀ hε).1 hsize
    nlinarith
  have hcompare : C / (k : ℝ) ^ (v + 1) ≤ C / (k : ℝ) := by
    apply (div_le_div_iff₀ (pow_pos hkpos _) hkpos).2
    exact mul_le_mul_of_nonneg_left hkpow hC.le
  exact hcompare.trans_lt hsmall

/-- Theorem 1.7(i), conditional only on the explicitly stated Theorem 1.9.
The conclusion uses Definition 1.6, not the external nilmanifold bridge. -/
theorem twoLarge_nilBohrRecurrent (hmain : PolychromaticApproximation)
    {S : Set ℕ} (hS : TwoLarge S) : NilBohrRecurrent S := by
  intro m hm P ε hε
  let D : ℕ := 1 + ∑ i : Fin m, (P i).degree
  have hD : 0 < D := by dsimp [D]; omega
  have hdegree : ∀ i : Fin m, (P i).degree ≤ D := by
    intro i
    have hi := Finset.single_le_sum
      (s := Finset.univ) (f := fun j : Fin m => (P j).degree)
      (fun j _ => Nat.zero_le ((P j).degree)) (Finset.mem_univ i)
    dsimp [D]
    omega
  obtain ⟨C, hC, k₀, hk₀, hcolor⟩ := hmain 2 m D (by omega) hm hD
  obtain ⟨c, hc⟩ := hcolor P hdegree
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  let k := max k₀ N
  have hk₀k : k₀ ≤ k := Nat.le_max_left _ _
  have hNk : N ≤ k := Nat.le_max_right _ _
  have hk : 2 ≤ k := hk₀.trans hk₀k
  have hsize : C / ε < (k : ℝ) :=
    hN.trans_le (by exact_mod_cast hNk)
  obtain ⟨a, d, ha, hd, hdS, hmono⟩ := hS k hk c
  refine ⟨d, hd, hdS, ?_⟩
  intro i
  exact (hc a d k ha hd hk₀k (monochromatic_omitsColor c a d k hmono) i).trans_lt
    (polynomial_decay_lt hC hε hk (P i).degree_pos hsize)

@[simp] theorem integerDistance_add_intCast (x : ℝ) (z : ℤ) :
    integerDistance (x + (z : ℝ)) = integerDistance x := by
  unfold integerDistance
  rw [round_add_intCast, Int.cast_add]
  congr 1
  ring

/-- No wrap around the circle occurs when the scaled centered residual lies
strictly inside the centered unit interval. -/
theorem integerDistance_nat_mul_of_small (q : ℕ) (x : ℝ)
    (hsmall : |(q : ℝ) * (x - (round x : ℝ))| < 1 / 2) :
    integerDistance ((q : ℝ) * x) = (q : ℝ) * integerDistance x := by
  let u := (q : ℝ) * (x - (round x : ℝ))
  have hu : round u = 0 := by
    apply round_eq_zero_iff.2
    exact ⟨(abs_lt.1 hsmall).1.le, (abs_lt.1 hsmall).2⟩
  have heq : (q : ℝ) * x = u + ((q : ℤ) * round x : ℤ) := by
    dsimp [u]
    push_cast
    ring
  rw [heq, integerDistance_add_intCast]
  unfold integerDistance
  rw [hu]
  simp only [Int.cast_zero, sub_zero]
  dsimp [u]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]

/-- Lemma 5.1, proved from the explicitly assumed main theorem, without
assuming any further arithmetic or dynamical statement. -/
theorem constant_bootstrap (hmain : PolychromaticApproximation) :
    ArbitrarilySmallPolychromaticApproximation := by
  intro r m D hr hm hD ε hε
  obtain ⟨C, hC, k₀, hk₀, hcolor⟩ :=
    hmain r (m + m) D hr (by omega) hD
  obtain ⟨q, hqbig⟩ := exists_nat_gt (C / ε)
  have hqR : (0 : ℝ) < q := (div_pos hC hε).trans hqbig
  have hqC : C < (q : ℝ) * ε := (div_lt_iff₀ hε).1 hqbig
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (q : ℝ) * C)
  let k₁ := max k₀ N
  refine ⟨k₁, hk₀.trans (Nat.le_max_left _ _), ?_⟩
  intro P hP
  let P' : Fin (m + m) → SpecialGP :=
    Fin.addCases P (fun i => (P i).scale (q : ℝ))
  have hP' : ∀ i, (P' i).degree ≤ D := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [P', Fin.addCases_left] using hP j
    · simpa only [P', Fin.addCases_right, SpecialGP.degree_scale] using hP j
  obtain ⟨c, hc⟩ := hcolor P' hP'
  refine ⟨c, ?_⟩
  intro a d k ha hd hk homit i
  have hk₀k : k₀ ≤ k := (Nat.le_max_left _ _).trans hk
  have hNk : N ≤ k := (Nat.le_max_right _ _).trans hk
  have hk2 : 2 ≤ k := hk₀.trans hk₀k
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hleft := hc a d k ha hd hk₀k homit (Fin.castAdd m i)
  have hright := hc a d k ha hd hk₀k homit (Fin.natAdd m i)
  simp only [P', Fin.addCases_left] at hleft
  simp only [P', Fin.addCases_right, SpecialGP.degree_scale,
    SpecialGP.eval_scale] at hright
  have hsize : ((q : ℝ) * C) / (1 / 4 : ℝ) < (k : ℝ) := by
    have hNkR : (N : ℝ) ≤ k := by exact_mod_cast hNk
    norm_num at ⊢
    nlinarith
  have hquarter := polynomial_decay_lt (mul_pos hqR hC)
    (by norm_num : (0 : ℝ) < 1 / 4) hk2 (P i).degree_pos hsize
  have hsmall : |(q : ℝ) * ((P i).eval (d : ℝ) -
      (round ((P i).eval (d : ℝ)) : ℝ))| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hqR.le]
    have hmul := mul_le_mul_of_nonneg_left hleft hqR.le
    change (q : ℝ) * integerDistance ((P i).eval (d : ℝ)) < 1 / 2
    have hmul' : (q : ℝ) * integerDistance ((P i).eval (d : ℝ)) ≤
        ((q : ℝ) * C) / (k : ℝ) ^ (P i).degree := by
      simpa only [mul_div_assoc] using hmul
    linarith
  rw [integerDistance_nat_mul_of_small q _ hsmall] at hright
  have hpow : (0 : ℝ) < (k : ℝ) ^ (P i).degree := pow_pos hkR _
  apply (le_div_iff₀ hpow).2
  have hright' := (le_div_iff₀ hpow).1 hright
  apply (mul_le_mul_iff_right₀ hqR).1
  nlinarith

private theorem card_filter_partition {α : Type*} [DecidableEq α]
    (A : Finset α) (p : α → Prop) [DecidablePred p] :
    (A.filter p).card + (A.filter fun x => ¬ p x).card = A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
      by_cases hpa : p a <;> simp [Finset.filter_insert, ha, hpa] <;> omega

/-- Delete a smallest color class. The remaining set is progression-free,
and at least the proportion `(r-1)/r` is retained. No recurrence or main
approximation theorem is assumed here. -/
theorem finite_color_deletion {r k : ℕ} (hr : 0 < r)
    (c : ℕ → Fin r) (B : Set ℕ) (hcolor : ColoringFor c B k)
    (A : Finset ℕ) (hA : RestrictedAPFree A B k) :
    ∃ A' : Finset ℕ, A' ⊆ A ∧ APFree A' k ∧
      ((r : ℝ) - 1) * (A.card : ℝ) ≤ (r : ℝ) * (A'.card : ℝ) := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have havg : (A.card : ℝ) ≤
      (Finset.univ : Finset (Fin r)).card • ((A.card : ℝ) / r) := by
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp [ne_of_gt hrR])
  obtain ⟨e, _, he⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul
    (s := A) (t := Finset.univ) (f := c)
    (b := (A.card : ℝ) / r) hnonempty havg
  let A' := A.filter fun x => c x ≠ e
  refine ⟨A', Finset.filter_subset _ _, ?_, ?_⟩
  · intro a d ha hd hAP
    have homit : OmitsColor c a d k := by
      refine ⟨e, ?_⟩
      intro j hj
      exact (Finset.mem_filter.1 (hAP j hj)).2
    have hdB := hcolor a d ha hd homit
    apply hA a d ha hd hdB
    intro j hj
    exact (Finset.mem_filter.1 (hAP j hj)).1
  · have hpartition := card_filter_partition A (fun x => c x = e)
    have hpartitionR : ((A.filter fun x => c x = e).card : ℝ) +
        (A'.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hpartition
    have he' : ((A.filter fun x => c x = e).card : ℝ) * (r : ℝ) ≤
        (A.card : ℝ) := (le_div_iff₀ hrR).1 he
    nlinarith

theorem card_le_extremalNumber {A Ω : Finset ℕ} {k : ℕ}
    (hsub : A ⊆ Ω) (hfree : APFree A k) : A.card ≤ extremalNumber Ω k := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hfree⟩

theorem card_le_restrictedExtremalNumber {A Ω : Finset ℕ} {B : Set ℕ} {k : ℕ}
    (hsub : A ⊆ Ω) (hfree : RestrictedAPFree A B k) :
    A.card ≤ restrictedExtremalNumber Ω B k := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hfree⟩

theorem extremalNumber_le_restricted (Ω : Finset ℕ) (B : Set ℕ) (k : ℕ) :
    extremalNumber Ω k ≤ restrictedExtremalNumber Ω B k := by
  classical
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.1 hA
  apply card_le_restrictedExtremalNumber (Finset.mem_powerset.1 hsub)
  intro a d ha hd _ hAP
  exact hfree a d ha hd hAP

private theorem exists_restricted_extremizer (Ω : Finset ℕ) (B : Set ℕ)
    {k : ℕ} (hk : 0 < k) :
    ∃ A : Finset ℕ, A ⊆ Ω ∧ RestrictedAPFree A B k ∧
      restrictedExtremalNumber Ω B k = A.card := by
  classical
  have hempty : RestrictedAPFree ∅ B k := by
    intro a d ha hd hdB hAP
    have := hAP 0 hk
    simp at this
  have hnonempty : (Ω.powerset.filter fun A => RestrictedAPFree A B k).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ?_⟩
    exact ⟨Finset.mem_powerset.2 (Finset.empty_subset Ω), hempty⟩
  obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_sup _ hnonempty Finset.card
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.1 hA
  exact ⟨A, Finset.mem_powerset.1 hsub, hfree, heq⟩

/-- The complete extremal-number comparison extracted from a given coloring.
This combinatorial theorem has no hypothesis about Theorem 1.9. -/
theorem restricted_extremal_le_of_coloring {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (c : ℕ → Fin r) (B : Set ℕ) (hcolor : ColoringFor c B k) (Ω : Finset ℕ) :
    ((r : ℝ) - 1) * (restrictedExtremalNumber Ω B k : ℝ) ≤
      (r : ℝ) * (extremalNumber Ω k : ℝ) := by
  obtain ⟨A, hsub, hfree, heq⟩ := exists_restricted_extremizer Ω B hk
  obtain ⟨A', hsub', hfree', hcard⟩ := finite_color_deletion hr c B hcolor A hfree
  have hbound := card_le_extremalNumber (hsub'.trans hsub) hfree'
  have hboundR : (A'.card : ℝ) ≤ extremalNumber Ω k := by exact_mod_cast hbound
  rw [heq]
  exact hcard.trans (mul_le_mul_of_nonneg_left hboundR (Nat.cast_nonneg r))

/-- Corollary 1.11, with the main theorem left as an explicit hypothesis.
Both bounds, the coefficient-uniform threshold, and arbitrary finite `Ω`
are retained in the statement. -/
theorem szemeredi_number_comparison (hmain : PolychromaticApproximation)
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (m D : ℕ) (hm : 0 < m) (hD : 0 < D) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∀ k : ℕ, k₀ ≤ k → ∀ Ω : Finset ℕ,
          extremalNumber Ω k ≤
            restrictedExtremalNumber Ω (approximationNeighborhood P c k) k ∧
          (restrictedExtremalNumber Ω (approximationNeighborhood P c k) k : ℝ) ≤
            (1 + ε) * (extremalNumber Ω k : ℝ) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε + 1)
  have hrone : (1 : ℝ) < r := by
    have := div_pos (by norm_num : (0 : ℝ) < 1) hε
    linarith
  have hr2 : 2 ≤ r := by exact_mod_cast (by linarith : (1 : ℝ) < r)
  have hrpos : 0 < r := by omega
  have hden : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hratio : (r : ℝ) ≤ ((r : ℝ) - 1) * (1 + ε) := by
    have hdiv : 1 / ε < (r : ℝ) - 1 := by linarith
    have := (div_lt_iff₀ hε).1 hdiv
    nlinarith
  obtain ⟨k₀, hk₀, hcolors⟩ := constant_bootstrap hmain r m D hr2 hm hD c hc
  refine ⟨k₀, hk₀, ?_⟩
  intro P hP k hk Ω
  refine ⟨extremalNumber_le_restricted Ω _ k, ?_⟩
  obtain ⟨col, hcol⟩ := hcolors P hP
  have hcolor : ColoringFor col (approximationNeighborhood P c k) k := by
    intro a d ha hd homit
    exact ⟨hd, hcol a d k ha hd hk homit⟩
  have hkpos : 0 < k := by omega
  have hbound := restricted_extremal_le_of_coloring hrpos hkpos
    col (approximationNeighborhood P c k) hcolor Ω
  apply (mul_le_mul_iff_right₀ hden).1
  apply hbound.trans
  have := mul_le_mul_of_nonneg_right hratio
    (Nat.cast_nonneg (extremalNumber Ω k) : (0 : ℝ) ≤ extremalNumber Ω k)
  nlinarith

private theorem finite_unbounded_pigeonhole {ι : Type*} [Fintype ι]
    (P : ι → ℕ → Prop) (hP : ∀ n : ℕ, ∃ i : ι, P i n) :
    ∃ i : ι, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ P i n := by
  classical
  by_contra! h
  choose M hM using h
  let N := ∑ i : ι, M i
  obtain ⟨i, hi⟩ := hP N
  have hle : M i ≤ N := Finset.single_le_sum
    (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i)
  exact hM i N hle hi

theorem UpperDensityAtLeast.mono {A : Set ℕ} {δ η : ℝ}
    (hA : UpperDensityAtLeast A δ) (hη : η ≤ δ) : UpperDensityAtLeast A η := by
  intro ε hε N₀
  obtain ⟨N, hN, hpos, hdensity⟩ := hA ε hε N₀
  refine ⟨N, hN, hpos, ?_⟩
  linarith

/-- The complement of one color class has upper density at least `1-1/r`.
The proof first counts on finite intervals and then uses finite pigeonhole
on arbitrarily large interval lengths. -/
theorem exists_color_complement_upperDensity {r : ℕ} (hr : 0 < r)
    (c : ℕ → Fin r) :
    ∃ e : Fin r, UpperDensityAtLeast {n | c n ≠ e} (1 - 1 / (r : ℝ)) := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let P : Fin r → ℕ → Prop := fun e n =>
    (1 - 1 / (r : ℝ)) * ((n : ℝ) + 1) ≤
      (((Finset.Icc 1 (n + 1)).filter fun x => c x ≠ e).card : ℝ)
  have hall : ∀ n : ℕ, ∃ e : Fin r, P e n := by
    intro n
    let A := Finset.Icc 1 (n + 1)
    have hcard : A.card = n + 1 := by simp [A, Nat.card_Icc]
    have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty :=
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have havg : (A.card : ℝ) ≤
        (Finset.univ : Finset (Fin r)).card • ((A.card : ℝ) / r) := by
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp [ne_of_gt hrR])
    obtain ⟨e, _, he⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul
      (s := A) (t := Finset.univ) (f := c)
      (b := (A.card : ℝ) / r) hnonempty havg
    refine ⟨e, ?_⟩
    have hpart := card_filter_partition A (fun x => c x = e)
    have hpartR : ((A.filter fun x => c x = e).card : ℝ) +
        ((A.filter fun x => c x ≠ e).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hpart
    have hcardR : (A.card : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hcard
    change (1 - 1 / (r : ℝ)) * ((n : ℝ) + 1) ≤
      ((A.filter fun x => c x ≠ e).card : ℝ)
    rw [← hcardR]
    have heq : (1 - 1 / (r : ℝ)) * (A.card : ℝ) =
        (A.card : ℝ) - (A.card : ℝ) / r := by ring
    rw [heq]
    linarith
  obtain ⟨e, he⟩ := finite_unbounded_pigeonhole P hall
  refine ⟨e, ?_⟩
  intro ε hε N₀
  obtain ⟨n, hn, hPn⟩ := he N₀
  refine ⟨n + 1, by omega, by omega, ?_⟩
  have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hfrac : 1 - 1 / (r : ℝ) ≤
      (((Finset.Icc 1 (n + 1)).filter fun x => c x ≠ e).card : ℝ) /
        (n + 1 : ℕ) := by
    apply (le_div_iff₀ hnpos).2
    simpa only [P, Nat.cast_add, Nat.cast_one] using hPn
  simp only [Set.mem_ofPred_eq]
  exact (sub_le_self _ hε.le).trans hfrac

/-- Theorem 1.8, from the explicit Theorem 1.9 hypothesis. Upper density is
expressed by its epsilon--unbounded-subsequence definition above. -/
theorem densityLarge_nilBohrRecurrent (hmain : PolychromaticApproximation)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLarge S δ) : NilBohrRecurrent S := by
  intro m hm P ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (1 - δ))
  have hgap : 0 < 1 - δ := by linarith
  have hrecip : (1 : ℝ) < 1 / (1 - δ) := by
    apply (lt_div_iff₀ hgap).2
    linarith
  have hrone : (1 : ℝ) < r := hrecip.trans hr
  have hr2 : 2 ≤ r := by exact_mod_cast hrone
  have hrpos : 0 < r := by omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hδr : δ ≤ 1 - 1 / (r : ℝ) := by
    have hmul := (div_lt_iff₀ hgap).1 hr
    have hone : 1 / (r : ℝ) < 1 - δ := (div_lt_iff₀ hrR).2 (by nlinarith)
    linarith
  let D : ℕ := 1 + ∑ i : Fin m, (P i).degree
  have hD : 0 < D := by dsimp [D]; omega
  have hdegree : ∀ i : Fin m, (P i).degree ≤ D := by
    intro i
    have hi := Finset.single_le_sum
      (s := Finset.univ) (f := fun j : Fin m => (P j).degree)
      (fun j _ => Nat.zero_le ((P j).degree)) (Finset.mem_univ i)
    dsimp [D]
    omega
  obtain ⟨C, hC, k₀, hk₀, hcolors⟩ := hmain r m D hr2 hm hD
  obtain ⟨c, hc⟩ := hcolors P hdegree
  obtain ⟨e, he⟩ := exists_color_complement_upperDensity hrpos c
  have hdensity : UpperDensityAtLeast {n | c n ≠ e} δ := he.mono hδr
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  let k := max k₀ N
  have hk₀k : k₀ ≤ k := Nat.le_max_left _ _
  have hNk : N ≤ k := Nat.le_max_right _ _
  have hk : 2 ≤ k := hk₀.trans hk₀k
  obtain ⟨a, d, ha, hd, hdS, hAP⟩ := hS _ hdensity k hk
  have homit : OmitsColor c a d k := ⟨e, hAP⟩
  refine ⟨d, hd, hdS, ?_⟩
  intro i
  have hsize : C / ε < (k : ℝ) := hN.trans_le (by exact_mod_cast hNk)
  exact (hc a d k ha hd hk₀k homit i).trans_lt
    (polynomial_decay_lt hC hε hk (P i).degree_pos hsize)

/-- The relative count of `A` in `{1,...,N}`. At `N=0` it is zero. -/
def densityRatio (A : Set ℕ) (N : ℕ) : ℝ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n => n ∈ A).card / (N : ℝ)

/-- The usual real upper asymptotic density. -/
def upperDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (densityRatio A) Filter.atTop

theorem densityRatio_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ densityRatio A N := by
  unfold densityRatio
  positivity

theorem densityRatio_le_one (A : Set ℕ) (N : ℕ) : densityRatio A N ≤ 1 := by
  classical
  have hcount : ((Finset.Icc 1 N).filter fun n => n ∈ A).card ≤ N := by
    calc
      _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by simp [Nat.card_Icc]
  by_cases hN : N = 0
  · simp [densityRatio, hN]
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero hN)
    apply (div_le_iff₀ hNpos).2
    simpa only [one_mul] using (show
      (((Finset.Icc 1 N).filter fun n => n ∈ A).card : ℝ) ≤ (N : ℝ) by
        exact_mod_cast hcount)

/-- The density predicate used in the theorem is equivalent to the standard
`limsup` inequality; this rules out a change of density notion in translation. -/
theorem upperDensityAtLeast_iff (A : Set ℕ) (δ : ℝ) :
    UpperDensityAtLeast A δ ↔ δ ≤ upperDensity A := by
  classical
  have hbounded : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (densityRatio A) :=
    Filter.isBoundedUnder_of ⟨1, densityRatio_le_one A⟩
  have hlower : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (densityRatio A) :=
    Filter.isBoundedUnder_of ⟨0, densityRatio_nonneg A⟩
  have hcobounded := hlower.isCoboundedUnder_le
  constructor
  · intro hA
    by_contra hnot
    have hlt : upperDensity A < δ := lt_of_not_ge hnot
    let ε := (δ - upperDensity A) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hfreq : ∃ᶠ N in Filter.atTop, δ - ε ≤ densityRatio A N := by
      apply Filter.frequently_atTop.2
      intro N₀
      obtain ⟨N, hN, hpos, hdensity⟩ := hA ε hε N₀
      exact ⟨N, hN, hdensity⟩
    have hlimsup := Filter.le_limsup_of_frequently_le hfreq hbounded
    change δ - ε ≤ upperDensity A at hlimsup
    dsimp [ε] at hlimsup
    linarith
  · intro hA ε hε N₀
    have hlt : δ - ε < upperDensity A := by linarith
    have hfreq := Filter.frequently_lt_of_lt_limsup hcobounded hlt
    obtain ⟨N, hN, hdensity⟩ := Filter.frequently_atTop.1 hfreq (max N₀ 1)
    refine ⟨N, (Nat.le_max_left _ _).trans hN, ?_, hdensity.le⟩
    omega

/-- Theorem 1.8 with the ordinary `limsup` definition of upper density visible
in the Szemeredi-largeness hypothesis. -/
theorem densityLarge_limsup_nilBohrRecurrent (hmain : PolychromaticApproximation)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : ∀ A : Set ℕ, δ ≤ upperDensity A → ∀ k : ℕ, 2 ≤ k →
      ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
        ∀ j : ℕ, j < k → a + j * d ∈ A) : NilBohrRecurrent S := by
  apply densityLarge_nilBohrRecurrent hmain hδpos hδone
  intro A hA
  exact hS A ((upperDensityAtLeast_iff A δ).1 hA)

end NilBohr
end
end

/-! ## MainTheorem -/

/-!
# The uniform polychromatic approximation theorem

Theorem 1.9 is assembled here without a main-theorem hypothesis. A finite
family is encoded in one matrix, so a single omitted color controls every
expression. Constants are made uniform over all bounded matrix dimensions
before the family (and hence its coefficients) is chosen.
-/

section
noncomputable section

namespace NilBohr.MainTheorem

open Polynomial Matrix WeightedMatrices PolynomialRounding PrincipalIntervals
open MatrixOrbitColoring FamilyEncoding
open scoped BigOperators

/-- Theorem 1.9, with exactly the quantifier order recorded in Definitions. -/
theorem polychromaticApproximation : PolychromaticApproximation := by
  classical
  intro r m D hr hm hD
  let V := m * (D + 1)
  have hmatrix := fun n : Fin (V + 1) =>
    matrix_polynomial_orbit_coloring (n := n.val) V r (by omega : 1 ≤ r)
  choose B hB K hK hcolor using hmatrix
  let C : ℝ := 1 + ∑ n : Fin (V + 1), B n
  have hC : 0 < C := by
    have hs : 0 ≤ ∑ n : Fin (V + 1), B n :=
      Finset.sum_nonneg (fun n _ => (hB n).le)
    dsimp [C]
    linarith
  have hBC : ∀ n, B n ≤ C := by
    intro n
    have hs := Finset.single_le_sum (s := Finset.univ) (f := B)
      (fun j _ => (hB j).le) (Finset.mem_univ n)
    dsimp [C]
    linarith
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * C)
  let k₀ := 2 + T + ∑ n : Fin (V + 1), K n
  have hk₀ : 2 ≤ k₀ := by dsimp [k₀]; omega
  have hKbound : ∀ n, K n ≤ k₀ := by
    intro n
    have hs := Finset.single_le_sum (s := Finset.univ) (f := K)
      (fun j _ => Nat.zero_le (K j)) (Finset.mem_univ n)
    dsimp [k₀]
    omega
  refine ⟨C, hC, k₀, hk₀, ?_⟩
  intro P hP
  obtain ⟨N, hN, a, ha, habound, A, hA, hdA, hblocks⟩ := family_encoding m D P hP
  let n : Fin (V + 1) := ⟨N, by dsimp [V]; omega⟩
  have hweightsD : ∀ i j, i < j → a j - a i ≤ V := by
    intro i j hij
    exact (Nat.sub_le _ _).trans (habound j)
  obtain ⟨coloring, hcoloring⟩ := hcolor n a ha hweightsD A hA hdA
  refine ⟨coloring, ?_⟩
  intro α d k hα hd hk homit
  obtain ⟨γ, E, hγ, hiγ, hE, hprod, hbound⟩ :=
    hcoloring α d k hd ((hKbound n).trans hk) homit
  have hk2 : 2 ≤ k := hk₀.trans hk
  have hhalfsize : C / (1 / 2 : ℝ) < (k : ℝ) := by
    have hTk : T ≤ k := by dsimp [k₀] at hk; omega
    have hTkR : (T : ℝ) ≤ k := by exact_mod_cast hTk
    norm_num
    linarith
  have hboundC : ∀ i j, i < j → |E i j| ≤ C / (k : ℝ) ^ (a j - a i) := by
    intro i j hij
    exact (hbound i j hij).trans
      (div_le_div_of_nonneg_right (hBC n) (pow_nonneg (Nat.cast_nonneg k) _))
  have hsmall : ∀ i j, i < j → |E i j| < 1 / 2 := by
    intro i j hij
    have hw : 0 < a j - a i := Nat.sub_pos_of_lt (ha hij)
    exact (hboundC i j hij).trans_lt
      (polynomial_decay_lt hC (by norm_num) hk2 hw hhalfsize)
  intro v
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
    apply hsmall
    exact inclusion_strictMono b hb (Fin.castSucc_lt_last i)
  rw [(P v).decoding_of_integral_correction (d : ℝ) γ' E' hγ' hiγ' hband hsmall']
  have htop : (0 : Fin ((P v).extraDepth + 2)) < Fin.last ((P v).extraDepth + 1) := by
    change 0 < (P v).extraDepth + 1
    omega
  have hbnd := hboundC (inclusion b hb 0)
    (inclusion b hb (Fin.last ((P v).extraDepth + 1)))
    (inclusion_strictMono b hb htop)
  rw [hweight, (P v).top_right_weight] at hbnd
  exact hbnd

end NilBohr.MainTheorem
end
end

/-! ## Theorems -/

/-!
# Main results of Alweiss--Farhangi, arXiv:2610.16605v4

These public statements have no assumed main coloring theorem. They instantiate
the modular deductions in `Consequences.lean` with the proved Theorem 1.9.
`NilBohrRecurrent` is the paper's special-generalized-polynomial formulation;
see NilSystems and Separation for the dynamical implications and their assumptions.
-/

section

namespace NilBohr.Theorems

/-- Theorem 1.9: coefficient-uniform polychromatic approximation, with one
coloring fixed independently of the progression length. -/
theorem polychromaticApproximation : PolychromaticApproximation :=
  MainTheorem.polychromaticApproximation

/-- Theorem 1.7(i): every 2-large set is nil-Bohr recurrent in the arithmetic
sense of Definition 1.6. No main-theorem hypothesis remains. -/
theorem twoLarge_nilBohrRecurrent {S : Set ℕ} (hS : TwoLarge S) :
    NilBohrRecurrent S :=
  NilBohr.twoLarge_nilBohrRecurrent polychromaticApproximation hS

/-- Theorem 1.8: fixed-density Szemeredi-largeness implies nil-Bohr recurrence. -/
theorem densityLarge_nilBohrRecurrent {S : Set ℕ} {δ : ℝ}
    (hδpos : 0 < δ) (hδone : δ < 1) (hS : DensityLarge S δ) :
    NilBohrRecurrent S :=
  NilBohr.densityLarge_nilBohrRecurrent polychromaticApproximation hδpos hδone hS

/-- Theorem 1.8 with the ordinary real `limsup` definition of upper density
visible directly in the hypothesis. -/
theorem densityLarge_limsup_nilBohrRecurrent {S : Set ℕ} {δ : ℝ}
    (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : ∀ A : Set ℕ, δ ≤ upperDensity A → ∀ k : ℕ, 2 ≤ k →
      ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
        ∀ j : ℕ, j < k → a + j * d ∈ A) : NilBohrRecurrent S :=
  NilBohr.densityLarge_limsup_nilBohrRecurrent
    polychromaticApproximation hδpos hδone hS

/-- Lemma 5.1: the approximation constant can be prescribed arbitrarily,
while the progression threshold remains uniform in the real coefficients. -/
theorem constant_bootstrap : ArbitrarilySmallPolychromaticApproximation :=
  NilBohr.constant_bootstrap polychromaticApproximation

/-- Corollary 1.11: restricting the common difference to the shrinking
special-polynomial neighborhood changes the finite extremal number by at
most a factor `1+ε`, uniformly in the coefficients and finite ambient set. -/
theorem szemeredi_number_comparison
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (m D : ℕ) (hm : 0 < m) (hD : 0 < D) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∀ k : ℕ, k₀ ≤ k → ∀ Ω : Finset ℕ,
          extremalNumber Ω k ≤
            restrictedExtremalNumber Ω (approximationNeighborhood P c k) k ∧
          (restrictedExtremalNumber Ω (approximationNeighborhood P c k) k : ℝ) ≤
            (1 + ε) * (extremalNumber Ω k : ℝ) :=
  NilBohr.szemeredi_number_comparison polychromaticApproximation ε c hε hc m D hm hD

end NilBohr.Theorems
end

/-! ## GeneralDensity -/

/-!
# The abstract density variant after Theorem 1.8

Only a complement-of-one-color property is needed. Finite subadditivity by
itself is not substituted for that property. This file does not assert the
property for every possible density; the usual upper-density instance is
proved, and other density notions retain an explicit property hypothesis.
-/

section

noncomputable section

namespace NilBohr.GeneralDensity

open scoped BigOperators

/-- For every finite coloring, the complement of some color class has
density at least `1-1/r`. No continuity or additivity assumption is hidden. -/
def ComplementDensityProperty (density : Set ℕ → ℝ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ coloring : ℕ → Fin r,
    ∃ e : Fin r, 1 - 1 / (r : ℝ) ≤ density {n | coloring n ≠ e}

/-- Fixed-density Szemeredi-largeness with respect to a specified density
function. Starting points and differences are positive. -/
def DensityLargeFor (density : Set ℕ → ℝ) (S : Set ℕ) (δ : ℝ) : Prop :=
  ∀ A : Set ℕ, δ ≤ density A → ∀ k : ℕ, 2 ≤ k →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → a + j * d ∈ A

/-- The usual upper density has the required complement property. -/
theorem upperDensity_complementDensityProperty :
    ComplementDensityProperty upperDensity := by
  intro r hr coloring
  obtain ⟨e, he⟩ := exists_color_complement_upperDensity (by omega : 0 < r) coloring
  exact ⟨e, (upperDensityAtLeast_iff _ _).mp he⟩

/-- The generalized definition specializes to the existing ordinary
upper-density definition, with the limsup equivalence proved explicitly. -/
theorem densityLargeFor_upperDensity_iff (S : Set ℕ) (δ : ℝ) :
    DensityLargeFor upperDensity S δ ↔ DensityLarge S δ := by
  constructor
  · intro h A hA
    exact h A ((upperDensityAtLeast_iff A δ).mp hA)
  · intro h A hA
    exact h A ((upperDensityAtLeast_iff A δ).mpr hA)

/-- The density remark following Theorem 1.8. Every density satisfying the
stated complement property has the same recurrence implication. The main
coloring theorem is proved, not assumed, in this statement. -/
theorem densityLargeFor_nilBohrRecurrent
    (density : Set ℕ → ℝ) (hcomp : ComplementDensityProperty density)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor density S δ) : NilBohrRecurrent S := by
  intro m hm P ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (1 - δ))
  have hgap : 0 < 1 - δ := by linarith
  have hrecip : (1 : ℝ) < 1 / (1 - δ) := by
    apply (lt_div_iff₀ hgap).mpr
    linarith
  have hrone : (1 : ℝ) < r := hrecip.trans hr
  have hr2 : 2 ≤ r := by exact_mod_cast hrone
  have hrR : (0 : ℝ) < r := by linarith
  have hδr : δ ≤ 1 - 1 / (r : ℝ) := by
    have hmul := (div_lt_iff₀ hgap).mp hr
    have hone : 1 / (r : ℝ) < 1 - δ := (div_lt_iff₀ hrR).mpr (by nlinarith)
    linarith
  let D : ℕ := 1 + ∑ i : Fin m, (P i).degree
  have hD : 0 < D := by dsimp [D]; omega
  have hdegree : ∀ i : Fin m, (P i).degree ≤ D := by
    intro i
    have hi := Finset.single_le_sum
      (s := Finset.univ) (f := fun j : Fin m => (P j).degree)
      (fun j _ => Nat.zero_le ((P j).degree)) (Finset.mem_univ i)
    dsimp [D]
    omega
  obtain ⟨C, hC, k₀, hk₀, hcolors⟩ :=
    Theorems.polychromaticApproximation r m D hr2 hm hD
  obtain ⟨coloring, hcoloring⟩ := hcolors P hdegree
  obtain ⟨e, he⟩ := hcomp r hr2 coloring
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  let k := max k₀ N
  have hk₀k : k₀ ≤ k := Nat.le_max_left _ _
  have hNk : N ≤ k := Nat.le_max_right _ _
  have hk : 2 ≤ k := hk₀.trans hk₀k
  obtain ⟨a, d, ha, hd, hdS, hAP⟩ := hS {n | coloring n ≠ e} (hδr.trans he) k hk
  have homit : OmitsColor coloring a d k := ⟨e, hAP⟩
  refine ⟨d, hd, hdS, ?_⟩
  intro i
  have hsize : C / ε < (k : ℝ) := hN.trans_le (by exact_mod_cast hNk)
  exact (hcoloring a d k ha hd hk₀k homit i).trans_lt
    (polynomial_decay_lt hC hε hk (P i).degree_pos hsize)

end NilBohr.GeneralDensity
end
end

/-! ## SequenceDensity -/

/-!
# Upper densities along arbitrary finite-set sequences

The complement-density property holds for the limsup of relative counts
along every sequence of nonempty finite sets. No Følner assumption is needed
for this counting argument. Consequently it applies, in particular, to the
relative-count limsup along any specified additive or multiplicative Følner
sequence, without introducing or presupposing any amenability theorem.
-/

section
noncomputable section

namespace NilBohr.SequenceDensity

open GeneralDensity

/-- The relative count in one term of a finite-set sequence. -/
def ratio (F : ℕ → Finset ℕ) (A : Set ℕ) (N : ℕ) : ℝ := by
  classical
  exact ((F N).filter fun n => n ∈ A).card / ((F N).card : ℝ)

/-- Upper density along a specified finite-set sequence. -/
def upperDensityAlong (F : ℕ → Finset ℕ) (A : Set ℕ) : ℝ :=
  Filter.limsup (ratio F A) Filter.atTop

theorem ratio_nonneg (F : ℕ → Finset ℕ) (A : Set ℕ) (N : ℕ) :
    0 ≤ ratio F A N := by
  unfold ratio
  positivity

theorem ratio_le_one (F : ℕ → Finset ℕ) (A : Set ℕ) (N : ℕ) :
    ratio F A N ≤ 1 := by
  classical
  by_cases hzero : (F N).card = 0
  · simp [ratio, hzero]
  · have hpos : (0 : ℝ) < (F N).card := by
      exact_mod_cast (Nat.pos_of_ne_zero hzero)
    apply (div_le_iff₀ hpos).mpr
    simpa only [one_mul] using (show
      (((F N).filter fun n => n ∈ A).card : ℝ) ≤ (F N).card by
        exact_mod_cast Finset.card_filter_le (F N) (fun n => n ∈ A))

/-- At every finite nonempty sample, some color complement occupies at
least the fraction `1-1/r`. The selected color may depend on this sample. -/
theorem exists_color_complement_finite_ratio
    (F : Finset ℕ) (hF : F.Nonempty) {r : ℕ} (hr : 0 < r)
    (coloring : ℕ → Fin r) :
    ∃ e : Fin r, 1 - 1 / (r : ℝ) ≤
      ((F.filter fun n => coloring n ≠ e).card : ℝ) / F.card := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hFR : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hF
  have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have havg : (F.card : ℝ) ≤
      (Finset.univ : Finset (Fin r)).card • ((F.card : ℝ) / r) := by
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp [ne_of_gt hrR])
  obtain ⟨e, _, he⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul
    (s := F) (t := Finset.univ) (f := coloring)
    (b := (F.card : ℝ) / r) hnonempty havg
  refine ⟨e, ?_⟩
  have hpartR : ((F.filter fun n => coloring n = e).card : ℝ) +
      ((F.filter fun n => coloring n ≠ e).card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) (fun n => coloring n = e)
  apply (le_div_iff₀ hFR).mpr
  have heq : (1 - 1 / (r : ℝ)) * (F.card : ℝ) =
      (F.card : ℝ) - (F.card : ℝ) / r := by ring
  rw [heq]
  linarith

/-- One fixed color complement has the claimed upper density. Finite
pigeonhole is applied before taking the limsup, so the color is not allowed
to vary with the subsequence index in the conclusion. -/
theorem upperDensityAlong_complementDensityProperty
    (F : ℕ → Finset ℕ) (hF : ∀ N, (F N).Nonempty) :
    ComplementDensityProperty (upperDensityAlong F) := by
  intro r hr coloring
  have hfreq : ∃ᶠ N in Filter.atTop, ∃ e : Fin r,
      1 - 1 / (r : ℝ) ≤ ratio F {n | coloring n ≠ e} N := by
    apply Filter.frequently_atTop.mpr
    intro N
    refine ⟨N, le_rfl, ?_⟩
    simpa only [ratio, Set.mem_ofPred_eq] using
      exists_color_complement_finite_ratio (F N) (hF N) (by omega : 0 < r) coloring
  obtain ⟨e, he⟩ := Filter.frequently_exists.mp hfreq
  refine ⟨e, ?_⟩
  have hbounded : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (ratio F {n | coloring n ≠ e}) :=
    Filter.isBoundedUnder_of ⟨1, ratio_le_one F _⟩
  exact Filter.le_limsup_of_frequently_le he hbounded

/-- The fixed-density recurrence theorem for limsup relative counts along
any sequence of nonempty finite sets. No external density theorem is used. -/
theorem densityLargeFor_sequence_nilBohrRecurrent
    (F : ℕ → Finset ℕ) (hF : ∀ N, (F N).Nonempty)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor (upperDensityAlong F) S δ) : NilBohrRecurrent S :=
  densityLargeFor_nilBohrRecurrent (upperDensityAlong F)
    (upperDensityAlong_complementDensityProperty F hF) hδpos hδone hS

end NilBohr.SequenceDensity
end
end

/-! ## BanachDensity -/

/-!
# Additive upper Banach density and supremum-family density bridges

The additive definition is the usual limsup, over interval lengths, of the
supremum of relative counts over all translated intervals. The general
supremum-family result also applies to a nonempty family of finite-set
sequences. It does not assert a construction of multiplicative Følner
sequences or an equivalence with invariant means.
-/

section
noncomputable section

namespace NilBohr.BanachDensity

open GeneralDensity SequenceDensity Filter

/-- Relative count on `{a+1,...,a+N}`. -/
def intervalRatio (A : Set ℕ) (N a : ℕ) : ℝ :=
  ratio (fun _ => Finset.Icc (a + 1) (a + N)) A 0

theorem intervalRatio_nonneg (A : Set ℕ) (N a : ℕ) :
    0 ≤ intervalRatio A N a := ratio_nonneg _ _ _

theorem intervalRatio_le_one (A : Set ℕ) (N a : ℕ) :
    intervalRatio A N a ≤ 1 := ratio_le_one _ _ _

theorem intervalRatio_zero (A : Set ℕ) (N : ℕ) :
    intervalRatio A N 0 = densityRatio A N := by
  simp [intervalRatio, ratio, densityRatio, Nat.card_Icc]

def intervalSup (A : Set ℕ) (N : ℕ) : ℝ := ⨆ a : ℕ, intervalRatio A N a

theorem intervalRatio_le_sup (A : Set ℕ) (N a : ℕ) :
    intervalRatio A N a ≤ intervalSup A N :=
  le_ciSup ⟨1, by rintro _ ⟨b, rfl⟩; exact intervalRatio_le_one A N b⟩ a

theorem intervalSup_nonneg (A : Set ℕ) (N : ℕ) :
    0 ≤ intervalSup A N :=
  (intervalRatio_nonneg A N 0).trans (intervalRatio_le_sup A N 0)

theorem intervalSup_le_one (A : Set ℕ) (N : ℕ) :
    intervalSup A N ≤ 1 := ciSup_le (intervalRatio_le_one A N)

/-- Additive upper Banach density, using translated intervals of length N. -/
def upperAdditiveBanachDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (intervalSup A) Filter.atTop

theorem upperDensity_le_upperAdditiveBanachDensity (A : Set ℕ) :
    upperDensity A ≤ upperAdditiveBanachDensity A := by
  apply Filter.limsup_le_limsup
  · exact Filter.Eventually.of_forall fun N => by
      rw [← intervalRatio_zero A N]
      exact intervalRatio_le_sup A N 0
  · exact (Filter.isBoundedUnder_of ⟨0, densityRatio_nonneg A⟩).isCoboundedUnder_le
  · exact Filter.isBoundedUnder_of ⟨1, intervalSup_le_one A⟩

/-- Domination preserves precisely the complement property needed here. -/
theorem complementDensityProperty_mono
    (d₁ d₂ : Set ℕ → ℝ) (h₁ : ComplementDensityProperty d₁)
    (hdom : ∀ A, d₁ A ≤ d₂ A) : ComplementDensityProperty d₂ := by
  intro r hr c
  obtain ⟨e, he⟩ := h₁ r hr c
  exact ⟨e, he.trans (hdom _)⟩

theorem upperAdditiveBanachDensity_complementDensityProperty :
    ComplementDensityProperty upperAdditiveBanachDensity :=
  complementDensityProperty_mono upperDensity upperAdditiveBanachDensity
    upperDensity_complementDensityProperty upperDensity_le_upperAdditiveBanachDensity

theorem densityLargeFor_additiveBanach_nilBohrRecurrent
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor upperAdditiveBanachDensity S δ) : NilBohrRecurrent S :=
  densityLargeFor_nilBohrRecurrent upperAdditiveBanachDensity
    upperAdditiveBanachDensity_complementDensityProperty hδpos hδone hS

/-- Upper density as a supremum over an indexed family of finite-set sequences.
Nonemptiness and nonempty samples are hypotheses of the following theorem. -/
def familyUpperDensity {ι : Type*} (F : ι → ℕ → Finset ℕ) (A : Set ℕ) : ℝ :=
  ⨆ i, upperDensityAlong (F i) A

theorem upperDensityAlong_le_one (F : ℕ → Finset ℕ) (A : Set ℕ) :
    upperDensityAlong F A ≤ 1 := by
  apply Filter.limsup_le_of_le
  · exact (Filter.isBoundedUnder_of ⟨0, ratio_nonneg F A⟩).isCoboundedUnder_le
  · exact Filter.Eventually.of_forall (ratio_le_one F A)

theorem familyUpperDensity_complementDensityProperty
    {ι : Type*} [Nonempty ι] (F : ι → ℕ → Finset ℕ)
    (hF : ∀ i N, (F i N).Nonempty) :
    ComplementDensityProperty (familyUpperDensity F) := by
  let i : ι := Classical.choice inferInstance
  apply complementDensityProperty_mono (upperDensityAlong (F i))
    (familyUpperDensity F) (upperDensityAlong_complementDensityProperty (F i) (hF i))
  intro A
  change upperDensityAlong (F i) A ≤ ⨆ j, upperDensityAlong (F j) A
  exact le_ciSup (f := fun j => upperDensityAlong (F j) A)
    ⟨1, by rintro _ ⟨j, rfl⟩; exact upperDensityAlong_le_one (F j) A⟩ i

theorem densityLargeFor_family_nilBohrRecurrent
    {ι : Type*} [Nonempty ι] (F : ι → ℕ → Finset ℕ)
    (hF : ∀ i N, (F i N).Nonempty)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor (familyUpperDensity F) S δ) : NilBohrRecurrent S :=
  densityLargeFor_nilBohrRecurrent (familyUpperDensity F)
    (familyUpperDensity_complementDensityProperty F hF) hδpos hδone hS

end NilBohr.BanachDensity
end
end

/-! ## BohrConsequences -/

/-!
# The Bohr special case

These theorems cover the conclusions of Theorems 1.4 and 1.5, and a
coefficient-uniform linear-rate coloring consequence. They do not assert the
specific double-exponential dimension estimates discussed in Section 2.
-/

section
noncomputable section

namespace NilBohr

def BohrRecurrent (S : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ α : Fin m → ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ d : ℕ, 0 < d ∧ d ∈ S ∧ ∀ i, integerDistance (α i * (d : ℝ)) < ε

theorem NilBohrRecurrent.bohrRecurrent {S : Set ℕ} (hS : NilBohrRecurrent S) :
    BohrRecurrent S := by
  intro m hm α ε hε
  let P : Fin m → SpecialGP := fun i => .atom (α i) 1 (by decide)
  obtain ⟨d, hd, hdS, hb⟩ := hS m hm P ε hε
  refine ⟨d, hd, hdS, ?_⟩
  intro i
  simpa only [P, SpecialGP.eval, pow_one] using hb i

/-- Theorem 1.5, as a consequence of the proved nil-Bohr theorem. -/
theorem twoLarge_bohrRecurrent {S : Set ℕ} (hS : TwoLarge S) : BohrRecurrent S :=
  (twoLarge_nilBohrRecurrent MainTheorem.polychromaticApproximation hS).bohrRecurrent

/-- The one-dimensional conclusion recorded in Theorem 1.4. -/
theorem twoLarge_one_frequency {S : Set ℕ} (hS : TwoLarge S)
    (α ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ d ∈ S ∧ integerDistance (α * (d : ℝ)) < ε := by
  obtain ⟨d, hd, hdS, hb⟩ := twoLarge_bohrRecurrent hS 1 (by decide) (fun _ => α) ε hε
  exact ⟨d, hd, hdS, hb 0⟩

/-- The linear case has a coefficient-uniform `C/k` approximation rate. -/
theorem uniform_bohr_coloring (r m : ℕ) (hr : 2 ≤ r) (hm : 0 < m) :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ α : Fin m → ℝ, ∃ c : ℕ → Fin r,
      ∀ a d k : ℕ, 0 < a → 0 < d → k₀ ≤ k → OmitsColor c a d k →
        ∀ i, integerDistance (α i * (d : ℝ)) ≤ C / (k : ℝ) := by
  obtain ⟨C, hC, k₀, hk₀, hc⟩ :=
    MainTheorem.polychromaticApproximation r m 1 hr hm (by decide)
  refine ⟨C, hC, k₀, hk₀, ?_⟩
  intro α
  let P : Fin m → SpecialGP := fun i => .atom (α i) 1 (by decide)
  obtain ⟨c, hcolor⟩ := hc P (by intro i; exact le_rfl)
  refine ⟨c, ?_⟩
  intro a d k ha hd hk homit i
  simpa only [P, SpecialGP.degree, SpecialGP.eval, pow_one] using
    hcolor a d k ha hd hk homit i

/-- A two-color blocking threshold uniform over the frequencies. The
coloring works for all sufficiently long progressions simultaneously. -/
theorem uniform_bohr_blocking (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ α : Fin m → ℝ, ∃ c : ℕ → Fin 2,
      ∀ a d k : ℕ, 0 < a → 0 < d → K ≤ k →
        (∀ j : ℕ, j < k → c (a + j * d) = c a) →
          ∀ i, integerDistance (α i * (d : ℝ)) < ε := by
  obtain ⟨C, hC, k₀, hk₀, hc⟩ := uniform_bohr_coloring 2 m (by decide) hm
  obtain ⟨T, hT⟩ := exists_nat_gt (C / ε)
  let K := max k₀ T
  have hkK : k₀ ≤ K := Nat.le_max_left _ _
  have hTK : T ≤ K := Nat.le_max_right _ _
  refine ⟨K, hk₀.trans hkK, ?_⟩
  intro α
  obtain ⟨c, hcolor⟩ := hc α
  refine ⟨c, ?_⟩
  intro a d k ha hd hk hmono i
  have hk2 := hk₀.trans (hkK.trans hk)
  have hsize : C / ε < (k : ℝ) :=
    hT.trans_le (by exact_mod_cast (hTK.trans hk))
  have hdecay : C / (k : ℝ) < ε := by
    simpa only [pow_one] using polynomial_decay_lt hC hε hk2 (by decide : 0 < 1) hsize
  exact (hcolor a d k ha hd (hkK.trans hk) (monochromatic_omitsColor c a d k hmono) i).trans_lt hdecay

end NilBohr
end
end

/-! ## BohrNumericalBound -/

/-!
# An explicit exponential bound for the elementary Bohr coloring

This estimate deliberately favors a simple certified absolute constant over
optimizing it. It converts the factorial denominator used in Section 2 into
the stated shape `exp ((C * d^2)^d)`.
-/

section
noncomputable section

namespace NilBohr.BohrNumericalBound

/-- The constant is not intended to be sharp. -/
theorem factorial_exponential_bound (d : ℕ) (hd : 0 < d) :
    6 * (d : ℝ) * (((4096 * d ^ 2) ^ d).factorial : ℝ) ≤
      Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) := by
  let N : ℕ := (4096 * d ^ 2) ^ d
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : 0 < (d : ℝ) := by positivity
  have hbase : 1 ≤ 4096 * d ^ 2 := by
    have : 0 < d ^ 2 := by positivity
    omega
  have hN1 : 1 ≤ N := one_le_pow₀ hbase
  have hNr1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNr0 : 0 < (N : ℝ) := by positivity
  have hNcast : (N : ℝ) = (4096 * (d : ℝ) ^ 2) ^ d := by
    simp [N]
  have hlogN : Real.log (N : ℝ) ≤ 4098 * (d : ℝ) ^ 2 := by
    rw [hNcast, Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have hlogC := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 4096)
    have hlogd := Real.log_le_self hd0.le
    norm_num only [Nat.cast_ofNat]
    calc
      (d : ℝ) * (Real.log 4096 + 2 * Real.log (d : ℝ))
          ≤ (d : ℝ) * (4096 + 2 * (d : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hd0.le
            linarith
      _ ≤ 4098 * (d : ℝ) ^ 2 := by nlinarith
  have hlog6d : Real.log (6 * (d : ℝ)) ≤ 6 * (d : ℝ) :=
    Real.log_le_self (by positivity)
  have hfac : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by
    exact_mod_cast Nat.factorial_le_pow N
  have hdPow : (d : ℝ) ^ 2 ≤ (4 : ℝ) ^ d := by
    have h2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast (show d < 2 ^ d from Nat.lt_two_pow_self).le
    calc
      (d : ℝ) ^ 2 ≤ ((2 : ℝ) ^ d) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = (4 : ℝ) ^ d := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have h8192 : (8192 : ℝ) ≤ (8192 : ℝ) ^ d :=
    le_self_pow₀ (by norm_num) (by omega)
  have hpoly : 4104 * (d : ℝ) ^ 2 ≤ (32768 : ℝ) ^ d := by
    calc
      4104 * (d : ℝ) ^ 2 ≤ 8192 * (d : ℝ) ^ 2 := by nlinarith [sq_nonneg (d : ℝ)]
      _ ≤ (8192 : ℝ) ^ d * (4 : ℝ) ^ d := mul_le_mul h8192 hdPow (by positivity) (by positivity)
      _ = (32768 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  have hbound : Real.log (6 * (d : ℝ) * (N : ℝ) ^ N) ≤
      (134217728 * (d : ℝ) ^ 2) ^ d := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    calc
      Real.log (6 * (d : ℝ)) + (N : ℝ) * Real.log (N : ℝ)
          ≤ 6 * (d : ℝ) + (N : ℝ) * (4098 * (d : ℝ) ^ 2) := by
            gcongr
      _ ≤ 4104 * (d : ℝ) ^ 2 * (N : ℝ) := by
        have hdSq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hNr1 (show 0 ≤ (d : ℝ) ^ 2 by positivity)
        nlinarith
      _ ≤ (32768 : ℝ) ^ d * (N : ℝ) := mul_le_mul_of_nonneg_right hpoly hNr0.le
      _ = (134217728 * (d : ℝ) ^ 2) ^ d := by
        rw [hNcast, ← mul_pow]
        congr 1
        ring
  calc
    6 * (d : ℝ) * (N.factorial : ℝ) ≤ 6 * (d : ℝ) * (N : ℝ) ^ N := by gcongr
    _ ≤ Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) :=
      Real.le_exp_of_log_le hbound

theorem factorial_exponential_bound_div (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) :
    6 * (d : ℝ) * (((4096 * d ^ 2) ^ d).factorial : ℝ) / ε ≤
      Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) / ε :=
  div_le_div_of_nonneg_right (factorial_exponential_bound d hd) hε.le

end NilBohr.BohrNumericalBound
end
end

/-! ## BoxColoring -/

/-!
# Uniform finite coloring of centered boxes

The finite alphabet depends only on the dimension and the requested side
length. Applying the finite van der Waerden theorem therefore gives a bound
chosen before the sequence of canonical representatives.
-/

section

noncomputable section

namespace NilBohr.BoxColoring

variable {ι : Type*}

def binCount (ξ : ℝ) : ℕ := Nat.floor (1 / ξ) + 1

theorem bin_lt_binCount (ξ : ℝ) (hξ : 0 < ξ) (x : ℝ)
    (hx : x ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) :
    Nat.floor ((x + 1 / 2) / ξ) < binCount ξ := by
  have hratio : (x + 1 / 2) / ξ ≤ 1 / ξ :=
    (div_le_div_iff_of_pos_right hξ).mpr (by linarith [hx.2])
  have hf := Nat.floor_mono hratio
  dsimp [binCount]
  omega

def smallBoxColor (ξ : ℝ) (hξ : 0 < ξ) (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) :
    ι → Fin (binCount ξ) :=
  fun i => ⟨Nat.floor ((x i + 1 / 2) / ξ), bin_lt_binCount ξ hξ (x i) (hx i)⟩

def lowerCorner (ξ : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i => (Nat.floor ((x i + 1 / 2) / ξ) : ℝ) * ξ - 1 / 2

theorem mem_bin (ξ : ℝ) (hξ : 0 < ξ) (x : ℝ) (hx : -(1 / 2 : ℝ) ≤ x) :
    x ∈ Set.Ico ((Nat.floor ((x + 1 / 2) / ξ) : ℝ) * ξ - 1 / 2)
      ((Nat.floor ((x + 1 / 2) / ξ) : ℝ) * ξ - 1 / 2 + ξ) := by
  have hnonneg : 0 ≤ (x + 1 / 2) / ξ := div_nonneg (by linarith) hξ.le
  have hlo := (le_div_iff₀ hξ).mp (Nat.floor_le hnonneg)
  have hhi := (div_lt_iff₀ hξ).mp (Nat.lt_floor_add_one ((x + 1 / 2) / ξ))
  constructor <;> nlinarith

theorem same_color_mem_common_box (ξ : ℝ) (hξ : 0 < ξ) (x y : ι → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2))
    (hy : ∀ i, y i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2))
    (hcolor : smallBoxColor ξ hξ y hy = smallBoxColor ξ hξ x hx) :
    ∀ i, y i ∈ Set.Icc (lowerCorner ξ x i) (lowerCorner ξ x i + ξ) := by
  intro i
  have heq := congrArg Fin.val (congrFun hcolor i)
  change Nat.floor ((y i + 1 / 2) / ξ) = Nat.floor ((x i + 1 / 2) / ξ) at heq
  have hmem := mem_bin ξ hξ (y i) (hy i).1
  rw [heq] at hmem
  exact ⟨hmem.1, hmem.2.le⟩

/-- A single finite length works for every sequence in a centered cube.
The extracted progression has positive step and lies entirely below that
length, and all its points lie in one coordinate box of side `ξ`. -/
theorem uniform_small_box_progression [Finite ι] (ξ : ℝ) (hξ : 0 < ξ)
    (M : ℕ) (hM : 0 < M) :
    ∃ W : ℕ, 0 < W ∧ ∀ f : ℕ → ι → ℝ,
      (∀ t i, f t i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) →
      ∃ b q : ℕ, 0 < q ∧ b + (M - 1) * q < W ∧
        ∃ lo : ι → ℝ, ∀ j < M, ∀ i,
          f (b + j * q) i ∈ Set.Icc (lo i) (lo i + ξ) := by
  classical
  obtain ⟨W, hW, hmono⟩ := finite_vanDerWaerden (ι → Fin (binCount ξ)) M hM
  refine ⟨W, hW, ?_⟩
  intro f hf
  let c : ℕ → (ι → Fin (binCount ξ)) := fun t => smallBoxColor ξ hξ (f t) (hf t)
  obtain ⟨b, q, hq, hbound, hcolor⟩ := hmono c
  refine ⟨b, q, hq, hbound, lowerCorner ξ (f b), ?_⟩
  intro j hj
  exact same_color_mem_common_box ξ hξ (f b) (f (b + j * q))
    (hf b) (hf (b + j * q)) (hcolor j hj)

end NilBohr.BoxColoring
end
end

/-! ## CanonicalRepInvariance -/

/-!
# The canonical representative is constant on right lattice cosets

Existence and uniqueness provide an actual representative function. Its
right-lattice invariance is proved here without assuming a quotient API.
-/

section
noncomputable section

namespace NilBohr.CanonicalRepresentative

open Matrix WeightedMatrices PolynomialRounding

variable {n : ℕ}

def chosenCorrection (A lo : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    Matrix (Fin n) (Fin n) ℝ := Classical.choose (correction_exists A lo hA)

theorem chosenCorrection_spec (A lo : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    UnitUpper (chosenCorrection A lo hA) ∧ IntegralMatrix (chosenCorrection A lo hA) ∧
      InUnitBox lo (A * chosenCorrection A lo hA) :=
  Classical.choose_spec (correction_exists A lo hA)

def canonicalRep (A lo : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    Matrix (Fin n) (Fin n) ℝ := A * chosenCorrection A lo hA

theorem canonicalRep_mem_box (A lo : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    InUnitBox lo (canonicalRep A lo hA) := (chosenCorrection_spec A lo hA).2.2

theorem canonicalRep_mul_lattice (A γ lo : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (hγ : UnitUpper γ) (hiγ : IntegralMatrix γ) :
    canonicalRep (A * γ) lo (unitUpper_mul A γ hA hγ) = canonicalRep A lo hA := by
  let B := chosenCorrection A lo hA
  let C := chosenCorrection (A * γ) lo (unitUpper_mul A γ hA hγ)
  have hB := chosenCorrection_spec A lo hA
  have hC := chosenCorrection_spec (A * γ) lo (unitUpper_mul A γ hA hγ)
  have hunique : γ * C = B := canonical_correction_unique A (γ * C) B lo hA
    (unitUpper_mul γ C hγ hC.1) hB.1 (integralMatrix_mul γ C hiγ hC.2.1) hB.2.1
    (by simpa only [← mul_assoc] using hC.2.2) hB.2.2
  change (A * γ) * C = A * B
  rw [mul_assoc, hunique]

end NilBohr.CanonicalRepresentative
end
end

/-! ## DensityCounterexample -/

/-!
# Finite subadditivity does not imply the color-complement property

This formalizes footnote 2 of arXiv:2610.16605v4. The set function is zero
on finite sets, one on cofinite sets, and one half otherwise. It is normalized,
monotone, translation invariant and finitely subadditive, but every complement
of a residue class modulo `r ≥ 3` has value one half.
-/

section
noncomputable section

namespace NilBohr.DensityCounterexample

open GeneralDensity

def density (A : Set ℕ) : ℝ := by
  classical
  exact if A.Finite then 0 else if Aᶜ.Finite then 1 else 1 / 2

theorem density_nonneg (A : Set ℕ) : 0 ≤ density A := by
  unfold density
  split_ifs <;> norm_num

theorem density_le_one (A : Set ℕ) : density A ≤ 1 := by
  unfold density
  split_ifs <;> norm_num

@[simp] theorem density_empty : density ∅ = 0 := by simp [density]

@[simp] theorem density_univ : density Set.univ = 1 := by
  simp [density, Set.infinite_univ]

theorem density_eq_zero_of_finite {A : Set ℕ} (hA : A.Finite) : density A = 0 := by
  simp [density, hA]

theorem density_eq_half {A : Set ℕ} (hA : A.Infinite) (hAc : Aᶜ.Infinite) :
    density A = 1 / 2 := by simp [density, hA, hAc]

theorem density_half_le_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    1 / 2 ≤ density A := by
  simp only [density, ite_eq_right hA]
  split_ifs <;> norm_num

theorem density_mono : Monotone density := by
  intro A B hAB
  by_cases hA : A.Finite
  · rw [density_eq_zero_of_finite hA]
    exact density_nonneg B
  have hB : ¬ B.Finite := fun h => hA (h.subset hAB)
  by_cases hAc : Aᶜ.Finite
  · have hBc : Bᶜ.Finite := hAc.subset (Set.compl_subset_compl.mpr hAB)
    simp [density, hA, hB, hAc, hBc]
  · rw [density_eq_half hA hAc]
    exact density_half_le_of_infinite hB

theorem finite_union_density {A : Set ℕ} (hA : A.Finite) (B : Set ℕ) :
    density (A ∪ B) = density B := by
  have hfinite : (A ∪ B).Finite ↔ B.Finite :=
    ⟨fun h => h.subset Set.subset_union_right, fun h => hA.union h⟩
  have hcofinite : (A ∪ B)ᶜ.Finite ↔ Bᶜ.Finite := by
    constructor
    · intro h
      apply (hA.union h).subset
      intro n hn
      by_cases hnA : n ∈ A
      · exact Or.inl hnA
      · exact Or.inr (by simpa using And.intro hnA hn)
    · intro h
      exact h.subset (Set.compl_subset_compl.mpr Set.subset_union_right)
  unfold density
  split_ifs <;> simp_all

theorem density_subadditive (A B : Set ℕ) : density (A ∪ B) ≤ density A + density B := by
  by_cases hA : A.Finite
  · rw [finite_union_density hA B, density_eq_zero_of_finite hA]
    simp
  by_cases hB : B.Finite
  · rw [Set.union_comm, finite_union_density hB A, density_eq_zero_of_finite hB]
    simp
  have h₁ := density_half_le_of_infinite hA
  have h₂ := density_half_le_of_infinite hB
  have h₃ := density_le_one (A ∪ B)
  linarith

/-- The binary inequality extends to every finite union, including the
empty union. -/
theorem density_finset_union_le {ι : Type*} (s : Finset ι) (A : ι → Set ℕ) :
    density (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, density (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have h := density_subadditive (A i) (⋃ j ∈ s, A j)
    linarith

theorem finite_shift_preimage_iff (A : Set ℕ) (t : ℕ) :
    ((fun n => n + t) ⁻¹' A).Finite ↔ A.Finite := by
  constructor
  · intro h
    apply ((Set.finite_lt_nat t).union (h.image (fun n => n + t))).subset
    intro n hn
    by_cases hnt : n < t
    · exact Or.inl hnt
    · right
      refine ⟨n - t, ?_, Nat.sub_add_cancel (by omega)⟩
      change n - t + t ∈ A
      rwa [Nat.sub_add_cancel (by omega)]
  · intro h
    exact h.preimage (fun a ha b hb hab => Nat.add_right_cancel hab)

theorem density_shift_preimage (A : Set ℕ) (t : ℕ) :
    density ((fun n => n + t) ⁻¹' A) = density A := by
  have hcompl : ((fun n => n + t) ⁻¹' A)ᶜ = (fun n => n + t) ⁻¹' Aᶜ := rfl
  have hf := finite_shift_preimage_iff A t
  have hc := finite_shift_preimage_iff Aᶜ t
  unfold density
  split_ifs <;> simp_all

theorem density_translate (A : Set ℕ) (t : ℕ) :
    density ((fun n => n + t) '' A) = density A := by
  have h := density_shift_preimage ((fun n => n + t) '' A) t
  have hinj : Function.Injective (fun n : ℕ => n + t) :=
    fun a b hab => Nat.add_right_cancel hab
  simpa only [Set.preimage_image_eq A hinj] using h.symm

theorem residue_infinite (r e : ℕ) (hr : 0 < r) (he : e < r) :
    Set.Infinite {n : ℕ | n % r = e} := by
  have hinj : Function.Injective (fun n : ℕ => r * n + e) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel hab)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro n ⟨k, rfl⟩
  simp [Nat.add_mod, Nat.mod_eq_of_lt he]

theorem residue_complement_infinite (r e : ℕ) (hr : 2 ≤ r) (_he : e < r) :
    Set.Infinite {n : ℕ | n % r ≠ e} := by
  let e' := if e = 0 then 1 else 0
  have he' : e' < r := by dsimp [e']; split_ifs <;> omega
  have hne : e' ≠ e := by dsimp [e']; split_ifs <;> omega
  apply (residue_infinite r e' (by omega) he').mono
  intro n hn
  exact fun h => hne (hn.symm.trans h)

theorem residue_complement_density (r e : ℕ) (hr : 2 ≤ r) (he : e < r) :
    density {n : ℕ | n % r ≠ e} = 1 / 2 := by
  apply density_eq_half (residue_complement_infinite r e hr he)
  convert residue_infinite r e (by omega) he using 1
  ext n
  simp

def residueColoring (r : ℕ) (hr : 0 < r) (n : ℕ) : Fin r :=
  ⟨n % r, Nat.mod_lt n hr⟩

theorem residueColoring_complement_density (r : ℕ) (hr : 3 ≤ r) (e : Fin r) :
    density {n | residueColoring r (by omega) n ≠ e} = 1 / 2 ∧
      density {n | residueColoring r (by omega) n ≠ e} < 1 - 1 / (r : ℝ) := by
  have hset : {n | residueColoring r (by omega) n ≠ e} = {n : ℕ | n % r ≠ e.val} := by
    ext n
    simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff, residueColoring]
  rw [hset, residue_complement_density r e.val (by omega) e.isLt]
  refine ⟨rfl, ?_⟩
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hrecip : 1 / (r : ℝ) < 1 / 2 := (div_lt_iff₀ hrR).2 (by nlinarith)
  linarith

theorem not_complementDensityProperty : ¬ ComplementDensityProperty density := by
  intro h
  obtain ⟨e, he⟩ := h 3 (by omega) (residueColoring 3 (by omega))
  exact (not_le_of_gt (residueColoring_complement_density 3 (by omega) e).2) he

end NilBohr.DensityCounterexample
end
end

/-! ## ExactSizeLemmas -/

/-!
# Exact compact-finiteness and interval-nonconstancy statements

These complete the literal conclusions of Lemmas 3.3 and 3.4, beyond the
weaker finite-selection and normalized-family versions needed by the main proof.
-/

section

noncomputable section

namespace NilBohr.SizeFunction

open Matrix PolynomialRounding

variable {n : ℕ}

/-- On a compact set of unitriangular matrices, the union of ALL minimizing
lattice corrections is finite. This is stronger than choosing one minimizer
from a finite set at each point. -/
theorem finite_all_minimizers_on_compact
    (K : Set (Matrix (Fin n) (Fin n) ℝ))
    (hK : IsCompact K) (hunit : ∀ A ∈ K, UnitUpper A) :
    Set.Finite {C : Lattice n | ∃ A ∈ K, size A = energy (A * C.val)} := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_energy.continuousOn
  obtain ⟨T, hT⟩ := hK.bddAbove_image continuous_adjugateBudget.continuousOn
  apply (finite_lattice_box (T * (B + 1))).subset
  rintro C ⟨A, hA, heq⟩ i j
  apply correction_entry_bound A (hunit A hA) C B T ?_ ?_ i j
  · rw [← heq]
    exact (size_le A (latticeOne n)).trans
      (by simpa [latticeOne] using hB (Set.mem_image_of_mem energy hA))
  · exact hT (Set.mem_image_of_mem adjugateBudget hA)

end NilBohr.SizeFunction

namespace NilBohr.ActualSizeColoring

open Polynomial Matrix PolynomialRounding MatrixPolynomialOscillation SizeFunction

variable {n : ℕ}

/-- The actual lattice-minimum size is nonconstant on every nondegenerate
real interval along every nonconstant unitriangular polynomial curve.
The witnesses `u,v` need not belong to the interval under consideration. -/
theorem polynomial_size_varies_on_interval
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (u v : ℝ) (huv : evalMat Q u ≠ evalMat Q v)
    (a b : ℝ) (hab : a < b) :
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b,
      size (evalMat Q s) ≠ size (evalMat Q t) := by
  classical
  let K := (fun t : ℝ => evalMat Q t) '' Set.Icc a b
  have hcurve : Continuous (fun t : ℝ => evalMat Q t) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (Q i j).continuous
  have hK : IsCompact K := isCompact_Icc.image hcurve
  have hunit : ∀ A ∈ K, UnitUpper A := by
    rintro _ ⟨t, ht, rfl⟩
    exact unitUpper_evalMat Q hQ t
  obtain ⟨S, hS⟩ := finite_selection_on_compact K hK hunit
  let T := S.image (fun C : Lattice n => C.val)
  apply finite_energy_selection_varies Q hQ u v huv T ?_ a b hab
    (fun t => size (evalMat Q t)) ?_
  · intro C hC
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC
    exact C.property.1
  · intro t ht
    obtain ⟨C, hC, heq⟩ := hS (evalMat Q t) (Set.mem_image_of_mem _ ht)
    exact ⟨C.val, Finset.mem_image.mpr ⟨C, hC, rfl⟩, heq⟩

end NilBohr.ActualSizeColoring
end
end

/-! ## ExampleThree -/

/-!
# The explicit four-by-four calculation in Example 3.9

This is the displayed example with arbitrary real entries `x,y,z`; substituting
the three monomials gives the paper's formula. All six strict upper entries
are checked, including the negative signs in the first two adjacent entries
and the positive sign in the terminal adjacent entry.
-/

section

noncomputable section

namespace NilBohr.ExampleThree

open Matrix PolynomialRounding CanonicalRepresentative MatrixDecoding
open scoped BigOperators

/-- Centered fractional part, with the paper's half-open endpoint convention. -/
def centered (x : ℝ) : ℝ := x - (round x : ℝ)

/-- The first matrix in Example 3.9. -/
def input (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, -x, 0, 0;
     0, 1, -y, 0;
     0, 0, 1, z;
     0, 0, 0, 1]

/-- The entire integer correction matrix displayed in Example 3.9. -/
def correction (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -round (-x), -round (x * (round (-y) : ℝ)),
       -round (x * (round (y * (round z : ℝ)) : ℝ));
     0, 1, -round (-y), -round (y * (round z : ℝ));
     0, 0, 1, -round z;
     0, 0, 0, 1]

/-- The displayed matrix of centered residuals. -/
def residual (x y z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, centered (-x), centered (x * (round (-y) : ℝ)),
       centered (x * (round (y * (round z : ℝ)) : ℝ));
     0, 1, centered (-y), centered (y * (round z : ℝ));
     0, 0, 1, centered z;
     0, 0, 0, 1]

/-- Every entry of the explicit product identity, not just the last column. -/
theorem explicit_product (x y z : ℝ) :
    input x y z * realMatrix (correction x y z) = residual x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [input, correction, residual, realMatrix, Matrix.mul_apply,
      Fin.sum_univ_succ, centered] <;> ring

theorem input_unitUpper (x y z : ℝ) : UnitUpper (input x y z) := by
  constructor
  · intro i j hji
    fin_cases i <;> fin_cases j <;> norm_num [input] at *
  · intro i
    fin_cases i <;> norm_num [input]

theorem correction_unitUpper (x y z : ℝ) :
    UnitUpper (realMatrix (correction x y z)) := by
  constructor
  · intro i j hji
    fin_cases i <;> fin_cases j <;> norm_num [correction, realMatrix] at *
  · intro i
    fin_cases i <;> norm_num [correction, realMatrix]

theorem correction_integral (x y z : ℝ) :
    IntegralMatrix (realMatrix (correction x y z)) :=
  fun i j => IsIntegralReal.intCast (correction x y z i j)

theorem residual_unitUpper (x y z : ℝ) : UnitUpper (residual x y z) := by
  rw [← explicit_product]
  exact unitUpper_mul _ _ (input_unitUpper x y z) (correction_unitUpper x y z)

/-- Every strict upper entry belongs to `[-1/2,1/2)`, including at ties. -/
theorem residual_centered (x y z : ℝ) :
    InUnitBox (fun _ _ => -(1 / 2 : ℝ)) (residual x y z) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [residual] at *
  all_goals exact centered_round_bounds _

/-- The displayed correction is the unique integral unitriangular correction
into the centered box. This verifies the assertion that the displayed product
is the canonical representative, rather than merely one product identity. -/
theorem explicit_canonical_unique (x y z : ℝ)
    (C : Matrix (Fin 4) (Fin 4) ℝ) (hC : UnitUpper C) (hiC : IntegralMatrix C)
    (hbox : InUnitBox (fun _ _ => -(1 / 2 : ℝ)) (input x y z * C)) :
    C = realMatrix (correction x y z) ∧ input x y z * C = residual x y z := by
  have hcorrection := canonical_correction_unique
    (input x y z) C (realMatrix (correction x y z))
    (fun _ _ => -(1 / 2 : ℝ)) (input_unitUpper x y z) hC
    (correction_unitUpper x y z) hiC (correction_integral x y z) hbox
    (by rw [explicit_product]; exact residual_centered x y z)
  exact ⟨hcorrection, by rw [hcorrection, explicit_product]⟩

/-- The top-right residual is exactly the centered nested expression. -/
theorem top_right_residual (x y z : ℝ) :
    residual x y z 0 3 = centered (x * (round (y * (round z : ℝ)) : ℝ)) := rfl

theorem top_right_integerDistance (x y z : ℝ) :
    integerDistance (x * (round (y * (round z : ℝ)) : ℝ)) =
      |residual x y z 0 3| := rfl

/-- The monomial substitution in the paper, with the syntactic expression
explicitly recorded as a `SpecialGP`. -/
theorem specialGP_example (α β γ : ℝ) (u v w : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (t : ℝ) :
    let P := SpecialGP.nest α u hu (SpecialGP.nest β v hv (SpecialGP.atom γ w hw))
    input (α * t ^ u) (β * t ^ v) (γ * t ^ w) *
        realMatrix (correction (α * t ^ u) (β * t ^ v) (γ * t ^ w)) =
      residual (α * t ^ u) (β * t ^ v) (γ * t ^ w) ∧
    integerDistance (P.eval t) =
      |residual (α * t ^ u) (β * t ^ v) (γ * t ^ w) 0 3| := by
  exact ⟨explicit_product _ _ _, rfl⟩

end NilBohr.ExampleThree
end
end

/-! ## FactorialClearing -/

/-!
# Clearing the denominators of weighted leading coefficients

The correction polynomial need not have integer coefficients. Integer-valued
polynomials only give factorial-integral coefficients. This file verifies
the common-factorial and weighted-dilation step explicitly.
-/

section

noncomputable section

namespace NilBohr.FactorialClearing

open Polynomial Matrix WeightedMatrices PolynomialRounding

variable {n : ℕ}

theorem factorial_mul_integral_of_le (w D : ℕ) (hwD : w ≤ D) (x : ℝ)
    (hx : IsIntegralReal ((w.factorial : ℝ) * x)) :
    IsIntegralReal ((D.factorial : ℝ) * x) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hwD
  have heq : (D.factorial : ℝ) * x = (k : ℝ) * ((w.factorial : ℝ) * x) := by
    rw [hk, Nat.cast_mul]
    ring
  rw [heq]
  simpa only [Int.cast_natCast] using (IsIntegralReal.intCast (k : ℤ)).mul hx

theorem nat_pow_mul_integral (k w : ℕ) (x : ℝ)
    (hx : IsIntegralReal x) : IsIntegralReal ((k : ℝ) ^ w * x) := by
  simpa only [Int.cast_natCast, Nat.cast_pow, Int.cast_pow] using
    (IsIntegralReal.intCast ((k ^ w : ℕ) : ℤ)).mul hx

theorem factorial_pow_mul_integral (w D : ℕ) (hwD : w ≤ D) (x : ℝ)
    (hx : IsIntegralReal ((w.factorial : ℝ) * x)) :
    IsIntegralReal ((D.factorial : ℝ) ^ w * x) := by
  cases w with
  | zero => simpa using hx
  | succ w =>
    have hclear := factorial_mul_integral_of_le (w + 1) D hwD x hx
    have hpow := nat_pow_mul_integral D.factorial w
      ((D.factorial : ℝ) * x) hclear
    simpa only [pow_succ, mul_assoc] using hpow

theorem unitUpper_extract (a : Fin n → ℕ)
    (C : Matrix (Fin n) (Fin n) ℝ[X]) (hC : UnitUpper C) :
    UnitUpper (extract a C) := by
  constructor
  · intro i j hji
    simp [extract, hC.1 i j hji]
  · intro i
    simp [extract, hC.2 i]

theorem unitUpper_dilate (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    UnitUpper (dilate a u A) := by
  constructor
  · intro i j hji
    simp [dilate, hA.1 i j hji]
  · intro i
    simp [dilate, hA.2 i]

/-- Multiplying weights by the common factorial produces an actual integral
unitriangular matrix, even though the original correction polynomial can
have nonintegral monomial coefficients. -/
theorem cleared_extract_integral (a : Fin n → ℕ) (D : ℕ)
    (C : Matrix (Fin n) (Fin n) ℝ[X])
    (hC : UnitUpper C) (hdC : DegreeBound a C) (hiC : IntegerValued C)
    (hD : ∀ i j, a j - a i ≤ D) :
    UnitUpper (dilate a (D.factorial : ℝ) (extract a C)) ∧
      IntegralMatrix (dilate a (D.factorial : ℝ) (extract a C)) := by
  refine ⟨unitUpper_dilate a _ _ (unitUpper_extract a C hC), ?_⟩
  intro i j
  apply factorial_pow_mul_integral (a j - a i) D (hD i j)
  apply factorial_mul_coeff_integral (C i j) (a j - a i) (hdC i j)
  intro k hk
  simpa only [evalMat, Int.cast_natCast] using hiC (k : ℤ) i j

/-- A single degree bound and small-box bound imply all of the entrywise
smallness inequalities used by the matrix rounding theorem. -/
theorem common_smallness (a : Fin n → ℕ) (D : ℕ) (ξ : ℝ)
    (hξ : 0 ≤ ξ) (hD : ∀ i j, a j - a i ≤ D)
    (hsmall : (2 : ℝ) ^ (D + 1) * ξ < 1) :
    ∀ i j, (2 : ℝ) ^ (a j - a i + 1) * ξ < 1 := by
  intro i j
  apply lt_of_le_of_lt _ hsmall
  apply mul_le_mul_of_nonneg_right _ hξ
  exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (hD i j) 1)

end NilBohr.FactorialClearing
end
end

/-! ## FurtherQuestions -/

/-! # Upper density, finite colorings and largeness -/

section

noncomputable section

open scoped BigOperators

namespace NilBohr

/-- Szemeredi-largeness for every set of positive ordinary upper density. -/
def SzemerediLarge (S : Set ℕ) : Prop :=
  ∀ A : Set ℕ, 0 < upperDensity A → ∀ k : ℕ, 2 ≤ k →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → a + j * d ∈ A

/-- Positive-density largeness supplies every fixed positive-density version. -/
theorem SzemerediLarge.densityLarge {S : Set ℕ} (hS : SzemerediLarge S)
    {η : ℝ} (hη : 0 < η) : DensityLarge S η := by
  intro A hA
  exact hS A (hη.trans_le ((upperDensityAtLeast_iff A η).1 hA))

/-- Equivalence with requiring every fixed-density threshold in `(0,1)`. -/
theorem szemerediLarge_iff_forall_densityLarge (S : Set ℕ) :
    SzemerediLarge S ↔ ∀ δ : ℝ, 0 < δ → δ < 1 → DensityLarge S δ := by
  constructor
  · intro hS δ hδ hδone
    exact hS.densityLarge hδ
  · intro hS A hA
    let δ := min (upperDensity A / 2) (1 / 2 : ℝ)
    have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδone : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδA : δ ≤ upperDensity A := (min_le_left _ _).trans (by linarith)
    exact hS δ hδpos hδone A ((upperDensityAtLeast_iff A δ).2 hδA)

private theorem finite_unbounded_choice {ι : Type*} [Fintype ι]
    (P : ι → ℕ → Prop) (hP : ∀ n : ℕ, ∃ i : ι, P i n) :
    ∃ i : ι, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ P i n := by
  classical
  by_contra! h
  choose M hM using h
  let N := ∑ i : ι, M i
  obtain ⟨i, hi⟩ := hP N
  have hle : M i ≤ N := Finset.single_le_sum
    (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i)
  exact hM i N hle hi

/-- A fixed color class has upper density at least the reciprocal of the
number of colors; the class is fixed along an unbounded sequence of intervals. -/
theorem exists_color_upperDensity {r : ℕ} (hr : 0 < r) (c : ℕ → Fin r) :
    ∃ e : Fin r, UpperDensityAtLeast {n | c n = e} (1 / (r : ℝ)) := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let P : Fin r → ℕ → Prop := fun e n =>
    ((n : ℝ) + 1) / r ≤
      (((Finset.Icc 1 (n + 1)).filter fun x => c x = e).card : ℝ)
  have hall : ∀ n : ℕ, ∃ e : Fin r, P e n := by
    intro n
    let A := Finset.Icc 1 (n + 1)
    have hcard : A.card = n + 1 := by simp [A, Nat.card_Icc]
    have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty :=
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have havg : (Finset.univ : Finset (Fin r)).card • ((A.card : ℝ) / r) ≤
        (A.card : ℝ) := by
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp [ne_of_gt hrR])
    obtain ⟨e, _, he⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := A) (t := Finset.univ) (f := c)
      (b := (A.card : ℝ) / r) (fun _ _ => Finset.mem_univ _) hnonempty havg
    refine ⟨e, ?_⟩
    simpa only [P, hcard, Nat.cast_add, Nat.cast_one] using he
  obtain ⟨e, he⟩ := finite_unbounded_choice P hall
  refine ⟨e, ?_⟩
  intro ε hε N₀
  obtain ⟨n, hn, hPn⟩ := he N₀
  refine ⟨n + 1, by omega, by omega, ?_⟩
  have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hfrac : 1 / (r : ℝ) ≤
      (((Finset.Icc 1 (n + 1)).filter fun x => c x = e).card : ℝ) /
        (n + 1 : ℕ) := by
    apply (le_div_iff₀ hnpos).2
    have heq : (1 / (r : ℝ)) * ((n + 1 : ℕ) : ℝ) = ((n : ℝ) + 1) / r := by
      push_cast
      ring
    rw [heq]
    exact hPn
  simp only [Set.mem_ofPred_eq]
  exact (sub_le_self _ hε.le).trans hfrac

/-- Largeness for every finite number of colors, with positive starts and steps. -/
def VanDerWaerdenLarge (S : Set ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ k : ℕ, 2 ≤ k → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

/-- The standard implication used in the parenthetical conclusion of
Section 6: positive-density largeness implies finite-color largeness. -/
theorem SzemerediLarge.vanDerWaerdenLarge {S : Set ℕ} (hS : SzemerediLarge S) :
    VanDerWaerdenLarge S := by
  intro r hr k hk c
  obtain ⟨e, he⟩ := exists_color_upperDensity hr c
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hdensity : 0 < upperDensity {n | c n = e} :=
    (one_div_pos.mpr hrR).trans_le ((upperDensityAtLeast_iff _ _).1 he)
  obtain ⟨a, d, ha, hd, hdS, hAP⟩ := hS _ hdensity k hk
  have hstart : c a = e := by simpa using hAP 0 (by omega)
  exact ⟨a, d, ha, hd, hdS, fun j hj => (hAP j hj).trans hstart.symm⟩

end NilBohr
end
end

/-! ## FiniteColorDensity -/

/-!
# The fixed-length density-to-color implication in the introduction

This isolates the assertion that `(delta,k)`-Szemeredi-largeness implies
`(floor (1/delta),k)`-van der Waerden largeness, including the endpoint
where `1/delta` is an integer.
-/

section
noncomputable section

namespace NilBohr

def DensityLargeAtLength (S : Set ℕ) (δ : ℝ) (k : ℕ) : Prop :=
  ∀ A : Set ℕ, UpperDensityAtLeast A δ →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → a + j * d ∈ A

def ColorLargeAtLength (S : Set ℕ) (r k : ℕ) : Prop :=
  ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

theorem densityLargeAtLength_colorLargeAtLength {S : Set ℕ} {δ : ℝ} {r k : ℕ}
    (hr : 0 < r) (hk : 0 < k) (hδr : δ ≤ 1 / (r : ℝ))
    (hS : DensityLargeAtLength S δ k) : ColorLargeAtLength S r k := by
  intro c
  obtain ⟨e, he⟩ := exists_color_upperDensity hr c
  obtain ⟨a, d, ha, hd, hdS, hAP⟩ := hS _ (he.mono hδr)
  have hstart : c a = e := by simpa using hAP 0 hk
  exact ⟨a, d, ha, hd, hdS, fun j hj => (hAP j hj).trans hstart.symm⟩

theorem densityLargeAtLength_floor_reciprocal {S : Set ℕ} {δ : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hk : 0 < k)
    (hS : DensityLargeAtLength S δ k) :
    ColorLargeAtLength S (Nat.floor (1 / δ)) k := by
  have hrecip : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa using hδone)
  have hr : 0 < Nat.floor (1 / δ) := Nat.floor_pos.mpr hrecip
  have hrR : (0 : ℝ) < Nat.floor (1 / δ) := by exact_mod_cast hr
  have hfloor := Nat.floor_le (show 0 ≤ 1 / δ by positivity)
  have hδr : δ ≤ 1 / (Nat.floor (1 / δ) : ℝ) := by
    apply (le_div_iff₀ hrR).mpr
    have h := (le_div_iff₀ hδ).mp hfloor
    nlinarith
  exact densityLargeAtLength_colorLargeAtLength hr hk hδr hS

end NilBohr
end
end

/-! ## MultiplicativeDensity -/

/-!
# The finite-test multiplicative translation-density formula

The density is `inf_F sup_d |{x∈F : x*d∈A}|/|F|`, where F ranges over
nonempty finite subsets of the POSITIVE integers and d is positive. Its
color-complement property is proved directly by finite product averaging.
The equivalence of this formula with invariant-mean or Følner formulations
of multiplicative upper Banach density is not assumed or proved here.
-/

section
noncomputable section

namespace NilBohr.MultiplicativeDensity

open GeneralDensity
open scoped BigOperators

abbrev Test := {F : Finset ℕ+ // F.Nonempty}

instance : Nonempty Test := ⟨⟨{1}, by simp⟩⟩

instance testNonempty (F : Test) : Nonempty ↥F.val := F.property.to_subtype

def testAverage (F : Test) (d : ℕ+) (A : Set ℕ) : ℝ := by
  classical
  exact 𝔼 x : ↥F.val, if ((x.val * d : ℕ+) : ℕ) ∈ A then 1 else 0

theorem testAverage_nonneg (F : Test) (d : ℕ+) (A : Set ℕ) :
    0 ≤ testAverage F d A := by
  apply Finset.expect_nonneg
  intro x hx
  split_ifs <;> norm_num

theorem testAverage_le_one (F : Test) (d : ℕ+) (A : Set ℕ) :
    testAverage F d A ≤ 1 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro x hx
  split_ifs <;> norm_num

theorem testAverage_add_complement (F : Test) (d : ℕ+) (A : Set ℕ) :
    testAverage F d A + testAverage F d Aᶜ = 1 := by
  classical
  unfold testAverage
  rw [← Finset.expect_add_distrib]
  calc
    _ = 𝔼 _x : ↥F.val, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro x hx
      simp only [Set.mem_compl_iff]
      split_ifs <;> norm_num
    _ = 1 := Fintype.expect_const 1

def testSup (F : Test) (A : Set ℕ) : ℝ := ⨆ d : ℕ+, testAverage F d A

theorem testAverage_le_sup (F : Test) (d : ℕ+) (A : Set ℕ) :
    testAverage F d A ≤ testSup F A := by
  exact le_ciSup (f := fun t : ℕ+ => testAverage F t A)
    ⟨1, by rintro _ ⟨t, rfl⟩; exact testAverage_le_one F t A⟩ d

theorem testSup_nonneg (F : Test) (A : Set ℕ) : 0 ≤ testSup F A :=
  (testAverage_nonneg F 1 A).trans (testAverage_le_sup F 1 A)

theorem testSup_le_one (F : Test) (A : Set ℕ) : testSup F A ≤ 1 :=
  ciSup_le (fun d => testAverage_le_one F d A)

/-- The finite-test translation-density formula on positive integers. -/
def translationDensity (A : Set ℕ) : ℝ := ⨅ F : Test, testSup F A

theorem expect_pi_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, Fintype (α i)] (e : ι) (f : (∀ i, α i) → ℝ) :
    (𝔼 ω : ∀ i, α i, f ω) =
      𝔼 y : ∀ j : {j // j ≠ e}, α j,
        𝔼 x : α e, f ((Equiv.piSplitAt e α).symm (x, y)) := by
  calc
    _ = 𝔼 p : α e × (∀ j : {j // j ≠ e}, α j),
        f ((Equiv.piSplitAt e α).symm p) :=
      Fintype.expect_equiv (Equiv.piSplitAt e α) f _
        (fun ω => congrArg f ((Equiv.piSplitAt e α).symm_apply_apply ω).symm)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]

/-- Finite convolution prevents every color from occupying more than 1/r
in every multiplicative translate of its own test set. -/
theorem finite_product_complement {r : ℕ} (hr : 0 < r)
    (c : ℕ → Fin r) (F : Fin r → Test) :
    ∃ e : Fin r, ∃ d : ℕ+,
      1 - 1 / (r : ℝ) ≤ testAverage (F e) d {n | c n ≠ e} := by
  classical
  let α : Fin r → Type := fun e => ↥(F e).val
  let prod : (∀ e, α e) → ℕ+ := fun ω => ∏ e, (ω e).val
  let score : (∀ e, α e) → Fin r → ℝ :=
    fun ω e => if c (prod ω : ℕ) = e then 1 else 0
  by_contra! h
  have havg (e : Fin r) (d : ℕ+) :
      1 / (r : ℝ) < 𝔼 x : α e,
        (if c (((x.val * d : ℕ+) : ℕ)) = e then (1 : ℝ) else 0) := by
    have hsum := testAverage_add_complement (F e) d {n | c n ≠ e}
    have hlt := h e d
    simp only [testAverage, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not] at hsum hlt
    linarith
  have hscore (e : Fin r) : 1 / (r : ℝ) < 𝔼 ω : ∀ e, α e, score ω e := by
    rw [expect_pi_split α e]
    have hinner (y : ∀ j : {j // j ≠ e}, α j) :
        1 / (r : ℝ) < 𝔼 x : α e,
          score ((Equiv.piSplitAt e α).symm (x, y)) e := by
      let d : ℕ+ := ∏ j : {j // j ≠ e}, (y j).val
      have hp (x : α e) :
          prod ((Equiv.piSplitAt e α).symm (x, y)) = x.val * d := by
        dsimp [prod, d]
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ e]
        simp only [Equiv.piSplitAt, Equiv.coe_fn_symm_mk]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        simp [j.property]
      simpa only [score, hp] using havg e d
    apply Finset.lt_expect
    · intro y hy
      exact (hinner y).le
    · obtain ⟨y⟩ := (inferInstance : Nonempty (∀ j : {j // j ≠ e}, α j))
      exact ⟨y, Finset.mem_univ y, hinner y⟩
  have htotal : (∑ e : Fin r, 𝔼 ω : ∀ e, α e, score ω e) = 1 := by
    rw [← Finset.expect_sum_comm]
    have hs (ω : ∀ e, α e) : ∑ e : Fin r, score ω e = 1 := by
      simp [score]
    simp_rw [hs]
    exact Fintype.expect_const 1
  have hsum := Finset.sum_lt_sum_of_nonempty
    (s := (Finset.univ : Finset (Fin r)))
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun e _ => hscore e)
  rw [htotal] at hsum
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hone : (∑ _e : Fin r, 1 / (r : ℝ)) = 1 := by simp [hrR]
  rw [hone] at hsum
  exact (lt_irrefl (1 : ℝ)) hsum

theorem translationDensity_complementDensityProperty :
    ComplementDensityProperty translationDensity := by
  intro r hr c
  by_contra! h
  have hF : ∀ e : Fin r, ∃ F : Test,
      testSup F {n | c n ≠ e} < 1 - 1 / (r : ℝ) := by
    intro e
    exact exists_lt_of_ciInf_lt (h e)
  choose F hF using hF
  obtain ⟨e, d, he⟩ := finite_product_complement (by omega : 0 < r) c F
  exact (not_le_of_gt ((testAverage_le_sup (F e) d _).trans_lt (hF e))) he

theorem densityLargeFor_multiplicativeTranslation_nilBohrRecurrent
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor translationDensity S δ) : NilBohrRecurrent S :=
  densityLargeFor_nilBohrRecurrent translationDensity
    translationDensity_complementDensityProperty hδpos hδone hS

end NilBohr.MultiplicativeDensity
end
end

/-! ## NeighborhoodConsequences -/

/-!
# Fixed and shrinking nil-Bohr neighborhoods

Monotonicity of the shrinking neighborhoods and the fixed-neighborhood
extremal-number conclusion stated in the abstract.
-/

section
noncomputable section

namespace NilBohr

def specialNeighborhood {m : ℕ} (P : Fin m → SpecialGP) (ρ : ℝ) : Set ℕ :=
  {d | 0 < d ∧ ∀ i, integerDistance ((P i).eval (d : ℝ)) < ρ}

/-- More allowed differences impose a stronger progression-free condition. -/
theorem restrictedExtremalNumber_antitone (Ω : Finset ℕ) (k : ℕ)
    {B B' : Set ℕ} (hBB' : B ⊆ B') :
    restrictedExtremalNumber Ω B' k ≤ restrictedExtremalNumber Ω B k := by
  classical
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.mp hA
  apply card_le_restrictedExtremalNumber (Finset.mem_powerset.mp hsub)
  intro a d ha hd hdB hAP
  exact hfree a d ha hd (hBB' hdB) hAP

/-- The neighborhoods in Corollary 1.11 shrink with the progression length. -/
theorem approximationNeighborhood_antitone {m : ℕ} (P : Fin m → SpecialGP)
    (c : ℝ) (hc : 0 ≤ c) {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) :
    approximationNeighborhood P c l ⊆ approximationNeighborhood P c k := by
  intro d hd
  refine ⟨hd.1, ?_⟩
  intro i
  apply (hd.2 i).trans
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  apply div_le_div_of_nonneg_left hc (pow_pos hkR _)
  exact pow_le_pow_left₀ hkR.le (by exact_mod_cast hkl) _

theorem approximationNeighborhood_subset_fixed {m : ℕ} (P : Fin m → SpecialGP)
    (ρ : ℝ) (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) :
    approximationNeighborhood P (ρ / 2) k ⊆ specialNeighborhood P ρ := by
  intro d hd
  refine ⟨hd.1, ?_⟩
  intro i
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (1 : ℝ) ≤ (k : ℝ) ^ (P i).degree := one_le_pow₀ hkR
  have hdiv : (ρ / 2) / (k : ℝ) ^ (P i).degree ≤ ρ / 2 :=
    div_le_self (by linarith) hp
  exact (hd.2 i).trans_lt (hdiv.trans_lt (by linarith))

/-- Restricting differences to a fixed nil-Bohr neighborhood changes the
finite extremal number by at most `1+ε` for sufficiently large lengths.
The threshold depends only on the radius, degrees, and family size. -/
theorem fixed_neighborhood_szemeredi_comparison
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ)
    (m D : ℕ) (hm : 0 < m) (hD : 0 < D) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∀ k : ℕ, k₀ ≤ k → ∀ Ω : Finset ℕ,
          extremalNumber Ω k ≤ restrictedExtremalNumber Ω (specialNeighborhood P ρ) k ∧
          (restrictedExtremalNumber Ω (specialNeighborhood P ρ) k : ℝ) ≤
            (1 + ε) * (extremalNumber Ω k : ℝ) := by
  obtain ⟨k₀, hk₀, hcomp⟩ :=
    Theorems.szemeredi_number_comparison ε (ρ / 2) hε (by linarith) m D hm hD
  refine ⟨k₀, hk₀, ?_⟩
  intro P hP k hk Ω
  refine ⟨extremalNumber_le_restricted Ω _ k, ?_⟩
  have hsub := approximationNeighborhood_subset_fixed P ρ hρ (by omega : 1 ≤ k)
  have hmono := restrictedExtremalNumber_antitone Ω k hsub
  have hmonoR : (restrictedExtremalNumber Ω (specialNeighborhood P ρ) k : ℝ) ≤
      restrictedExtremalNumber Ω (approximationNeighborhood P (ρ / 2) k) k := by
    exact_mod_cast hmono
  exact hmonoR.trans (hcomp P hP k hk Ω).2

end NilBohr
end
end

/-! ## PaperDefinitions -/

/-!
# Checked bridges between the paper's notation and the formal definitions

These small statements make the distance convention, tie convention, and
neighborhood-intersection reading of recurrence directly inspectable.
-/

section
noncomputable section

namespace NilBohr.PaperDefinitions

theorem integerDistance_eq_paper_formula (x : ℝ) :
    integerDistance x = min (Int.fract x) (1 - Int.fract x) :=
  abs_sub_round_eq_min x

theorem integerDistance_le_distance_to_integer (x : ℝ) (z : ℤ) :
    integerDistance x ≤ |x - (z : ℝ)| := round_le x z

theorem integerDistance_le_half (x : ℝ) : integerDistance x ≤ 1 / 2 :=
  abs_sub_round x

theorem rounding_eq_paper_formula (x : ℝ) : round x = ⌊x + 1 / 2⌋ := round_eq x

theorem centered_residual_mem (x : ℝ) :
    x - (round x : ℝ) ∈ Set.Ico (-(1 / 2)) (1 / 2) := by
  have h := (round_eq_iff (x := x) (n := round x)).mp rfl
  constructor <;> linarith [h.1, h.2]

/-- Both ties go toward the larger integer, including the negative tie. -/
theorem half_integer_endpoints :
    round (1 / 2 : ℝ) = 1 ∧ round (-(1 / 2) : ℝ) = 0 := by
  constructor <;> rw [round_eq] <;> norm_num

theorem nilBohrRecurrent_iff_intersects_neighborhoods (S : Set ℕ) :
    NilBohrRecurrent S ↔
      ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP, ∀ ε : ℝ, 0 < ε →
        (S ∩ specialNeighborhood P ε).Nonempty := by
  constructor
  · intro h m hm P ε hε
    obtain ⟨d, hd, hdS, hP⟩ := h m hm P ε hε
    exact ⟨d, hdS, hd, hP⟩
  · intro h m hm P ε hε
    obtain ⟨d, hdS, hd, hP⟩ := h m hm P ε hε
    exact ⟨d, hd, hdS, hP⟩

/-- The harmless unused value at zero has no effect on either recurrence
notion: common differences are strictly positive in both definitions. -/
theorem twoLarge_inter_positive_iff (S : Set ℕ) :
    TwoLarge (S ∩ {d | 0 < d}) ↔ TwoLarge S := by
  constructor
  · intro h k hk c
    obtain ⟨a, d, ha, hd, hdS, hmono⟩ := h k hk c
    exact ⟨a, d, ha, hd, hdS.1, hmono⟩
  · intro h k hk c
    obtain ⟨a, d, ha, hd, hdS, hmono⟩ := h k hk c
    exact ⟨a, d, ha, hd, ⟨hdS, hd⟩, hmono⟩

theorem nilBohrRecurrent_inter_positive_iff (S : Set ℕ) :
    NilBohrRecurrent (S ∩ {d | 0 < d}) ↔ NilBohrRecurrent S := by
  constructor
  · intro h m hm P ε hε
    obtain ⟨d, hd, hdS, hP⟩ := h m hm P ε hε
    exact ⟨d, hd, hdS.1, hP⟩
  · intro h m hm P ε hε
    obtain ⟨d, hd, hdS, hP⟩ := h m hm P ε hε
    exact ⟨d, hd, ⟨hdS, hd⟩, hP⟩

end NilBohr.PaperDefinitions
end
end

/-! ## QuantitativeBohrEnergy -/

/-!
# Quantitative geometry of the torus shell energy

The elementary estimates here retain the dependence on the number of
frequencies. They are independent of the compactness arguments used for
general polynomial curves.
-/

section
noncomputable section

namespace NilBohr.QuantitativeBohr

open scoped BigOperators

theorem integerDistance_nonneg (x : ℝ) : 0 ≤ integerDistance x := abs_nonneg _

theorem integerDistance_le_half (x : ℝ) : integerDistance x ≤ 1 / 2 := abs_sub_round x

theorem integerDistance_le_abs (x : ℝ) : integerDistance x ≤ |x| := by
  simpa [integerDistance] using round_le x (0 : ℤ)

theorem integerDistance_add_int (x : ℝ) (z : ℤ) :
    integerDistance (x + z) = integerDistance x := by
  unfold integerDistance
  rw [round_add_intCast, Int.cast_add]
  congr 1
  ring

theorem integerDistance_triangle (x y : ℝ) :
    integerDistance x ≤ |x - y| + integerDistance y := by
  calc
    integerDistance x ≤ |x - (round y : ℝ)| := round_le x (round y)
    _ = |(x - y) + (y - (round y : ℝ))| := by congr 1; ring
    _ ≤ |x - y| + integerDistance y := abs_add_le _ _

theorem integerDistance_lipschitz (x y : ℝ) :
    |integerDistance x - integerDistance y| ≤ |x - y| := by
  have hxy := integerDistance_triangle x y
  have hyx := integerDistance_triangle y x
  rw [abs_sub_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem squared_integerDistance_lipschitz (x y : ℝ) :
    |integerDistance x ^ 2 - integerDistance y ^ 2| ≤ |x - y| := by
  have hx0 := integerDistance_nonneg x
  have hy0 := integerDistance_nonneg y
  have hx := integerDistance_le_half x
  have hy := integerDistance_le_half y
  have heq : integerDistance x ^ 2 - integerDistance y ^ 2 =
      (integerDistance x - integerDistance y) * (integerDistance x + integerDistance y) := by ring
  rw [heq, abs_mul, abs_of_nonneg (add_nonneg hx0 hy0)]
  calc
    |integerDistance x - integerDistance y| * (integerDistance x + integerDistance y) ≤
        |x - y| * (integerDistance x + integerDistance y) :=
      mul_le_mul_of_nonneg_right (integerDistance_lipschitz x y) (add_nonneg hx0 hy0)
    _ ≤ |x - y| := mul_le_of_le_one_right (abs_nonneg _) (by linarith)

def energy {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, integerDistance (x i) ^ 2

def speed {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i, |v i|

def curveEnergy {d : ℕ} (x v : Fin d → ℝ) (t : ℝ) : ℝ :=
  energy (fun i => x i + t * v i)

theorem speed_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ speed v :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem abs_le_speed {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ speed v :=
  Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)

theorem speed_sq_le {d : ℕ} (v : Fin d → ℝ) :
    speed v ^ 2 ≤ (d : ℝ) * ∑ i, v i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun i => |v i|)
  simpa [speed, sq_abs] using h

theorem energy_add_int {d : ℕ} (x : Fin d → ℝ) (z : Fin d → ℤ) :
    energy (fun i => x i + z i) = energy x := by
  simp only [energy, integerDistance_add_int]

theorem curveEnergy_lipschitz {d : ℕ} (x v : Fin d → ℝ) (s t : ℝ) :
    |curveEnergy x v t - curveEnergy x v s| ≤ |t - s| * speed v := by
  unfold curveEnergy energy speed
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, (integerDistance (x i + t * v i) ^ 2 - integerDistance (x i + s * v i) ^ 2)| ≤
        ∑ i, |integerDistance (x i + t * v i) ^ 2 - integerDistance (x i + s * v i) ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |t - s| * |v i| := by
      apply Finset.sum_le_sum
      intro i hi
      have h := squared_integerDistance_lipschitz (x i + t * v i) (x i + s * v i)
      have heq : x i + t * v i - (x i + s * v i) = (t - s) * v i := by ring
      simpa only [heq, abs_mul] using h
    _ = |t - s| * ∑ i, |v i| := (Finset.mul_sum _ _ _).symm

theorem round_monotone_real : Monotone (round : ℝ → ℤ) := by
  intro x y hxy
  simp only [round_eq]
  exact Int.floor_mono (by linarith)

theorem round_difference_bound (x y : ℝ) :
    |(round y : ℝ) - (round x : ℝ)| ≤ |y - x| + 1 := by
  have hx := abs_sub_round x
  have hy := abs_sub_round y
  have hdecomp : (round y : ℝ) - (round x : ℝ) =
      ((round y : ℝ) - y) + (y - x) + (x - (round x : ℝ)) := by ring
  rw [hdecomp]
  calc
    |((round y : ℝ) - y) + (y - x) + (x - (round x : ℝ))| ≤
        |(round y : ℝ) - y| + |y - x| + |x - (round x : ℝ)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |y - x| + 1 := by rw [abs_sub_comm (round y : ℝ) y]; linarith

/-- Rounding a real affine sequence has total variation at most its
Euclidean displacement plus one; the bound does not grow with the sample count. -/
theorem sum_round_increments_le (x u : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      |(round (x + (j + 1 : ℕ) * u) : ℝ) - (round (x + (j : ℝ) * u) : ℝ)|) ≤
      (N : ℝ) * |u| + 1 := by
  let f : ℕ → ℝ := fun j => (round (x + (j : ℝ) * u) : ℝ)
  have hend : |f N - f 0| ≤ (N : ℝ) * |u| + 1 := by
    have h := round_difference_bound x (x + (N : ℝ) * u)
    simpa [f, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using h
  change (∑ j ∈ Finset.range N, |f (j + 1) - f j|) ≤ _
  by_cases hu : 0 ≤ u
  · have hf : Monotone f := by
      intro a b hab
      apply Int.cast_le.mpr
      apply round_monotone_real
      have hmul := mul_le_mul_of_nonneg_right
        (show (a : ℝ) ≤ b by exact_mod_cast hab) hu
      linarith
    have hsum : (∑ j ∈ Finset.range N, |f (j + 1) - f j|) = f N - f 0 := by
      simp_rw [abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ _)))]
      exact Finset.sum_range_sub f N
    rw [hsum]
    exact (le_abs_self _).trans hend
  · have hf : Antitone f := by
      intro a b hab
      apply Int.cast_le.mpr
      apply round_monotone_real
      have hmul := mul_le_mul_of_nonpos_right
        (show (a : ℝ) ≤ b by exact_mod_cast hab) (le_of_not_ge hu)
      linarith
    have hsum : (∑ j ∈ Finset.range N, |f (j + 1) - f j|) = -(f N - f 0) := by
      simp_rw [abs_of_nonpos (sub_nonpos.mpr (hf (Nat.le_succ _)))]
      rw [Finset.sum_neg_distrib, Finset.sum_range_sub]
    rw [hsum]
    exact (neg_le_abs _).trans hend

/-- If the number of mesh cells exceeds the total possible rounded-coordinate
variation, one cell has identical rounded coordinates at both endpoints. -/
theorem exists_constant_round_cell {d : ℕ} (x v : Fin d → ℝ)
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hcount : (N : ℝ) * δ * speed v + d < N) :
    ∃ j : ℕ, j < N ∧ ∀ i,
      round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) =
        round (x i + (j : ℝ) * δ * v i) := by
  classical
  let jump : ℕ → Fin d → ℝ := fun j i =>
    |(round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) : ℝ) -
      (round (x i + (j : ℝ) * δ * v i) : ℝ)|
  have htotal : (∑ j ∈ Finset.range N, ∑ i, jump j i) ≤
      (N : ℝ) * δ * speed v + d := by
    rw [Finset.sum_comm]
    calc
      (∑ i, ∑ j ∈ Finset.range N, jump j i) ≤
          ∑ i : Fin d, ((N : ℝ) * |δ * v i| + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [jump, mul_assoc] using sum_round_increments_le (x i) (δ * v i) N
      _ = (N : ℝ) * δ * speed v + d := by
        simp_rw [abs_mul, abs_of_nonneg hδ]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [← Finset.mul_sum]
        simp only [speed, Finset.mul_sum, mul_assoc]
  by_contra! h
  have hlower : (N : ℝ) ≤ ∑ j ∈ Finset.range N, ∑ i, jump j i := by
    calc
      (N : ℝ) = ∑ _j ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ Finset.range N, ∑ i, jump j i := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨i, hi⟩ := h j (Finset.mem_range.mp hj)
        have hone : (1 : ℝ) ≤ jump j i := by
          have hne : round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) -
              round (x i + (j : ℝ) * δ * v i) ≠ 0 := sub_ne_zero.mpr hi
          have hpos := abs_pos.mpr hne
          have hz : (1 : ℤ) ≤ |round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) -
              round (x i + (j : ℝ) * δ * v i)| := by omega
          dsimp [jump]
          exact_mod_cast hz
        exact hone.trans (Finset.single_le_sum (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  linarith

/-- A nonstationary torus line has a boundary-free interval of duration
`1/(4*speed)` before time `2*d/speed`. -/
theorem exists_long_constant_round_cell {d : ℕ} (hd : 0 < d)
    (x v : Fin d → ℝ) (hv : 0 < speed v) :
    ∃ j : ℕ, j < 8 * d ∧ ∀ i,
      round (x i + ((j + 1 : ℕ) : ℝ) * (1 / (4 * speed v)) * v i) =
        round (x i + (j : ℝ) * (1 / (4 * speed v)) * v i) := by
  apply exists_constant_round_cell x v (8 * d) (1 / (4 * speed v)) (by positivity)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heq : ((8 * d : ℕ) : ℝ) * (1 / (4 * speed v)) * speed v = 2 * d := by
    push_cast
    field_simp
    ring
  rw [heq]
  push_cast
  linarith

theorem round_affine_constant_between (x v s t : ℝ) (_hst : s ≤ t)
    (heq : round (x + t * v) = round (x + s * v))
    (u : ℝ) (hu : u ∈ Set.Icc s t) :
    round (x + u * v) = round (x + s * v) := by
  by_cases hv : 0 ≤ v
  · have hlo : round (x + s * v) ≤ round (x + u * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonneg_right hu.1 hv]
    have hhi : round (x + u * v) ≤ round (x + t * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonneg_right hu.2 hv]
    omega
  · have hlo : round (x + t * v) ≤ round (x + u * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonpos_right hu.2 (le_of_not_ge hv)]
    have hhi : round (x + u * v) ≤ round (x + s * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonpos_right hu.1 (le_of_not_ge hv)]
    omega

/-- On a boundary-free cell the torus energy has exactly the Euclidean
quadratic second difference. -/
theorem curveEnergy_second_difference {d : ℕ} (x v : Fin d → ℝ)
    (s t : ℝ) (hst : s ≤ t)
    (heq : ∀ i, round (x i + t * v i) = round (x i + s * v i)) :
    curveEnergy x v s + curveEnergy x v t - 2 * curveEnergy x v ((s + t) / 2) =
      (t - s) ^ 2 / 2 * ∑ i, v i ^ 2 := by
  unfold curveEnergy energy integerDistance
  simp only [sq_abs]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hm := round_affine_constant_between (x i) (v i) s t hst (heq i)
    ((s + t) / 2) (by constructor <;> linarith)
  rw [heq i, hm]
  ring

/-- An explicit torus-line oscillation bound: a nonstationary line cannot
remain within `1/(256*d)` of a single energy level throughout time
`[0, 2*d/speed]`. This is the quantitative geometric step in Section 2. -/
theorem not_confined_curveEnergy {d : ℕ} (hd : 0 < d)
    (x v : Fin d → ℝ) (hv : 0 < speed v) (A : ℝ) :
    ¬ (∀ t ∈ Set.Icc (0 : ℝ) (2 * d / speed v),
      |curveEnergy x v t - A| ≤ 1 / (256 * d)) := by
  intro hconf
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let δ : ℝ := 1 / (4 * speed v)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨j, hj, hjround⟩ := exists_long_constant_round_cell hd x v hv
  let s : ℝ := (j : ℝ) * δ
  let t : ℝ := ((j + 1 : ℕ) : ℝ) * δ
  have hst : s ≤ t := by dsimp [s, t]; push_cast; nlinarith
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg j) hδ.le
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have htT : t ≤ 2 * d / speed v := by
    calc
      t ≤ ((8 * d : ℕ) : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show j + 1 ≤ 8 * d by omega)) hδ.le
      _ = 2 * d / speed v := by dsimp [δ]; push_cast; ring
  have hsT : s ≤ 2 * d / speed v := hst.trans htT
  have hm0 : 0 ≤ (s + t) / 2 := by positivity
  have hmT : (s + t) / 2 ≤ 2 * d / speed v := by linarith
  have hs := abs_le.mp (hconf s ⟨hs0, hsT⟩)
  have ht := abs_le.mp (hconf t ⟨ht0, htT⟩)
  have hm := abs_le.mp (hconf ((s + t) / 2) ⟨hm0, hmT⟩)
  have hdiff : t - s = δ := by dsimp [t, s]; push_cast; ring
  have heq := curveEnergy_second_difference x v s t hst hjround
  rw [hdiff] at heq
  have hupper : δ ^ 2 / 2 * (∑ i, v i ^ 2) ≤ 4 * (1 / (256 * d)) := by linarith
  have hcs := speed_sq_le v
  have hform : δ ^ 2 / 2 * (∑ i, v i ^ 2) = (∑ i, v i ^ 2) / (32 * speed v ^ 2) := by
    dsimp [δ]
    field_simp
    ring
  have hlower : 1 / (32 * d) ≤ δ ^ 2 / 2 * (∑ i, v i ^ 2) := by
    rw [hform]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hstrict : 4 * (1 / (256 * (d : ℝ))) < 1 / (32 * d) := by
    calc
      4 * (1 / (256 * (d : ℝ))) = (1 / 64 : ℝ) / d := by ring
      _ < (1 / 32 : ℝ) / d := div_lt_div_of_pos_right (by norm_num) hdR
      _ = 1 / (32 * d) := by ring
  linarith

end NilBohr.QuantitativeBohr
end
end

/-! ## QuantitativeBohrShell -/

/-!
# An explicit two-color torus shell obstruction

With shell parameter `1024*d`, a monochromatic sequence with coordinate
speed at most `1/(4096*d)` cannot travel for time `2*d/speed`.
-/

section
noncomputable section

namespace NilBohr.QuantitativeBohr

def shellColor {d : ℕ} (x : Fin d → ℝ) : Fin 2 :=
  ⟨(Int.floor (1024 * (d : ℝ) * energy x) % (2 : ℤ)).toNat,
    (Int.toNat_lt_of_ne_zero (by decide : 2 ≠ 0)).mpr
      (Int.emod_lt_of_pos _ (by norm_num))⟩

theorem shellColor_cast {d : ℕ} (x : Fin d → ℝ) :
    ((shellColor x).val : ℤ) = Int.floor (1024 * (d : ℝ) * energy x) % 2 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))

theorem shellColor_add_int {d : ℕ} (x : Fin d → ℝ) (z : Fin d → ℤ) :
    shellColor (fun i => x i + z i) = shellColor x := by
  simp only [shellColor, energy_add_int]

theorem floor_eq_of_close_same_parity (x y : ℝ) (hclose : |x - y| ≤ 1 / 4)
    (hparity : Int.floor x % 2 = Int.floor y % 2) : Int.floor x = Int.floor y := by
  have hx0 := Int.floor_le x
  have hx1 := Int.lt_floor_add_one x
  have hy0 := Int.floor_le y
  have hy1 := Int.lt_floor_add_one y
  have hxy := abs_le.mp hclose
  have hloR : (-2 : ℝ) < (Int.floor x : ℝ) - Int.floor y := by linarith
  have hhiR : (Int.floor x : ℝ) - Int.floor y < 2 := by linarith
  have hlo : (-2 : ℤ) < Int.floor x - Int.floor y := by exact_mod_cast hloR
  have hhi : Int.floor x - Int.floor y < 2 := by exact_mod_cast hhiR
  omega

theorem abs_sub_lt_one_of_floor_eq (x y : ℝ) (h : Int.floor x = Int.floor y) :
    |x - y| < 1 := by
  have hx0 := Int.floor_le x
  have hx1 := Int.lt_floor_add_one x
  have hy0 := Int.floor_le y
  have hy1 := Int.lt_floor_add_one y
  rw [h] at hx0 hx1
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Quantitative shell confinement. A sufficiently fine monochromatic
integer sample cannot span the explicit geometric escape time. -/
theorem monochromatic_line_short {d : ℕ} (hd : 0 < d)
    (x v : Fin d → ℝ) (J : ℕ)
    (hsmall : speed v ≤ 1 / (4096 * d))
    (hmono : ∀ j : ℕ, j ≤ J →
      shellColor (fun i => x i + (j : ℝ) * v i) = shellColor x) :
    (J : ℝ) * speed v < 2 * d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let K : ℝ := 1024 * d
  have hK : 0 < K := by dsimp [K]; positivity
  have hKS : K * speed v ≤ 1 / 4 := by
    have hm := mul_le_mul_of_nonneg_left hsmall hK.le
    have heq : K * (1 / (4096 * d)) = (1 / 4 : ℝ) := by
      dsimp [K]
      field_simp
      ring
    rwa [heq] at hm
  have hstep : ∀ j : ℕ, j < J →
      Int.floor (K * curveEnergy x v (j + 1 : ℕ)) =
        Int.floor (K * curveEnergy x v j) := by
    intro j hj
    apply floor_eq_of_close_same_parity
    · have hL := curveEnergy_lipschitz x v (j : ℝ) ((j + 1 : ℕ) : ℝ)
      have hL' : |curveEnergy x v (j + 1 : ℕ) - curveEnergy x v j| ≤ speed v := by
        simpa using hL
      rw [← mul_sub, abs_mul, abs_of_nonneg hK.le]
      exact (mul_le_mul_of_nonneg_left hL' hK.le).trans hKS
    · have heq := (hmono (j + 1) (by omega)).trans (hmono j (by omega)).symm
      have hc := congrArg (fun c : Fin 2 => (c.val : ℤ)) heq
      simpa only [shellColor_cast, K, curveEnergy] using hc
  have hfloor : ∀ j : ℕ, j ≤ J →
      Int.floor (K * curveEnergy x v j) = Int.floor (K * curveEnergy x v 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      exact (hstep j (by omega)).trans (ih (by omega))
  have hsamples : ∀ j : ℕ, j ≤ J →
      |curveEnergy x v j - curveEnergy x v 0| ≤ 1 / K := by
    intro j hj
    have hb := abs_sub_lt_one_of_floor_eq (K * curveEnergy x v j)
      (K * curveEnergy x v 0) (hfloor j hj)
    rw [← mul_sub, abs_mul, abs_of_nonneg hK.le] at hb
    apply (le_div_iff₀ hK).mpr
    nlinarith
  by_contra! hlength
  have hv : 0 < speed v := by
    have hnonneg := speed_nonneg v
    by_contra! hnonpos
    have hz : speed v = 0 := le_antisymm hnonpos hnonneg
    rw [hz, mul_zero] at hlength
    linarith
  have hT : 2 * d / speed v ≤ (J : ℝ) := (div_le_iff₀ hv).mpr (by nlinarith)
  apply not_confined_curveEnergy hd x v hv (curveEnergy x v 0)
  intro t ht
  let j := Nat.floor t
  have hj : j ≤ J := Nat.floor_le_of_le (ht.2.trans hT)
  have hjt : (j : ℝ) ≤ t := Nat.floor_le ht.1
  have htj : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
  have hdist : |t - (j : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hL : |curveEnergy x v t - curveEnergy x v j| ≤ speed v :=
    (curveEnergy_lipschitz x v j t).trans
      (by nlinarith [speed_nonneg v])
  have hsample := hsamples j hj
  have htriangle : |curveEnergy x v t - curveEnergy x v 0| ≤ speed v + 1 / K := by
    calc
      |curveEnergy x v t - curveEnergy x v 0| =
          |(curveEnergy x v t - curveEnergy x v j) +
            (curveEnergy x v j - curveEnergy x v 0)| := by congr 1; ring
      _ ≤ |curveEnergy x v t - curveEnergy x v j| +
          |curveEnergy x v j - curveEnergy x v 0| := abs_add_le _ _
      _ ≤ speed v + 1 / K := add_le_add hL hsample
  have hnumeric : 1 / (4096 * (d : ℝ)) + 1 / K ≤ 1 / (256 * d) := by
    have heq : 1 / (256 * (d : ℝ)) - (1 / (4096 * d) + 1 / K) =
        (11 / 4096 : ℝ) / d := by dsimp [K]; ring
    have hn : (0 : ℝ) ≤ (11 / 4096 : ℝ) / d := by positivity
    linarith
  exact htriangle.trans ((add_le_add hsmall le_rfl).trans hnumeric)

end NilBohr.QuantitativeBohr
end
end

/-! ## QuantitativeBohrPigeonhole -/

/-!
# The bounded-step simultaneous pigeonhole lemma of Section 2

The `M^d+1` torus points are placed in exactly `M^d` half-open boxes.
There is no extra endpoint bin, so the factorial in the quantitative bound
is precisely `(M^d)!`.
-/

section
noncomputable section

namespace NilBohr.QuantitativeBohr

def fractionalBin (M : ℕ) (hM : 0 < M) (x : ℝ) : Fin M :=
  ⟨Nat.floor ((M : ℝ) * Int.fract x), by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg x))).mpr
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hMR⟩

theorem same_fractionalBin_close (M : ℕ) (hM : 0 < M) (x y : ℝ)
    (h : fractionalBin M hM x = fractionalBin M hM y) :
    |Int.fract x - Int.fract y| < 1 / (M : ℝ) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have heq := congrArg Fin.val h
  change Nat.floor ((M : ℝ) * Int.fract x) = Nat.floor ((M : ℝ) * Int.fract y) at heq
  have hxlo := Nat.floor_le (mul_nonneg hMR.le (Int.fract_nonneg x))
  have hxhi := Nat.lt_floor_add_one ((M : ℝ) * Int.fract x)
  have hylo := Nat.floor_le (mul_nonneg hMR.le (Int.fract_nonneg y))
  have hyhi := Nat.lt_floor_add_one ((M : ℝ) * Int.fract y)
  rw [heq] at hxlo hxhi
  rw [abs_lt]
  constructor
  · have hs : (M : ℝ) * (Int.fract y - Int.fract x) < 1 := by linarith
    have := (lt_div_iff₀ hMR).mpr (show (Int.fract y - Int.fract x) * (M : ℝ) < 1 by nlinarith)
    linarith
  · apply (lt_div_iff₀ hMR).mpr
    nlinarith

/-- Dirichlet's finite box argument, with an explicit positive step bound. -/
theorem bounded_step_simultaneous_approximation (d M : ℕ) (hM : 0 < M)
    (β : Fin d → ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ^ d ∧ ∃ z : Fin d → ℤ,
      ∀ i, |(q : ℝ) * β i - (z i : ℝ)| < 1 / (M : ℝ) := by
  classical
  let f : Fin (M ^ d + 1) → Fin d → Fin M :=
    fun j i => fractionalBin M hM ((j.val : ℝ) * β i)
  have hc : Fintype.card (Fin d → Fin M) < Fintype.card (Fin (M ^ d + 1)) := by
    simp
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hordered : ∃ x y : Fin (M ^ d + 1), x < y ∧ f x = f y := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x, y, hlt, heq⟩
    · exact ⟨y, x, hgt, heq.symm⟩
  obtain ⟨a, b, hab, heq⟩ := hordered
  have habv : a.val < b.val := hab
  refine ⟨b.val - a.val, by omega, by have := b.isLt; omega,
    (fun i => ⌊(b.val : ℝ) * β i⌋ - ⌊(a.val : ℝ) * β i⌋), ?_⟩
  intro i
  have hclose := same_fractionalBin_close M hM ((b.val : ℝ) * β i)
    ((a.val : ℝ) * β i) (congrFun heq.symm i)
  simpa only [Nat.cast_sub habv.le, Int.cast_sub, Int.fract, sub_mul, sub_sub_sub_comm]
    using hclose

theorem bounded_step_simultaneous_approximation_le (d M : ℕ) (hM : 0 < M)
    (β : Fin d → ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ^ d ∧ ∃ z : Fin d → ℤ,
      ∀ i, |(q : ℝ) * β i - (z i : ℝ)| ≤ 1 / (M : ℝ) := by
  obtain ⟨q, hq, hqb, z, hz⟩ := bounded_step_simultaneous_approximation d M hM β
  exact ⟨q, hq, hqb, z, fun i => (hz i).le⟩

end NilBohr.QuantitativeBohr
end
end

/-! ## QuantitativeBohrColoring -/

/-!
# The explicit quantitative Bohr coloring bound

This is the complete shell-coloring argument of Section 2, with a certified
absolute constant. An arithmetic progression indexed by `0 ≤ j ≤ k` has
`k+1` terms; the bound below controls that number, not merely the number of
gaps. The substantive approximation range is `0 < ε ≤ 1/2`.
-/

section
noncomputable section

namespace NilBohr.QuantitativeBohr

/-- Explicit factorial form of the two-color Bohr obstruction. -/
theorem explicit_bohr_shell_blocking (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((k + 1 : ℕ) : ℝ) ≤
        6 * d * (((4096 * d ^ 2) ^ d).factorial : ℝ) / ε ∧
      ∀ α : Fin d → ℝ, ∃ c : ℕ → Fin 2,
        ∀ a y : ℕ, (∀ j : ℕ, j ≤ k → c (a + j * y) = c a) →
          ∀ i, integerDistance (α i * (y : ℝ)) ≤ ε := by
  classical
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let M : ℕ := 4096 * d ^ 2
  let L : ℕ := (M ^ d).factorial
  let H : ℕ := Nat.ceil (4 * (d : ℝ) / ε)
  have hM : 0 < M := by dsimp [M]; positivity
  have hL : 0 < L := Nat.factorial_pos _
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hH : 0 < H := by
    apply Nat.one_le_ceil_iff.mpr
    positivity
  have hHlo : 4 * (d : ℝ) ≤ (H : ℝ) * ε := by
    have h := Nat.le_ceil (4 * (d : ℝ) / ε)
    exact (div_le_iff₀ hε).mp h
  have hHhi : (H : ℝ) * ε ≤ 4 * d + ε := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 4 * (d : ℝ) / ε by positivity)
    have hm := mul_le_mul_of_nonneg_right h.le hε.le
    have heq : (4 * (d : ℝ) / ε + 1) * ε = 4 * d + ε := by
      field_simp
    exact hm.trans_eq heq
  refine ⟨L * H, Nat.mul_pos hL hH, ?_, ?_⟩
  · apply (le_div_iff₀ hε).mpr
    have he1 : ε ≤ 1 := by linarith
    have hLd : (L : ℝ) ≤ (d : ℝ) * L := by nlinarith
    have hsmall : (L : ℝ) * ε + ε ≤ 2 * (d : ℝ) * L := by
      have hm := mul_le_mul_of_nonneg_left he1 hLR.le
      nlinarith
    have hm := mul_le_mul_of_nonneg_left hHhi hLR.le
    change (((L * H + 1 : ℕ) : ℝ) * ε) ≤ 6 * d * (L : ℝ)
    push_cast
    nlinarith
  · intro α
    let c : ℕ → Fin 2 := fun n => shellColor (fun i => α i * (n : ℝ) / L)
    refine ⟨c, ?_⟩
    intro a y hmono i
    let β : Fin d → ℝ := fun i => α i * (y : ℝ) / L
    let x : Fin d → ℝ := fun i => α i * (a : ℝ) / L
    obtain ⟨q, hq, hqM, z, hz⟩ :=
      bounded_step_simultaneous_approximation_le d M hM β
    have hqL : q ∣ L := Nat.dvd_factorial hq hqM
    obtain ⟨u, hu⟩ := hqL
    have huR : (L : ℝ) = (q : ℝ) * u := by exact_mod_cast hu
    let v : Fin d → ℝ := fun i => (q : ℝ) * β i - z i
    let J : ℕ := u * H
    have hqJ : q * J = L * H := by dsimp [J]; rw [hu]; ring
    have hsmall : speed v ≤ 1 / (4096 * (d : ℝ)) := by
      calc
        speed v ≤ ∑ _i : Fin d, 1 / (M : ℝ) := Finset.sum_le_sum fun i _ => hz i
        _ = (d : ℝ) / M := by simp [div_eq_mul_inv]
        _ = 1 / (4096 * (d : ℝ)) := by
          simp only [M, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
          field_simp
    have hsubmono : ∀ j : ℕ, j ≤ J →
        shellColor (fun i => x i + (j : ℝ) * v i) = shellColor x := by
      intro j hj
      have hjk : q * j ≤ L * H := by
        rw [← hqJ]
        exact Nat.mul_le_mul_left q hj
      have hm := hmono (q * j) hjk
      have hfun : (fun i => α i * ((a + (q * j) * y : ℕ) : ℝ) / (L : ℝ)) =
          (fun i => (x i + (j : ℝ) * v i) + (((j : ℤ) * z i : ℤ) : ℝ)) := by
        funext i
        dsimp [x, v, β]
        push_cast
        ring
      change shellColor (fun i => α i * ((a + (q * j) * y : ℕ) : ℝ) / (L : ℝ)) =
        shellColor x at hm
      rw [hfun, shellColor_add_int] at hm
      exact hm
    have hshort := monochromatic_line_short hd x v J hsmall hsubmono
    by_contra! hbad
    have hcoord : α i * (y : ℝ) =
        (u : ℝ) * v i + (((u : ℤ) * z i : ℤ) : ℝ) := by
      dsimp [v, β]
      push_cast
      calc
        α i * (y : ℝ) = (L : ℝ) * (α i * (y : ℝ) / (L : ℝ)) := by
          field_simp
        _ = _ := by rw [huR]; ring
    have hdist : integerDistance (α i * (y : ℝ)) ≤ (u : ℝ) * speed v := by
      rw [hcoord, integerDistance_add_int]
      calc
        integerDistance ((u : ℝ) * v i) ≤ |(u : ℝ) * v i| := integerDistance_le_abs _
        _ = (u : ℝ) * |v i| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg u)]
        _ ≤ (u : ℝ) * speed v :=
          mul_le_mul_of_nonneg_left (abs_le_speed v i) (Nat.cast_nonneg u)
    have hlarge : 4 * (d : ℝ) ≤ (J : ℝ) * speed v := by
      have hm := mul_le_mul_of_nonneg_left (hbad.le.trans hdist) (Nat.cast_nonneg H)
      have heq : (H : ℝ) * ((u : ℝ) * speed v) = (J : ℝ) * speed v := by
        dsimp [J]
        push_cast
        ring
      rw [heq] at hm
      exact hHlo.trans (by nlinarith)
    linarith

/-- Section 2's stated exponential shape, with the explicit absolute
constant `134217728`. The bound controls the number of terms. -/
theorem exponential_bohr_shell_blocking (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((k + 1 : ℕ) : ℝ) ≤ Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) / ε ∧
      ∀ α : Fin d → ℝ, ∃ c : ℕ → Fin 2,
        ∀ a y : ℕ, (∀ j : ℕ, j ≤ k → c (a + j * y) = c a) →
          ∀ i, integerDistance (α i * (y : ℝ)) ≤ ε := by
  obtain ⟨k, hk, hbound, hcolor⟩ := explicit_bohr_shell_blocking d hd ε hε hεhalf
  exact ⟨k, hk, hbound.trans
    (BohrNumericalBound.factorial_exponential_bound_div d hd ε hε), hcolor⟩

/-- A fixed doubling of the absolute constant absorbs halving the target
radius, while retaining the exact dimensional shape. -/
theorem doubled_exponential_bound (d : ℕ) (hd : 0 < d) :
    2 * Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) ≤
      Real.exp ((268435456 * (d : ℝ) ^ 2) ^ d) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let A : ℝ := (134217728 * (d : ℝ) ^ 2) ^ d
  have hbase : (1 : ℝ) ≤ 134217728 * (d : ℝ) ^ 2 := by nlinarith
  have hA1 : 1 ≤ A := one_le_pow₀ hbase
  have hexp : 2 ≤ Real.exp A := by
    have h := Real.add_one_le_exp A
    linarith
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ d := le_self_pow₀ (by norm_num) (by omega)
  have hdouble : 2 * A ≤ (268435456 * (d : ℝ) ^ 2) ^ d := by
    calc
      2 * A ≤ (2 : ℝ) ^ d * A := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = (268435456 * (d : ℝ) ^ 2) ^ d := by
        dsimp [A]
        rw [← mul_pow]
        congr 1
        ring
  calc
    2 * Real.exp A ≤ Real.exp A * Real.exp A :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos A).le
    _ = Real.exp (A + A) := (Real.exp_add A A).symm
    _ ≤ Real.exp ((268435456 * (d : ℝ) ^ 2) ^ d) :=
      Real.exp_le_exp.mpr (by linarith)

/-- The open-neighborhood form of Section 2. The length is uniform before
the frequency vector is supplied, and every monochromatic progression has
its difference in the open Bohr neighborhood of radius `ε`. -/
theorem exponential_bohr_shell_blocking_open (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((k + 1 : ℕ) : ℝ) ≤ Real.exp ((268435456 * (d : ℝ) ^ 2) ^ d) / ε ∧
      ∀ α : Fin d → ℝ, ∃ c : ℕ → Fin 2,
        ∀ a y : ℕ, (∀ j : ℕ, j ≤ k → c (a + j * y) = c a) →
          ∀ i, integerDistance (α i * (y : ℝ)) < ε := by
  obtain ⟨k, hk, hb, hc⟩ := exponential_bohr_shell_blocking d hd (ε / 2)
    (by positivity) (by linarith)
  refine ⟨k, hk, hb.trans ?_, ?_⟩
  · calc
      Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d) / (ε / 2) =
          (2 * Real.exp ((134217728 * (d : ℝ) ^ 2) ^ d)) / ε := by ring
      _ ≤ Real.exp ((268435456 * (d : ℝ) ^ 2) ^ d) / ε :=
        div_le_div_of_nonneg_right (doubled_exponential_bound d hd) hε.le
  · intro α
    obtain ⟨c, hc⟩ := hc α
    refine ⟨c, ?_⟩
    intro a y hmono i
    have hi := hc a y hmono i
    linarith

/-- An endpoint-safe formulation for every positive radius. The harmless
`max 2` records the minimum permitted progression length when `ε` is large. -/
theorem exponential_bohr_shell_blocking_all_radii (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((k + 1 : ℕ) : ℝ) ≤
        max 2 (Real.exp ((268435456 * (d : ℝ) ^ 2) ^ d) / ε) ∧
      ∀ α : Fin d → ℝ, ∃ c : ℕ → Fin 2,
        ∀ a y : ℕ, (∀ j : ℕ, j ≤ k → c (a + j * y) = c a) →
          ∀ i, integerDistance (α i * (y : ℝ)) < ε := by
  by_cases hsmall : ε ≤ 1 / 2
  · obtain ⟨k, hk, hb, hc⟩ := exponential_bohr_shell_blocking_open d hd ε hε hsmall
    exact ⟨k, hk, hb.trans (le_max_right _ _), hc⟩
  · refine ⟨1, le_rfl, ?_, ?_⟩
    · norm_num only [Nat.cast_add, Nat.cast_one]
      exact le_max_left _ _
    · intro α
      refine ⟨fun _ => 0, ?_⟩
      intro a y hmono i
      exact (integerDistance_le_half _).trans_lt (lt_of_not_ge hsmall)

end NilBohr.QuantitativeBohr
end
end

/-! ## RichterDensity -/

/-!
# Richter's multiplicative logarithmic density

The definition is equation (1.3) of Richter, arXiv:2507.00515v2:
take the supremum over increasing common-convergence subsequences of
logarithmic averages, followed by `liminf_a sup_b` of the limit at `a*b`.
Positive multipliers use `ℕ+`; the sample length at index `N` is `N+1`.
-/

section
noncomputable section

namespace NilBohr.RichterDensity

open Filter GeneralDensity
open scoped BigOperators Topology

def logarithmicNormalizer (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), 1 / (n + 1 : ℝ)

def logarithmicAverage (A : Set ℕ) (m : ℕ+) (N : ℕ) : ℝ := by
  classical
  exact (∑ n ∈ Finset.range (N + 1),
    if (m : ℕ) * (n + 1) ∈ A then 1 / (n + 1 : ℝ) else 0) /
      logarithmicNormalizer N

theorem logarithmicNormalizer_pos (N : ℕ) : 0 < logarithmicNormalizer N := by
  have h := Finset.single_le_sum
    (s := Finset.range (N + 1)) (f := fun n : ℕ => 1 / (n + 1 : ℝ))
    (fun n hn => by positivity) (show 0 ∈ Finset.range (N + 1) by simp)
  norm_num at h
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by simpa [logarithmicNormalizer] using h)

theorem logarithmicAverage_nonneg (A : Set ℕ) (m : ℕ+) (N : ℕ) :
    0 ≤ logarithmicAverage A m N := by
  unfold logarithmicAverage
  apply div_nonneg _ (logarithmicNormalizer_pos N).le
  apply Finset.sum_nonneg
  intro n hn
  split_ifs <;> positivity

theorem logarithmicAverage_le_one (A : Set ℕ) (m : ℕ+) (N : ℕ) :
    logarithmicAverage A m N ≤ 1 := by
  unfold logarithmicAverage
  apply (div_le_iff₀ (logarithmicNormalizer_pos N)).mpr
  rw [one_mul]
  apply Finset.sum_le_sum
  intro n hn
  split_ifs
  · exact le_rfl
  · positivity

@[simp] theorem logarithmicAverage_empty (m : ℕ+) (N : ℕ) :
    logarithmicAverage ∅ m N = 0 := by simp [logarithmicAverage]

@[simp] theorem logarithmicAverage_univ (m : ℕ+) (N : ℕ) :
    logarithmicAverage Set.univ m N = 1 := by
  unfold logarithmicAverage
  simp only [Set.mem_univ, ite_true]
  change logarithmicNormalizer N / logarithmicNormalizer N = 1
  exact div_self (logarithmicNormalizer_pos N).ne'

theorem logarithmicAverage_complement_sum {r : ℕ} (c : ℕ → Fin r)
    (m : ℕ+) (N : ℕ) :
    ∑ e : Fin r, logarithmicAverage {n | c n ≠ e} m N = (r : ℝ) - 1 := by
  classical
  have hpoint : ∀ n : ℕ,
      (∑ e : Fin r, if c ((m : ℕ) * (n + 1)) ≠ e then 1 / (n + 1 : ℝ) else 0) =
        ((r : ℝ) - 1) * (1 / (n + 1 : ℝ)) := by
    intro n
    have hsplit :
        (∑ e : Fin r, if c ((m : ℕ) * (n + 1)) ≠ e then 1 / (n + 1 : ℝ) else 0) +
        (∑ e : Fin r, if c ((m : ℕ) * (n + 1)) = e then 1 / (n + 1 : ℝ) else 0) =
        ∑ _e : Fin r, 1 / (n + 1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e he
      split_ifs <;> simp_all
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
    linarith
  unfold logarithmicAverage
  rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [Set.mem_ofPred_eq]
  have hsum : (∑ n ∈ Finset.range (N + 1),
      ∑ e : Fin r, if c ((m : ℕ) * (n + 1)) ≠ e then 1 / (n + 1 : ℝ) else 0) =
      ∑ n ∈ Finset.range (N + 1), ((r : ℝ) - 1) * (1 / (n + 1 : ℝ)) :=
    Finset.sum_congr rfl (fun n _ => hpoint n)
  calc
    _ = (∑ n ∈ Finset.range (N + 1), ((r : ℝ) - 1) * (1 / (n + 1 : ℝ))) /
        logarithmicNormalizer N := by
      congr 1
      convert hsum using 1
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro e he
      split_ifs <;> rfl
    _ = (((r : ℝ) - 1) * logarithmicNormalizer N) / logarithmicNormalizer N := by
      rw [← Finset.mul_sum]
      rfl
    _ = _ := mul_div_cancel_right₀ _ (logarithmicNormalizer_pos N).ne'

/-- A common-convergence subsequence for every positive multiplicative dilate. -/
structure LogarithmicProfile (A : Set ℕ) where
  sequence : ℕ → ℕ
  increasing : StrictMono sequence
  value : ℕ+ → ℝ
  nonneg : ∀ m, 0 ≤ value m
  le_one : ∀ m, value m ≤ 1
  converges : ∀ m, Tendsto (fun N => logarithmicAverage A m (sequence N))
    atTop (𝓝 (value m))

/-- The range fields impose no additional restriction on the subsequences
in Richter's definition: they follow from convergence itself. -/
def LogarithmicProfile.of_converges {A : Set ℕ} (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (L : ℕ+ → ℝ)
    (hconv : ∀ m, Tendsto (fun N => logarithmicAverage A m (φ N)) atTop (𝓝 (L m))) :
    LogarithmicProfile A where
  sequence := φ
  increasing := hφ
  value := L
  nonneg m := ge_of_tendsto (hconv m)
    (Filter.Eventually.of_forall (fun N => logarithmicAverage_nonneg A m (φ N)))
  le_one m := le_of_tendsto (hconv m)
    (Filter.Eventually.of_forall (fun N => logarithmicAverage_le_one A m (φ N)))
  converges := hconv

/-- The class of subsequences in the density definition is nonempty for
every set: compactness handles all positive multipliers simultaneously. -/
theorem exists_logarithmicProfile (A : Set ℕ) : Nonempty (LogarithmicProfile A) := by
  let x : ℕ → (ℕ+ → ℝ) := fun N m => logarithmicAverage A m N
  have hcompact : IsCompact {f : ℕ+ → ℝ | ∀ m, f m ∈ Set.Icc 0 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hx : ∀ N, x N ∈ {f : ℕ+ → ℝ | ∀ m, f m ∈ Set.Icc 0 1} := by
    intro N m
    exact ⟨logarithmicAverage_nonneg _ _ _, logarithmicAverage_le_one _ _ _⟩
  obtain ⟨L, hL, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hx
  exact ⟨⟨φ, hφ, L, fun m => (hL m).1, fun m => (hL m).2,
    fun m => (tendsto_pi_nhds.mp hconv) m⟩⟩

def multiplesSup {A : Set ℕ} (p : LogarithmicProfile A) (a : ℕ+) : ℝ :=
  ⨆ b : ℕ+, p.value (a * b)

theorem multiplesSup_nonneg {A : Set ℕ} (p : LogarithmicProfile A) (a : ℕ+) :
    0 ≤ multiplesSup p a := by
  apply (p.nonneg (a * 1)).trans
  exact le_ciSup (f := fun b : ℕ+ => p.value (a * b))
    (⟨1, fun _ ⟨b, hb⟩ => hb ▸ p.le_one (a * b)⟩) 1

theorem multiplesSup_le_one {A : Set ℕ} (p : LogarithmicProfile A) (a : ℕ+) :
    multiplesSup p a ≤ 1 := ciSup_le (fun b => p.le_one (a * b))

def profileDensity {A : Set ℕ} (p : LogarithmicProfile A) : ℝ :=
  Filter.liminf (multiplesSup p) Filter.atTop

theorem profileDensity_nonneg {A : Set ℕ} (p : LogarithmicProfile A) :
    0 ≤ profileDensity p :=
  Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop (multiplesSup_le_one p))
    (Filter.Eventually.of_forall (multiplesSup_nonneg p))

theorem profileDensity_le_one {A : Set ℕ} (p : LogarithmicProfile A) :
    profileDensity p ≤ 1 := by
  have hb : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (multiplesSup p) :=
    Filter.isBoundedUnder_of ⟨0, multiplesSup_nonneg p⟩
  apply Filter.liminf_le_of_frequently_le
  · exact Filter.Eventually.frequently (Filter.Eventually.of_forall (multiplesSup_le_one p))
  · exact hb

/-- Richter's density, with all convergence requirements explicitly present. -/
def density (A : Set ℕ) : ℝ := ⨆ p : LogarithmicProfile A, profileDensity p

theorem profileDensity_le_density {A : Set ℕ} (p : LogarithmicProfile A) :
    profileDensity p ≤ density A :=
  le_ciSup ⟨1, fun _ ⟨q, hq⟩ => hq ▸ profileDensity_le_one q⟩ p

theorem density_nonneg (A : Set ℕ) : 0 ≤ density A := by
  obtain ⟨p⟩ := exists_logarithmicProfile A
  exact (profileDensity_nonneg p).trans (profileDensity_le_density p)

theorem density_le_one (A : Set ℕ) : density A ≤ 1 := by
  let : Nonempty (LogarithmicProfile A) := exists_logarithmicProfile A
  exact ciSup_le (fun p => profileDensity_le_one p)

@[simp] theorem density_empty : density ∅ = 0 := by
  apply le_antisymm _ (density_nonneg ∅)
  let : Nonempty (LogarithmicProfile ∅) := exists_logarithmicProfile ∅
  apply ciSup_le
  intro p
  have hv : ∀ m, p.value m = 0 := by
    intro m
    have hc := p.converges m
    simp only [logarithmicAverage_empty] at hc
    exact tendsto_nhds_unique hc tendsto_const_nhds
  have hm : multiplesSup p = fun _ => (0 : ℝ) := by
    funext a
    simp [multiplesSup, hv]
  simp [profileDensity, hm]

@[simp] theorem density_univ : density Set.univ = 1 := by
  apply le_antisymm (density_le_one _)
  obtain ⟨p⟩ := exists_logarithmicProfile Set.univ
  have hv : ∀ m, p.value m = 1 := by
    intro m
    have hc := p.converges m
    simp only [logarithmicAverage_univ] at hc
    exact tendsto_nhds_unique hc tendsto_const_nhds
  have hm : multiplesSup p = fun _ => (1 : ℝ) := by
    funext a
    simp [multiplesSup, hv]
  have hp : profileDensity p = 1 := by simp [profileDensity, hm]
  exact hp ▸ profileDensity_le_density p

/-- Compactness supplies one subsequence on which all dilates of every
color complement converge at once. No existence of these limits is assumed. -/
theorem common_logarithmic_limits {r : ℕ} (c : ℕ → Fin r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : ℕ+ → Fin r → ℝ,
      (∀ m e, 0 ≤ L m e ∧ L m e ≤ 1) ∧
      (∀ m e, Tendsto (fun N => logarithmicAverage {n | c n ≠ e} m (φ N))
        atTop (𝓝 (L m e))) ∧
      ∀ m, ∑ e : Fin r, L m e = (r : ℝ) - 1 := by
  let x : ℕ → (ℕ+ × Fin r → ℝ) := fun N me =>
    logarithmicAverage {n | c n ≠ me.2} me.1 N
  have hcompact : IsCompact {f : ℕ+ × Fin r → ℝ | ∀ me, f me ∈ Set.Icc 0 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hx : ∀ N, x N ∈ {f : ℕ+ × Fin r → ℝ | ∀ me, f me ∈ Set.Icc 0 1} := by
    intro N me
    exact ⟨logarithmicAverage_nonneg _ _ _, logarithmicAverage_le_one _ _ _⟩
  obtain ⟨L, hL, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hx
  have hcoordinate : ∀ m e,
      Tendsto (fun N => logarithmicAverage {n | c n ≠ e} m (φ N))
        atTop (𝓝 (L (m, e))) := by
    intro m e
    exact (tendsto_pi_nhds.mp hconv) (m, e)
  refine ⟨φ, hφ, fun m e => L (m, e), (fun m e => hL (m, e)), hcoordinate, ?_⟩
  intro m
  have hsum : Tendsto
      (fun N => ∑ e : Fin r, logarithmicAverage {n | c n ≠ e} m (φ N)) atTop
      (𝓝 (∑ e : Fin r, L (m, e))) := by
    have aux : ∀ s : Finset (Fin r), Tendsto
        (fun N => ∑ e ∈ s, logarithmicAverage {n | c n ≠ e} m (φ N)) atTop
        (𝓝 (∑ e ∈ s, L (m, e))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert e s he ih =>
        simpa only [Finset.sum_insert he] using (hcoordinate m e).add ih
    exact aux Finset.univ
  have hconst : Tendsto (fun _N : ℕ => (r : ℝ) - 1) atTop
      (𝓝 (∑ e : Fin r, L (m, e))) := by
    simpa only [logarithmicAverage_complement_sum] using hsum
  exact tendsto_nhds_unique hconst tendsto_const_nhds

/-- Factorials force one fixed color to be large on a multiple of every
positive integer. This is the quantifier step needed before the liminf. -/
theorem exists_color_large_on_multiples {r : ℕ} (hr : 0 < r)
    (L : ℕ+ → Fin r → ℝ)
    (hsum : ∀ m, ∑ e : Fin r, L m e = (r : ℝ) - 1) :
    ∃ e : Fin r, ∀ a : ℕ+, ∃ b : ℕ+,
      1 - 1 / (r : ℝ) ≤ L (a * b) e := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have havg : ∀ m, ∃ e : Fin r, 1 - 1 / (r : ℝ) ≤ L m e := by
    intro m
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty
      (s := Finset.univ) (f := L m) (g := fun _ : Fin r => 1 - 1 / (r : ℝ))
      (show (Finset.univ : Finset (Fin r)).Nonempty from ⟨⟨0, hr⟩, Finset.mem_univ _⟩)
      (fun e _ => h e)
    rw [hsum] at hlt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have heq : (r : ℝ) * (1 - 1 / (r : ℝ)) = (r : ℝ) - 1 := by
      field_simp
    linarith
  let fact : ℕ → ℕ+ := fun n => ⟨(n + 1).factorial, Nat.factorial_pos _⟩
  have hfreq : ∃ᶠ n in Filter.atTop, ∃ e : Fin r,
      1 - 1 / (r : ℝ) ≤ L (fact n) e :=
    Filter.Eventually.frequently (Filter.Eventually.of_forall (fun n => havg (fact n)))
  obtain ⟨e, he⟩ := Filter.frequently_exists.mp hfreq
  refine ⟨e, ?_⟩
  intro a
  obtain ⟨n, hn, hne⟩ := Filter.frequently_atTop.mp he (a : ℕ)
  obtain ⟨b, hb⟩ := Nat.dvd_factorial a.pos (show (a : ℕ) ≤ n + 1 by omega)
  have hbpos : 0 < b := by
    by_contra! hz
    have : b = 0 := by omega
    simp [this] at hb
    exact (Nat.factorial_pos (n + 1)).ne' hb
  let b' : ℕ+ := ⟨b, hbpos⟩
  refine ⟨b', ?_⟩
  have hab : a * b' = fact n := by
    apply Subtype.ext
    exact hb.symm
  simpa only [hab] using hne

/-- Richter's actual density satisfies the complement property from the
introduction. In particular this is not a conditional density wrapper. -/
theorem complementDensityProperty : ComplementDensityProperty density := by
  intro r hr c
  obtain ⟨φ, hφ, L, hL, hconv, hsum⟩ := common_logarithmic_limits c
  obtain ⟨e, he⟩ := exists_color_large_on_multiples (by omega : 0 < r) L hsum
  let p : LogarithmicProfile {n | c n ≠ e} :=
    ⟨φ, hφ, fun m => L m e, fun m => (hL m e).1,
      fun m => (hL m e).2, fun m => hconv m e⟩
  have hlower : ∀ a : ℕ+, 1 - 1 / (r : ℝ) ≤ multiplesSup p a := by
    intro a
    obtain ⟨b, hb⟩ := he a
    exact hb.trans (le_ciSup (f := fun b : ℕ+ => p.value (a * b))
      ⟨1, fun _ ⟨q, hq⟩ => hq ▸ p.le_one (a * q)⟩ b)
  have hprofile : 1 - 1 / (r : ℝ) ≤ profileDensity p :=
    Filter.le_liminf_of_le
      (Filter.isCoboundedUnder_ge_of_le Filter.atTop (multiplesSup_le_one p))
      (Filter.Eventually.of_forall hlower)
  exact ⟨e, hprofile.trans (profileDensity_le_density p)⟩

/-- The fixed-positive-Richter-density largeness implication in the
introductory density remark. -/
theorem densityLargeFor_richter_nilBohrRecurrent
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor density S δ) : NilBohrRecurrent S :=
  densityLargeFor_nilBohrRecurrent density complementDensityProperty hδpos hδone hS

end NilBohr.RichterDensity
end
end

/-! ## SharpMatrixApproximation -/

/-!
# The displayed weight-dependent estimate of Proposition 3.7

Using the entire integer interval after bounded-step extraction retains the
factor `2 L` in the coefficient bound. The common clearing factor can be
chosen as `D! * W!`; no minimality of that factor is needed.
-/

section
noncomputable section

namespace NilBohr.SharpMatrixApproximation

open Polynomial Matrix WeightedMatrices PolynomialRounding
open ActualSizeColoring BoundedStepRounding SizeFunction UniformMatrixApproximation

variable {n : ℕ}

/-- The natural-number endpoint is the real floor used in the paper. -/
theorem full_interval_eq_floor (k b q : ℕ) (hb : b + 1 ≤ k) :
    (k - 1 - b) / q = Nat.floor (((k : ℝ) - 1 - b) / q) := by
  have hk : 1 ≤ k := by omega
  have hb' : b ≤ k - 1 := by omega
  have hcast : ((k - 1 - b : ℕ) : ℝ) = (k : ℝ) - 1 - b := by
    rw [Nat.cast_sub hb', Nat.cast_sub hk, Nat.cast_one]
  rw [← hcast, Nat.floor_div_eq_div]

/-- The maximal integer rescaled interval remains inside the original
progression and loses at most half its length after multiplication by its step. -/
theorem full_interval_bounds (W k b q : ℕ) (hk : 4 * W + 2 ≤ k)
    (hb : b < W) (hq : 0 < q) (hqW : q < W) :
    let J := (k - 1 - b) / q
    0 < J ∧ k ≤ 2 * (q * J) ∧ ∀ j : ℕ, j ≤ J → b + q * j < k := by
  dsimp
  have hsub : k - 1 - b + b + 1 = k := by omega
  have hrem := Nat.mod_lt (k - 1 - b) hq
  have hdivision := Nat.mod_add_div (k - 1 - b) q
  have hlength : k ≤ 2 * (q * ((k - 1 - b) / q)) := by omega
  have hpos : 0 < (k - 1 - b) / q := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp only [hz, Nat.mul_zero] at hlength
    omega
  refine ⟨hpos, hlength, ?_⟩
  intro j hj
  have hmul := Nat.mul_le_mul_left q hj
  omega

/-- The endpoint and step inequalities give exactly the ratio `2L/k`. -/
theorem sharp_dilated_decay (k J q z L w : ℕ) (hk : 0 < k) (hJ : 0 < J)
    (hlength : k ≤ 2 * (q * J)) (hzq : z * q = L)
    (x B : ℝ) (hB : 0 ≤ B) (hx : |x| ≤ B / (J : ℝ) ^ w) :
    |(z : ℝ) ^ w * x| ≤ B * (2 * L) ^ w / (k : ℝ) ^ w := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hlengthR : (k : ℝ) ≤ 2 * ((q : ℝ) * J) := by exact_mod_cast hlength
  have hzqR : (z : ℝ) * q = L := by exact_mod_cast hzq
  have hratio : (z : ℝ) / J ≤ (2 * L) / (k : ℝ) := by
    apply (div_le_div_iff₀ hJR hkR).mpr
    have hmul := mul_le_mul_of_nonneg_left hlengthR (Nat.cast_nonneg (α := ℝ) z)
    calc
      (z : ℝ) * k ≤ z * (2 * ((q : ℝ) * J)) := hmul
      _ = 2 * (z * q) * J := by ring
      _ = (2 * L) * J := by rw [hzqR]
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg z) w)]
  calc
    (z : ℝ) ^ w * |x| ≤ (z : ℝ) ^ w * (B / (J : ℝ) ^ w) :=
      mul_le_mul_of_nonneg_left hx (pow_nonneg (Nat.cast_nonneg z) w)
    _ = B * ((z : ℝ) / J) ^ w := by rw [div_pow]; ring
    _ ≤ B * ((2 * L) / (k : ℝ)) ^ w :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg z) hJR.le) hratio w) hB
    _ = B * (2 * L) ^ w / (k : ℝ) ^ w := by rw [div_pow]; ring

/-- Proposition 3.7 with the explicit bound `(3/4) b_w (2L)^w/k^w`.
The parameters `L`, shell width, and threshold are chosen before the weight
pattern and every polynomial coefficient. The matrix correction is integral
and unitriangular. -/
theorem sharp_uniform_matrix_approximation (D r : ℕ) (hr : 1 ≤ r) :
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
              (2 * L) ^ (a j - a i) / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨h, hh, M, hM, hcoeff⟩ :=
    actual_size_polynomial_matrix_coefficient_bound (n := n) D r hr
  obtain ⟨W, hW, hround⟩ := bounded_step_polynomial_rounding (n := n) D M hM
  let L := D.factorial * W.factorial
  refine ⟨L, by dsimp [L]; positivity, h, hh, 4 * W + 2, by omega, ?_⟩
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨b, q, hb, hq, hqW, _, C, Q, hC, hQ, hdC, hdQ, hiC, hprod,
      hsamples, hsize, _⟩ := hround a ha.monotone hD A hA hdA
  let J := (k - 1 - b) / q
  obtain ⟨hJ, hlength, hindex⟩ := full_interval_bounds W k b q hk hb hq hqW
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hQdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D := by
    intro i j hij
    exact (hdQ i j).trans (hD i j hij)
  have homitQ : ∀ j : ℕ, j ≤ Nat.floor (J : ℝ) →
      Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c := by
    intro j hj
    have hjJ : j ≤ J := by simpa using hj
    have heq : size (evalMat Q (j : ℝ)) = size (evalMat A ((b + q * j : ℕ) : ℝ)) := by
      simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hsize (j : ℤ)
    rw [heq]
    exact homit (b + q * j) (hindex j hjJ)
  have hbound : ∀ i j, i < j → |extract a Q i j| ≤
      ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
        ((a j - a i).factorial : ℝ)) * (3 / 4) / (J : ℝ) ^ (a j - a i) := by
    intro i j hij
    exact hcoeff Q hQ hQdeg J hJR hsamples c hc homitQ i j hij (a j - a i)
      (Nat.sub_pos_of_lt (ha hij)) (hdQ i j)
  obtain ⟨z, hzdiv, hzq, _⟩ := common_clearing_factor D W q hq hqW
  have hzqR : (z : ℝ) * (q : ℝ) = (L : ℝ) := by exact_mod_cast hzq
  have hDall : ∀ i j, a j - a i ≤ D := by
    intro i j
    by_cases hij : i < j
    · exact hD i j hij
    · have hji := ha.monotone (le_of_not_gt hij)
      omega
  let γ := dilate a (z : ℝ) (extract a C)
  let E := dilate a (z : ℝ) (extract a Q)
  refine ⟨γ, E,
    LeadingCoefficientControl.unitUpper_dilate a _ _
      (LeadingCoefficientControl.unitUpper_extract a C hC),
    LeadingCoefficientControl.dilate_extract_integral a C hdC hiC D z hDall hzdiv,
    LeadingCoefficientControl.unitUpper_dilate a _ _
      (LeadingCoefficientControl.unitUpper_extract a Q hQ), ?_, ?_⟩
  · have heq := LeadingCoefficientControl.extracted_factorization a ha.monotone
      A C Q hA.1 hC.1 hdA hdC (b : ℝ) (q : ℝ) (z : ℝ)
      (by exact_mod_cast (Nat.ne_of_gt hq)) hprod
    simpa only [hzqR] using heq
  · intro i j hij
    exact sharp_dilated_decay k J q z L (a j - a i) (by omega) hJ hlength hzq
      (extract a Q i j)
      (((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
        ((a j - a i).factorial : ℝ)) * (3 / 4)) (by positivity) (hbound i j hij)

end NilBohr.SharpMatrixApproximation
end
end

/-! ## TopologicalReturnTimes -/

/-!
# The topological deduction after Theorem 4.1

This file proves the short argument following the external return-neighborhood
theorem. The local special-polynomial neighborhood property is an explicit
hypothesis, not an axiom and not a proved fact about nilmanifolds here.
No continuity or nilpotence assumption is needed for the deduction itself.
-/

section

namespace NilBohr.TopologicalReturnTimes

variable {X : Type*} [TopologicalSpace X]

/-- Positive return times of a point under iteration of a map. -/
def returnTimes (T : X → X) (x : X) (U : Set X) : Set ℕ :=
  {n | 0 < n ∧ (T^[n]) x ∈ U}

/-- The local conclusion supplied by the Theorem 4.1 in the paper.
It remains an explicit hypothesis for the generic topological deduction. -/
def HasSpecialReturnNeighborhoods (T : X → X) (x : X) : Prop :=
  ∀ V : Set X, IsOpen V → x ∈ V →
    ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP,
      ∃ ρ : ℝ, 0 < ρ ∧ specialNeighborhood P ρ ⊆ returnTimes T x V

/-- If returns to neighborhoods of `x` contain special-polynomial
neighborhoods, nil-Bohr recurrent return times to `U` force `x` into its
closure. The external neighborhood characterization is a visible hypothesis. -/
theorem mem_closure_of_nilBohrRecurrent_returnTimes
    (T : X → X) (x : X) (hreturn : HasSpecialReturnNeighborhoods T x)
    (U : Set X) (hrec : NilBohrRecurrent (returnTimes T x U)) :
    x ∈ closure U := by
  by_contra hx
  obtain ⟨m, hm, P, ρ, hρ, hsub⟩ :=
    hreturn (closure U)ᶜ isClosed_closure.isOpen_compl hx
  obtain ⟨d, hd, hdU, happrox⟩ := hrec m hm P ρ hρ
  have hdV : d ∈ returnTimes T x (closure U)ᶜ := hsub ⟨hd, happrox⟩
  exact hdV.2 (subset_closure hdU.2)

/-- The deduction after Theorem 4.1: away from the closure of the target,
the positive return-time set cannot be 2-large. This does not claim to prove
the external nilmanifold return-neighborhood characterization. -/
theorem not_twoLarge_returnTimes_of_not_mem_closure
    (T : X → X) (x : X) (hreturn : HasSpecialReturnNeighborhoods T x)
    (U : Set X) (hx : x ∉ closure U) :
    ¬ TwoLarge (returnTimes T x U) := by
  intro hlarge
  exact hx (mem_closure_of_nilBohrRecurrent_returnTimes T x hreturn U
    (Theorems.twoLarge_nilBohrRecurrent hlarge))

end NilBohr.TopologicalReturnTimes
end

/-! ## WeightedInverse -/

/-!
# Inversion in the weighted polynomial class (Lemma 3.1)

The inverse is the finite geometric series in `1-A`. Strict upper triangularity
proves its termination; every summand obeys the original weighted degree bound.
Thus the inverse is polynomial, not merely a matrix of rational functions.
-/

section
noncomputable section

namespace NilBohr.WeightedInverse

open Polynomial Matrix WeightedMatrices PolynomialRounding
open scoped BigOperators

variable {n : ℕ}

theorem strict_upper_pow_vanishes {R : Type*} [Semiring R]
    (N : Matrix (Fin n) (Fin n) R) (hN : ∀ i j, j ≤ i → N i j = 0)
    (k : ℕ) : ∀ i j, j.val < i.val + k → (N ^ k) i j = 0 := by
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := by intro heq; subst j; omega
    simp [hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l hl
    by_cases hli : l.val < i.val + k
    · rw [ih i l hli, zero_mul]
    · have hjl : j ≤ l := by change j.val ≤ l.val; omega
      rw [hN l j hjl, mul_zero]

theorem strict_upper_pow_dimension_eq_zero {R : Type*} [Semiring R]
    (N : Matrix (Fin n) (Fin n) R) (hN : ∀ i j, j ≤ i → N i j = 0) :
    N ^ n = 0 := by
  ext i j
  exact strict_upper_pow_vanishes N hN n i j (by have := j.isLt; omega)

theorem upper_pow {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : Upper A) (k : ℕ) : Upper (A ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (unitUpper_one (R := R) (n := n)).1
  | succ k ih =>
    rw [pow_succ]
    exact upper_mul _ _ ih hA

theorem degreeBound_pow (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : Upper A) (hdA : DegreeBound a A)
    (k : ℕ) : DegreeBound a (A ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using degreeBound_one a
  | succ k ih =>
    rw [pow_succ]
    exact degreeBound_mul a ha _ _ (upper_pow A hA k) hA ih hdA

def inverseSeries {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R := ∑ k ∈ Finset.range n, (1 - A) ^ k

theorem one_sub_strictUpper {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    ∀ i j, j ≤ i → (1 - A) i j = 0 := by
  intro i j hji
  rcases lt_or_eq_of_le hji with hlt | rfl
  · simp [hA.1 i j hlt, ne_of_gt hlt]
  · simp [hA.2 j]

theorem inverseSeries_mul {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    inverseSeries A * A = 1 := by
  have hz := strict_upper_pow_dimension_eq_zero (1 - A) (one_sub_strictUpper A hA)
  have hg := geom_sum_mul_neg (1 - A) n
  simpa only [inverseSeries, sub_sub_cancel, hz, sub_zero] using hg

theorem mul_inverseSeries {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    A * inverseSeries A = 1 := by
  have hz := strict_upper_pow_dimension_eq_zero (1 - A) (one_sub_strictUpper A hA)
  have hg := mul_neg_geom_sum (1 - A) n
  simpa only [inverseSeries, sub_sub_cancel, hz, sub_zero] using hg

theorem inverseSeries_unitUpper {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) : UnitUpper (inverseSeries A) := by
  have hN := one_sub_strictUpper A hA
  constructor
  · intro i j hji
    simp only [inverseSeries, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    exact strict_upper_pow_vanishes _ hN k i j (by change j.val < i.val at hji; omega)
  · intro i
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    simp only [inverseSeries, Matrix.sum_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      exact strict_upper_pow_vanishes _ hN k i i (by omega)
    · simp [Finset.mem_range, hn]

theorem inverseSeries_degreeBound (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    DegreeBound a (inverseSeries A) := by
  have hN : Upper (1 - A) := fun i j hij => one_sub_strictUpper A hA i j hij.le
  have hdN : DegreeBound a (1 - A) := by
    intro i j
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (degreeBound_one a i j) (hdA i j))
  intro i j
  simp only [inverseSeries, Matrix.sum_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact degreeBound_pow a ha (1 - A) hN hdN k i j

/-- Full inverse closure in Lemma 3.1, with both inverse identities. -/
theorem polynomial_inverse_closed (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ DegreeBound a C ∧ A * C = 1 ∧ C * A = 1 :=
  ⟨inverseSeries A, inverseSeries_unitUpper A hA, inverseSeries_degreeBound a ha A hA hdA,
    mul_inverseSeries A hA, inverseSeries_mul A hA⟩

/-- Extraction respects the two inverse identities as well as multiplication. -/
theorem extract_inverseSeries (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    extract a A * extract a (inverseSeries A) = 1 ∧
      extract a (inverseSeries A) * extract a A = 1 := by
  have hC := inverseSeries_unitUpper A hA
  have hdC := inverseSeries_degreeBound a ha A hA hdA
  have he : extract a (1 : Matrix (Fin n) (Fin n) ℝ[X]) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [extract]
    · simp [extract, hij]
  constructor
  · rw [← extract_mul a ha A _ hA.1 hC.1 hdA hdC, mul_inverseSeries A hA, he]
  · rw [← extract_mul a ha _ A hC.1 hA.1 hdC hdA, inverseSeries_mul A hA, he]

end NilBohr.WeightedInverse
end
end

/-! ## ClopenDefinitions -/

/-!
# Minimal systems and finite clopen covers

Multiple returns use a forward orbit segment, which is equivalent to a
nonempty intersection of forward images for a homeomorphism.
-/

section

namespace NilBohr

/-- Definition 1.2 for any finite number of colors. -/
def RLarge (S : Set ℕ) (r : ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

/-- Every positive orbit meets every nonempty open set. -/
def ForwardMinimal {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 0 < n ∧ T^[n] x ∈ U

/-- A positive common difference for a length-ℓ+1 orbit segment in U. -/
def multipleReturns {X : Type*} (T : X → X) (U : Set X) (ℓ : ℕ) : Set ℕ :=
  {d | 0 < d ∧ ∃ x : X, ∀ j : ℕ, j ≤ ℓ → T^[j * d] x ∈ U}

/-- The dynamical condition in Proposition 4.4. The covering sets need not be disjoint. -/
def ClopenRecurrence (S : Set ℕ) (r : ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), ForwardMinimal T →
    ∀ U : Fin r → Set X, (∀ i, IsClopen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      ∀ ℓ : ℕ, 0 < ℓ → ∃ i, (S ∩ multipleReturns T (U i) ℓ).Nonempty

end NilBohr
end

/-! ## Piecewise -/

/-! # Bounded gaps, thick intervals, and the exceptional set argument -/

section
namespace NilBohr

/-- Every positive interval of length b+1 meets S. -/
def Syndetic (S : Set ℕ) : Prop :=
  ∃ b : ℕ, ∀ a : ℕ, 0 < a → ∃ j ≤ b, a + j ∈ S

def Thick (S : Set ℕ) : Prop :=
  ∀ b : ℕ, ∃ a : ℕ, 0 < a ∧ ∀ j ≤ b, a + j ∈ S

/-- The intersection formulation used before Theorem 1.7. -/
def PiecewiseSyndetic (S : Set ℕ) : Prop :=
  ∃ B C : Set ℕ, Syndetic B ∧ Thick C ∧ S = B ∩ C

theorem Syndetic.piecewise {S : Set ℕ} (h : Syndetic S) : PiecewiseSyndetic S :=
  ⟨S, Set.univ, h, fun _ => ⟨1, one_pos, fun _ _ => trivial⟩, (Set.inter_univ S).symm⟩

theorem PiecewiseSyndetic.mono {S S' : Set ℕ} (h : PiecewiseSyndetic S) (hs : S ⊆ S') :
    PiecewiseSyndetic S' := by
  obtain ⟨B, C, ⟨b, hb⟩, hc, rfl⟩ := h
  refine ⟨B ∪ S', C ∪ S', ⟨b, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, hj, hj'⟩ := hb a ha
    exact ⟨j, hj, Or.inl hj'⟩
  · intro l
    obtain ⟨a, ha, ha'⟩ := hc l
    exact ⟨a, ha, fun j hj => Or.inl (ha' j hj)⟩
  · ext n
    exact ⟨fun hn => ⟨Or.inr hn, Or.inr hn⟩, fun h' =>
      h'.1.elim (fun hn => h'.2.elim (fun hm => hs ⟨hn, hm⟩) id) id⟩

/-- With bounded gaps b on long intervals we can find an arbitrarily long
interval of starts at each of which a translate by at most b hits S. -/
theorem PiecewiseSyndetic.windows {S : Set ℕ} (h : PiecewiseSyndetic S) :
    ∃ b : ℕ, ∀ l : ℕ, ∃ a : ℕ, 0 < a ∧ ∀ t ≤ l, ∃ j ≤ b, a + t + j ∈ S := by
  obtain ⟨B, C, ⟨b, hb⟩, hc, rfl⟩ := h
  refine ⟨b, fun l => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hc (l+b)
  refine ⟨a, ha, fun t ht => ?_⟩
  obtain ⟨j, hj, hj'⟩ := hb (a+t) (by omega)
  exact ⟨j, hj, hj', by rw [Nat.add_assoc]; exact ha' _ (by omega)⟩

/-- Linear case of the set argument in Glasscock et al., Lemma 2.1.
Only finite patterns from A need to reappear syndetically in B. -/
theorem exceptional_not_piecewise {A B : Set ℕ} (hBA : B ⊆ A)
    (h : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ A →
      Syndetic {t | ∀ f ∈ F, f + t ∈ B}) : ¬ PiecewiseSyndetic (A \ B) := by
  classical
  intro hbad
  obtain ⟨b, hb⟩ := hbad.windows
  let P (a : ℕ) := (Finset.range (b+1)).filter fun i => a+i ∈ A
  have hbound : BddAbove (Set.range fun a => (P a).card) := by
    refine ⟨b+1, ?_⟩
    rintro _ ⟨a, rfl⟩
    simpa using Finset.card_filter_le (Finset.range (b+1)) (fun i => a+i ∈ A)
  obtain ⟨a, ha⟩ := Nat.sSup_mem (Set.range_nonempty _) hbound
  let F := (P a).image fun i => a+i
  have hf : (↑F : Set ℕ) ⊆ A := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp hi).2
  obtain ⟨l, hl⟩ := h F hf
  obtain ⟨s, hs, hs'⟩ := hb (a+l)
  obtain ⟨t, ht, ht'⟩ := hl s hs
  have old (i : ℕ) (hi : i ∈ P a) : a+(s+t)+i ∈ B := by
    rw [show a+(s+t)+i = a+i+(s+t) by omega]
    exact ht' _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  obtain ⟨j, hj, hj'⟩ := hs' (a+t) (by omega)
  rw [show s+(a+t)+j = a+(s+t)+j by omega] at hj'
  have hlt : P a ⊂ P (a+(s+t)) := by
    refine ⟨fun i hi => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, hBA (old i hi)⟩, ?_⟩
    intro hsub
    exact hj'.2 (old j (hsub (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hj'.1⟩)))
  have hle := le_csSup hbound (Set.mem_range_self (f := fun i => (P i).card) (a+(s+t)))
  exact (Finset.card_lt_card hlt).not_ge (by simpa only [← ha] using hle)

end NilBohr
end

/-! ## SyndeticReturns -/

/-!
# Syndeticity of the multiple return times of a minimal system

Compactness gives a finite list of translates of an open set covering
the space. Hales-Jewett then produces a multiple return along a nonempty
sum of any prescribed list of steps of sufficiently large length. The
complement of a set with unbounded gaps contains all such finite sums
for a suitable list of positive steps.
-/

section

namespace NilBohr

open Function

/-- Thick sets contain arbitrary finite systems of nonempty subset sums. -/
theorem Thick.subset_sums {A : Set ℕ} (h : Thick A) {ι : Type*} (s : Finset ι) :
    ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧
      ∀ t : Finset ι, t ⊆ s → t.Nonempty → (∑ i ∈ t, w i) ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    intro t ht hne
    exact False.elim (hne.ne_empty (Finset.subset_empty.mp ht))
  | @insert a s ha ih =>
    obtain ⟨w, hw, hsum⟩ := ih
    obtain ⟨b, hb, hwin⟩ := h (∑ i ∈ s, w i)
    let w' (i : ι) := if i = a then b else w i
    have heq (u : Finset ι) (hu : u ⊆ s) : (∑ i ∈ u, w' i) = ∑ i ∈ u, w i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hia : i ≠ a := fun hia => ha (hia ▸ hu hi)
      exact ite_eq_right hia
    refine ⟨w', fun i => by unfold w'; split; exact hb; exact hw i, ?_⟩
    intro t ht hne
    by_cases ha' : a ∈ t
    · have herase : t.erase a ⊆ s := by
        intro i hi
        obtain ⟨hia, hit⟩ := Finset.mem_erase.mp hi
        exact (Finset.mem_insert.mp (ht hit)).resolve_left hia
      rw [← Finset.sum_erase_add _ _ ha', heq _ herase, show w' a = b by simp [w'],
        Nat.add_comm]
      exact hwin _ (Finset.sum_le_sum_of_subset herase)
    · have hsub : t ⊆ s := by
        intro i hi
        exact (Finset.mem_insert.mp (ht hi)).resolve_left (fun e => ha' (e ▸ hi))
      rw [heq _ hsub]
      exact hsum _ hsub hne

theorem thick_compl_of_not_syndetic {A : Set ℕ} (h : ¬ Syndetic A) : Thick Aᶜ := by
  unfold Syndetic at h
  push Not at h
  exact h

namespace SyndeticReturns

/-- A weighted sum sends a combinatorial line to an arithmetic progression
whose difference is the sum of the weights on the variable positions. -/
theorem weighted_sum {ι : Type*} [Fintype ι] {m : ℕ}
    (L : Combinatorics.Line (Fin m) ι) (w : ι → ℕ) (j : Fin m) :
    (∑ i, (L j i).val * w i) =
      (∑ i, ((L.idxFun i).map Fin.val).getD 0 * w i) +
      j.val * ∑ i ∈ Finset.univ.filter (fun i => L.idxFun i = none), w i := by
  classical
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  cases hi : L.idxFun i with
  | none => simp [hi]
  | some a => simp [hi]

/-- The set of positive differences of monochromatic progressions of a
fixed length in any finite coloring has bounded gaps. -/
theorem syndetic_colored_steps {κ : Type*} [Finite κ] (c : ℕ → κ) (ℓ : ℕ) :
    Syndetic {d | 0 < d ∧ ∃ a : ℕ, ∀ j : ℕ, j ≤ ℓ → c (a + j*d) = c a} := by
  classical
  by_contra h
  obtain ⟨ι, inst, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin (ℓ + 1)) κ
  let _ : Fintype ι := inst
  obtain ⟨w, hw, hsum⟩ :=
    (thick_compl_of_not_syndetic h).subset_sums (Finset.univ : Finset ι)
  obtain ⟨L, color, hL⟩ := hι (fun v => c (∑ i, (v i).val * w i))
  let I := Finset.univ.filter (fun i => L.idxFun i = none)
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ := L.proper
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let d := ∑ i ∈ I, w i
  let a := ∑ i, ((L.idxFun i).map Fin.val).getD 0 * w i
  have hmono (j : ℕ) (hj : j ≤ ℓ) : c (a + j * d) = color := by
    rw [show a + j*d = ∑ i, (L ⟨j, Nat.lt_succ_of_le hj⟩ i).val * w i from
      (weighted_sum L w ⟨j, Nat.lt_succ_of_le hj⟩).symm]
    exact hL _
  have hd : 0 < d := Finset.sum_pos (fun i _ => hw i) hI
  have hbase : c a = color := by simpa using hmono 0 (Nat.zero_le _)
  exact hsum I (Finset.subset_univ I) hI
    ⟨hd, a, fun j hj => (hmono j hj).trans hbase.symm⟩

end SyndeticReturns

theorem Syndetic.mono {A B : Set ℕ} (h : Syndetic A) (hsub : A ⊆ B) : Syndetic B := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun a ha => ?_⟩
  obtain ⟨j, hj, hmem⟩ := hb a ha
  exact ⟨j, hj, hsub hmem⟩

/-- Every multiple return set of a nonempty open set of a compact minimal
system is syndetic, at every finite order. -/
theorem syndetic_multipleReturns {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : X ≃ₜ X) (hmin : ForwardMinimal T) (U : Set X) (ho : IsOpen U)
    (hne : U.Nonempty) (ℓ : ℕ) : Syndetic (multipleReturns T U ℓ) := by
  classical
  let V (n : ℕ) := ((T : X → X)^[n]) ⁻¹' U
  have hV : (Set.univ : Set X) ⊆ ⋃ n, V n := by
    intro x _
    obtain ⟨n, _, hn⟩ := hmin x U ho hne
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V
    (fun n => ho.preimage (T.continuous.iterate n)) hV
  obtain ⟨x, _⟩ := hne
  have hchoice : ∀ n : ℕ, ∃ i : ↥F, T^[n] x ∈ V i.val := by
    intro n
    obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (T^[n] x)))
    exact ⟨⟨i, hi⟩, hi'⟩
  choose c hc using hchoice
  apply (SyndeticReturns.syndetic_colored_steps c ℓ).mono
  rintro d ⟨hd, a, hmono⟩
  refine ⟨hd, T^[(c a).val + a] x, ?_⟩
  intro j hj
  have h := hc (a + j*d)
  rw [hmono j hj] at h
  change T^[(c a).val] (T^[a + j*d] x) ∈ U at h
  rw [← iterate_add_apply] at h ⊢
  rwa [show j*d + ((c a).val + a) = (c a).val + (a + j*d) by omega]

end NilBohr
end

/-! ## ProLimits -/

/-!
# Recurrence along a tower of compact metrizable systems

The inverse-limit argument of Proposition 4.2 is independent of the choice
of the finite-stage class. A presentation identifies the given system with
all compatible sequences of points in a countable tower. Each coordinate
projection is proved to be onto. Compactness gives a cylinder inside any
open neighborhood by considering the points outside the neighborhood.

The two characterizations at finite stages are separate hypotheses in the
last theorem. The transfer of either recurrence property to and from the
inverse limit requires no such hypothesis.
-/

section

namespace NilBohr.ProLimits

open TopologicalSpace

/-- A class of dynamical systems, with its topology and action specified. -/
abbrev SystemClass := ∀ (X : Type) [TopologicalSpace X], (X ≃ₜ X) → Prop

/-- A compact metrizable system at one level of a tower. -/
structure Stage where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [metric : MetrizableSpace X]
  T : X ≃ₜ X

attribute [instance] Stage.top Stage.compact Stage.metric

/-- A realization of the inverse limit. The last two fields express bijectivity
onto the subspace of compatible sequences. The coordinate maps are continuous,
so for compact X the induced bijection to this Hausdorff space is a homeomorphism. -/
structure Presentation (K : SystemClass) {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) where
  stage : ℕ → Stage
  belongs : ∀ i, K (stage i).X (stage i).T
  bond : ∀ i, (stage (i+1)).X → (stage i).X
  bondCont : ∀ i, Continuous (bond i)
  bondOnto : ∀ i, Function.Surjective (bond i)
  bondComm : ∀ i, Function.Semiconj (bond i) (stage (i+1)).T (stage i).T
  p : ∀ i, X → (stage i).X
  cont : ∀ i, Continuous (p i)
  comm : ∀ i, Function.Semiconj (p i) T (stage i).T
  compat : ∀ i x, bond i (p (i+1) x) = p i x
  separate : ∀ x y, (∀ i, p i x = p i y) → x = y
  realize : ∀ z : ∀ i, (stage i).X, (∀ i, bond i (z (i+1)) = z i) →
    ∃ x, ∀ i, p i x = z i

/-- Inverse limits of systems from K, allowing topological conjugacy. -/
def IsPro (K : SystemClass) : SystemClass := fun _ _ T => Nonempty (Presentation K T)

/-- Pointwise recurrence in every nonempty minimal member of the class. -/
def Pointwise (K : SystemClass) (S : Set ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), K X T → ForwardMinimal T →
    ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ d ∈ S, 0 < d ∧ T^[d] x ∈ U

/-- Multiple topological recurrence in every nonempty minimal member of the class. -/
def Multiple (K : SystemClass) (S : Set ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), K X T → ForwardMinimal T →
    ∀ U : Set X, IsOpen U → U.Nonempty → ∀ ℓ : ℕ, 0 < ℓ →
      (S ∩ multipleReturns T U ℓ).Nonempty

variable {K : SystemClass} {S : Set ℕ} {X : Type} [TopologicalSpace X] {T : X ≃ₜ X}

/-- A constant tower presents each original system as an inverse limit. -/
theorem isPro_of_mem [CompactSpace X] [MetrizableSpace X] (hT : K X T) :
    IsPro K X T := by
  refine ⟨{
    stage := fun _ => { X := X, T := T }
    belongs := fun _ => hT
    bond := fun _ => id
    bondCont := fun _ => continuous_id
    bondOnto := fun _ => Function.surjective_id
    bondComm := fun _ _ => rfl
    p := fun _ => id
    cont := fun _ => continuous_id
    comm := fun _ _ => rfl
    compat := fun _ _ => rfl
    separate := fun _ _ h => h 0
    realize := ?_
  }⟩
  intro z hz
  refine ⟨z 0, fun i => ?_⟩
  induction i with
  | zero => rfl
  | succ i ih => exact ih.trans (hz i).symm

namespace Presentation

variable (P : Presentation K T)

/-- A prescribed coordinate extends downwards by the bonding maps and
upwards by choosing a right inverse of each surjection. -/
theorem onto (n : ℕ) : Function.Surjective (P.p n) := by
  intro y
  choose next hnext using P.bondOnto
  let down : ∀ i, i ≤ n → (P.stage i).X := fun _ h =>
    Nat.decreasingInduction (motive := fun i _ => (P.stage i).X)
      (fun k _ => P.bond k) y h
  let up : ∀ i, n ≤ i → (P.stage i).X := fun _ h =>
    Nat.leRec (motive := fun i _ => (P.stage i).X) y (fun k _ => next k) h
  let z : ∀ i, (P.stage i).X := fun i => if h : i ≤ n then down i h else up i (by omega)
  have lo (i : ℕ) (h : i ≤ n) : z i = down i h := dite_eq_left h
  have hi (i : ℕ) (h : n ≤ i) : z i = up i h := by
    rcases h.eq_or_lt with rfl | hlt
    · rw [lo _ le_rfl]
      simp [down, up]
    · exact dite_eq_right (by omega)
  have hz : ∀ i, P.bond i (z (i+1)) = z i := by
    intro i
    by_cases h : i < n
    · rw [lo _ h, lo _ h.le]
      exact (Nat.decreasingInduction_succ_left (motive := fun i _ => (P.stage i).X)
        (fun k _ => P.bond k) y h h.le).symm
    · have hn : n ≤ i := by omega
      rw [hi _ (by omega), hi _ hn]
      dsimp only [up]
      rw [Nat.leRec_succ _ _ hn, hnext]
  obtain ⟨x, hx⟩ := P.realize z hz
  refine ⟨x, ?_⟩
  rw [hx, lo _ le_rfl]
  simp [down]

/-- Minimality passes to each level of the inverse limit. -/
theorem minimal (hT : ForwardMinimal T) (i : ℕ) : ForwardMinimal (P.stage i).T := by
  intro y V hV hne
  obtain ⟨x, rfl⟩ := P.onto i y
  obtain ⟨v, hv⟩ := hne
  obtain ⟨z, rfl⟩ := P.onto i v
  obtain ⟨n, hn, hx⟩ := hT x (P.p i ⁻¹' V) (hV.preimage (P.cont i)) ⟨z, hv⟩
  refine ⟨n, hn, ?_⟩
  rw [← (P.comm i).iterate_right n x]
  exact hx

/-- In a compact limit, every neighborhood contains a one-coordinate
cylinder about its specified point. No projection of an arbitrary open
set is asserted to be open. -/
theorem cylinder [CompactSpace X] (x : X) (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ i, ∃ V : Set (P.stage i).X, IsOpen V ∧ P.p i x ∈ V ∧ P.p i ⁻¹' V ⊆ U := by
  let W : ℕ → Set X := fun i => {y | P.p i y ≠ P.p i x}
  have hopen (i : ℕ) : IsOpen (W i) :=
    (isClosed_eq (P.cont i) continuous_const).isOpen_compl
  have hcov : Uᶜ ⊆ ⋃ i, W i := by
    intro y hy
    by_contra h
    have he : y = x := P.separate y x (fun i => by
      by_contra hne
      exact h (Set.mem_iUnion.mpr ⟨i, hne⟩))
    exact hy (he.symm ▸ hx)
  have hmono : Monotone W := by
    apply monotone_nat_of_le_succ
    intro i y hy h
    apply hy
    rw [← P.compat i y, ← P.compat i x, show P.p (i+1) y = P.p (i+1) x from h]
  obtain ⟨i, hi⟩ := hU.isClosed_compl.isCompact.elim_directed_cover W hopen hcov
    hmono.directed_le
  refine ⟨i, (P.p i '' Uᶜ)ᶜ,
    (hU.isClosed_compl.isCompact.image (P.cont i)).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, hy, heq⟩
    exact hi hy heq
  · intro y hy
    by_contra hn
    exact hy ⟨y, hn, rfl⟩

end Presentation

/-- Pointwise recurrence is unchanged by passing to inverse limits. -/
theorem pointwise_iff : Pointwise (IsPro K) S ↔ Pointwise K S := by
  constructor
  · intro h X _ _ _ _ T hT
    exact h X T (isPro_of_mem hT)
  · intro h X _ _ _ _ T hP hT x U hU hx
    obtain ⟨P⟩ := hP
    obtain ⟨i, V, hV, hv, hsub⟩ := P.cylinder x U hU hx
    let : Nonempty (P.stage i).X := ⟨P.p i x⟩
    obtain ⟨d, hd, hpos, hreturn⟩ := h _ (P.stage i).T (P.belongs i)
      (P.minimal hT i) (P.p i x) V hV hv
    refine ⟨d, hd, hpos, hsub ?_⟩
    rw [Set.mem_preimage, (P.comm i).iterate_right d x]
    exact hreturn

/-- Multiple recurrence is unchanged by passing to inverse limits. -/
theorem multiple_iff : Multiple (IsPro K) S ↔ Multiple K S := by
  constructor
  · intro h X _ _ _ _ T hT
    exact h X T (isPro_of_mem hT)
  · intro h X _ _ _ _ T hP hT U hU hne ℓ hℓ
    obtain ⟨P⟩ := hP
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, V, hV, hv, hsub⟩ := P.cylinder x U hU hx
    let : Nonempty (P.stage i).X := ⟨P.p i x⟩
    obtain ⟨d, hd, hpos, y, hy⟩ := h _ (P.stage i).T (P.belongs i)
      (P.minimal hT i) V hV ⟨_, hv⟩ ℓ hℓ
    obtain ⟨z, rfl⟩ := P.onto i y
    refine ⟨d, hd, hpos, z, fun j hj => hsub ?_⟩
    rw [Set.mem_preimage, (P.comm i).iterate_right (j*d) z]
    exact hy j hj

/-- Proposition 4.2, with the two external finite-stage characterizations
exhibited as hypotheses for the selected class K. -/
theorem proposition_4_2 (hpoint : NilBohrRecurrent S ↔ Pointwise K S)
    (hmultiple : Pointwise K S ↔ Multiple K S) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro K) S) ∧
    (Pointwise (IsPro K) S ↔ Multiple (IsPro K) S) :=
  ⟨hpoint.trans pointwise_iff.symm, pointwise_iff.trans (hmultiple.trans multiple_iff.symm)⟩

end NilBohr.ProLimits
end

/-! ## LinearVisits -/

/-! # Linear characteristic factors and simultaneous visits

The hypothesis on a factor is a qualitative lifting property at a single
fiber. The proof gives the bounded-gap conclusion for a finite family
of translates. Distinct blocks of slopes allow a single use of lifting.
-/

section
namespace NilBohr
open Function Set TopologicalSpace

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The linear characteristic-factor input. It suffices to lift an intersection
over one open set downstairs, with no control on the size of the step. -/
def LinearLifting (T : X ≃ₜ X) (π : X → Y) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → ℕ), Injective p →
    ∀ V : ι → Set X, (∀ i, IsOpen (V i)) →
      (∃ y, ∀ i, y ∈ interior (π '' V i)) →
        ∃ t : ℕ, ∃ x : X, ∀ i, T^[p i * t] x ∈ V i

theorem factor_preimage_iterate (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y)
    (he : Semiconj π T R) (U : Set X) (n : ℕ) :
    π '' ((T : X → X)^[n] ⁻¹' U) = (R : Y → Y)^[n] ⁻¹' (π '' U) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨T^[n] x,hx,he.iterate_right n x⟩
  · rintro ⟨x,hx,hxy⟩
    obtain ⟨z,rfl⟩ := T.surjective.iterate n x
    exact ⟨z,hx,R.injective.iterate n ((he.iterate_right n z).symm.trans hxy)⟩

theorem Syndetic.shift_right {B : Set ℕ} (h : Syndetic B) (q : ℕ) :
    Syndetic {n | ∃ d ∈ B, n = q+d} := by
  obtain ⟨b, hb⟩ := h
  refine ⟨q+b, fun a ha => ?_⟩
  obtain ⟨i, hi, hi'⟩ := hb a ha
  exact ⟨q+i, by omega, a+i, hi', by omega⟩

theorem syndetic_visits [CompactSpace X] (T : X ≃ₜ X) (hm : ForwardMinimal T)
    {ι : Type} [Fintype ι] (p : ι → ℕ) (V : ι → Set X) (ho : ∀ i, IsOpen (V i))
    (h : ∃ t : ℕ, ∃ x : X, ∀ i, T^[p i * t] x ∈ V i) :
    Syndetic {t | ∃ x : X, ∀ i, T^[p i * t] x ∈ V i} := by
  obtain ⟨t, x, hx⟩ := h
  let W := ⋂ i, (T : X → X)^[p i * t] ⁻¹' V i
  have hW : IsOpen W := isOpen_iInter_of_finite fun i =>
    (ho i).preimage (T.continuous.iterate _)
  have hw : W.Nonempty := ⟨x, mem_iInter.mpr hx⟩
  apply ((syndetic_multipleReturns T hm W hW hw (Finset.univ.sup p)).shift_right t).mono
  rintro _ ⟨d, ⟨_, y, hy⟩, rfl⟩
  refine ⟨y, fun i => ?_⟩
  rw [Nat.mul_add, iterate_add_apply]
  exact mem_iInter.mp (hy (p i) (Finset.le_sup (f := p) (Finset.mem_univ i))) i

theorem blocks_injective (F : Finset ℕ) (ℓ : ℕ) :
    Injective (fun i : ↥F × Fin (ℓ+1) => i.1.val*(ℓ+1)+i.2.val) := by
  rintro ⟨f,j⟩ ⟨g,k⟩ h
  dsimp at h
  have he : f.val = g.val := by
    rcases lt_trichotomy f.val g.val with hlt|he|hlt
    · have := Nat.mul_le_mul_right (ℓ+1) hlt
      rw [Nat.succ_mul] at this
      omega
    · exact he
    · have := Nat.mul_le_mul_right (ℓ+1) hlt
      rw [Nat.succ_mul] at this
      omega
  have hh : f = g := Subtype.ext he
  subst g
  exact Prod.ext rfl (Fin.ext (by simpa using h))

/-- All the prescribed factor differences occur simultaneously upstairs after
a common shift. The good shifts have bounded gaps. -/
theorem finite_shift_lift [CompactSpace X] [Nonempty Y]
    (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y) (he : Semiconj π T R)
    (hm : ForwardMinimal T) (hr : ForwardMinimal R) (hl : LinearLifting T π)
    (U : Set X) (ho : IsOpen U) (ℓ : ℕ) (F : Finset ℕ)
    (hf : (↑F : Set ℕ) ⊆ multipleReturns R (interior (π '' U)) ℓ) :
    Syndetic {t | ∀ f ∈ F, f+t ∈ multipleReturns T U ℓ} := by
  classical
  let y : Y := Classical.ofNonempty
  let W (f : ↥F) := ⋂ j : Fin (ℓ+1), (R : Y → Y)^[j.val*f.val] ⁻¹' interior (π '' U)
  have hw (f : ↥F) : (W f).Nonempty := by
    obtain ⟨_, z, hz⟩ := hf f.property
    exact ⟨z, mem_iInter.mpr fun j => hz j.val (by omega)⟩
  have how (f : ↥F) : IsOpen (W f) :=
    isOpen_iInter_of_finite fun _ => isOpen_interior.preimage (R.continuous.iterate _)
  choose k _ hk using fun f : ↥F => hr y (W f) (how f) (hw f)
  let p (i : ↥F × Fin (ℓ+1)) := i.1.val*(ℓ+1)+i.2.val
  let n (i : ↥F × Fin (ℓ+1)) := i.2.val*i.1.val + k i.1
  let V (i : ↥F × Fin (ℓ+1)) := (T : X → X)^[n i] ⁻¹' U
  have hov (i) : IsOpen (V i) := ho.preimage (T.continuous.iterate _)
  have hy (i : ↥F × Fin (ℓ+1)) : y ∈ interior (π '' V i) := by
    unfold V
    rw [factor_preimage_iterate T R π he]
    apply interior_maximal (preimage_mono interior_subset)
      (isOpen_interior.preimage (R.continuous.iterate (n i)))
    unfold n
    rw [mem_preimage, iterate_add_apply]
    exact mem_iInter.mp (hk i.1) i.2
  apply (syndetic_visits T hm p V hov (hl _ p (blocks_injective F ℓ) V hov ⟨y, hy⟩)).mono
  rintro t ⟨x,hx⟩ f hF
  let g : ↥F := ⟨f,hF⟩
  have hpos := (hf hF).1
  refine ⟨by omega, T^[k g + f*(ℓ+1)*t] x, ?_⟩
  intro j hj
  let i : ↥F × Fin (ℓ+1) := (g, ⟨j, by omega⟩)
  have hi : T^[n i] (T^[p i * t] x) ∈ U := hx i
  rw [← iterate_add_apply] at hi ⊢
  have heq : j*(f+t) + (k g + f*(ℓ+1)*t) = n i + p i*t := by
    change _ = j*f + k g + (f*(ℓ+1)+j)*t
    ring
  rwa [heq]

end NilBohr
end

/-! ## Semiopen -/

/-!
# Images of open sets under factors of minimal systems

A finite covering by translates of a closed neighborhood shows that the
image of a nonempty open set has nonempty interior. Applying this observation
to the open set of starting points of an orbit segment proves that the
same difference works for the interior of the image.
-/

section

namespace NilBohr

open Function Set

namespace Semiopen

theorem iterate_open {Y : Type*} [TopologicalSpace Y] (R : Y ≃ₜ Y) (n : ℕ) :
    IsOpenMap ((R : Y → Y)^[n]) := by
  induction n with
  | zero => exact IsOpenMap.id
  | succ n ih => exact ih.comp R.isOpenMap

/-- Finitely many closed sets with empty interiors miss a point of every
nonempty open set. -/
theorem finite_avoidance {Y : Type*} [TopologicalSpace Y] (A : ℕ → Set Y)
    (hc : ∀ n, IsClosed (A n)) (he : ∀ n, ¬ (interior (A n)).Nonempty)
    (s : Finset ℕ) (W : Set Y) (ho : IsOpen W) (hw : W.Nonempty) :
    ∃ y ∈ W, ∀ n ∈ s, y ∉ A n := by
  induction s using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨y, hy⟩ := hw
    exact ⟨y, hy, by simp⟩
  | @insert n s _ ih =>
    have hne : (W ∩ (A n)ᶜ).Nonempty := by
      by_contra hn
      have hsub : W ⊆ A n := fun y hy => by
        by_contra hy'
        exact hn ⟨y, hy, hy'⟩
      exact he n (hw.mono (interior_maximal hsub ho))
    obtain ⟨y, ⟨hy, hyn⟩, hys⟩ := ih _ (ho.inter (hc n).isOpen_compl) hne
    refine ⟨y, hy, ?_⟩
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact hyn
    · exact hys m h

end Semiopen

/-- The factor map of a compact minimal system is semi-open. -/
theorem nonempty_interior_factor_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [RegularSpace X] [T2Space Y]
    (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y) (hc : Continuous π)
    (hs : Function.Surjective π) (he : Function.Semiconj π T R) (hm : ForwardMinimal T)
    (U : Set X) (ho : IsOpen U) (hne : U.Nonempty) : (interior (π '' U)).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨K, hk, hclosed, hsub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
  have hki : (interior K).Nonempty := ⟨x, mem_interior_iff_mem_nhds.mpr hk⟩
  let V (n : ℕ) := ((T : X → X)^[n]) ⁻¹' interior K
  have hV : (univ : Set X) ⊆ ⋃ n, V n := by
    intro z _
    obtain ⟨n, _, hn⟩ := hm z _ isOpen_interior hki
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V
    (fun n => isOpen_interior.preimage (T.continuous.iterate n)) hV
  let A (n : ℕ) := ((R : Y → Y)^[n]) ⁻¹' (π '' K)
  have hA (n : ℕ) : IsClosed (A n) :=
    (hclosed.isCompact.image hc).isClosed.preimage (R.continuous.iterate n)
  by_contra hbad
  have heA (n : ℕ) : ¬ (interior (A n)).Nonempty := by
    rintro ⟨y, hy⟩
    have hy' : R^[n] y ∈ interior (π '' K) :=
      (Semiopen.iterate_open R n).interior_preimage_subset_preimage_interior hy
    exact hbad ⟨_, interior_mono (image_mono hsub) hy'⟩
  obtain ⟨y, _, hy⟩ := Semiopen.finite_avoidance A hA heA F univ isOpen_univ
    ⟨π x, mem_univ _⟩
  obtain ⟨z, rfl⟩ := hs y
  obtain ⟨n, hn, hz⟩ := mem_iUnion₂.mp (hF (mem_univ z))
  exact hy n hn ⟨T^[n] z, interior_subset hz, he.iterate_right n z⟩

/-- A return of an open set upstairs gives a return of the interior of
its image downstairs, with precisely the same common difference. -/
theorem multipleReturns_image_interior {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace.MetrizableSpace Y] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y)
    (hc : Continuous π) (hs : Function.Surjective π) (he : Function.Semiconj π T R)
    (hm : ForwardMinimal T) (U : Set X) (ho : IsOpen U) (ℓ : ℕ) :
    multipleReturns T U ℓ ⊆ multipleReturns R (interior (π '' U)) ℓ := by
  rintro d ⟨hd, x, hx⟩
  let W := ⋂ j ∈ Finset.range (ℓ + 1), ((T : X → X)^[j*d]) ⁻¹' U
  have hW : IsOpen W :=
    isOpen_biInter_finset fun j _ => ho.preimage (T.continuous.iterate _)
  have hxW : x ∈ W :=
    mem_iInter₂.mpr fun j hj => hx j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨y, hy⟩ := nonempty_interior_factor_image T R π hc hs he hm W hW ⟨x, hxW⟩
  refine ⟨hd, y, fun j hj => ?_⟩
  have him : π '' W ⊆ ((R : Y → Y)^[j * d]) ⁻¹' (π '' U) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨T^[j * d] z, mem_iInter₂.mp hz j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
      he.iterate_right (j * d) z⟩
  exact (Semiopen.iterate_open R (j * d)).interior_preimage_subset_preimage_interior
    (interior_mono him hy)

end NilBohr
end

/-! ## ClopenCorrespondence -/

/-!
# Proposition 4.4 of Alweiss and Farhangi, arXiv:2610.16605v4

A finite clopen cover of a compact metrizable minimal system gives a coloring
along an orbit. For the converse, pass to a minimal subsystem of a two-sided
shift. An open cylinder witnessing a multiple return there also meets the
original positive orbit, recovering a progression of positive integers.
-/

section

namespace NilBohr

open Set Function

/-- Agreement of the orbit convention with the intersection of images in §4.1. -/
theorem multipleReturns_iff_image_intersection {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ X) (U : Set X) (ℓ d : ℕ) :
    d ∈ multipleReturns T U ℓ ↔
      0 < d ∧ (⋂ j ∈ Finset.range (ℓ + 1), (T : X → X)^[j*d] '' U).Nonempty := by
  constructor
  · rintro ⟨hd, x, hx⟩
    refine ⟨hd, T^[ℓ * d] x, mem_iInter₂.mpr ?_⟩
    intro j hj
    have hj' : j ≤ ℓ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine ⟨T^[(ℓ - j) * d] x, hx _ (Nat.sub_le _ _), ?_⟩
    rw [← iterate_add_apply, ← Nat.add_mul, Nat.add_sub_of_le hj']
  · rintro ⟨hd, y, hy⟩
    obtain ⟨x, _, hxy⟩ := mem_iInter₂.mp hy ℓ (Finset.mem_range.mpr (Nat.lt_succ_self _))
    refine ⟨hd, x, ?_⟩
    intro j hj
    obtain ⟨z, hz, hzy⟩ := mem_iInter₂.mp hy (ℓ - j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)))
    have heq : T^[j * d] x = z := by
      apply T.injective.iterate ((ℓ - j) * d)
      rw [← iterate_add_apply, ← Nat.add_mul, Nat.sub_add_cancel hj, hxy, hzy]
    exact heq.symm ▸ hz

namespace ClopenCorrespondence

variable {X : Type*} [TopologicalSpace X]

/-- The closure of the strictly positive orbit is nonempty and forward invariant. -/
theorem positive_orbit_invariant (T : X ≃ₜ X) (x : X) :
    MapsTo T (closure (range fun n : ℕ => T^[n + 1] x))
      (closure (range fun n : ℕ => T^[n + 1] x)) := by
  apply MapsTo.closure _ T.continuous
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, iterate_succ_apply' T (n + 1) x⟩

/-- A compact invariant set contains a minimal closed forward-invariant subset. -/
theorem minimal_closed_subset [CompactSpace X] (T : X ≃ₜ X) (K : Set X)
    (hc : IsClosed K) (hne : K.Nonempty) (hm : MapsTo T K K) :
    ∃ M : Set X, M ⊆ K ∧ IsClosed M ∧ M.Nonempty ∧ MapsTo T M M ∧
      ∀ L : Set X, IsClosed L → L.Nonempty → MapsTo T L L → L ⊆ M → L = M := by
  let family := {L : Set X | IsClosed L ∧ L.Nonempty ∧ MapsTo T L L}
  have hchain : ∀ c ⊆ family, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ L ∈ family, ∀ B ∈ c, L ⊆ B := by
    intro c hsub hchain hne'
    let : Nonempty c := hne'.coe_sort
    refine ⟨⋂₀ c, ⟨isClosed_sInter (fun _ ht => (hsub ht).1), ?_, ?_⟩,
      fun _ ht => sInter_subset_of_mem ht⟩
    · have hdir : DirectedOn (· ⊇ ·) c := by
        intro A hA B hB
        by_cases h : A = B
        · subst B
          exact ⟨A, hA, Subset.rfl, Subset.rfl⟩
        rcases hchain hA hB h with h | h
        · exact ⟨A, hA, Subset.rfl, h⟩
        · exact ⟨B, hB, h, Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hdir (fun _ ht => (hsub ht).2.1)
        (fun _ ht => (hsub ht).1.isCompact) (fun _ ht => (hsub ht).1)
    · intro x hx
      exact mem_sInter.mpr fun L hL => (hsub hL).2.2 (mem_sInter.mp hx L hL)
  obtain ⟨M, hMK, hM⟩ := zorn_superset_nonempty family hchain K ⟨hc, hne, hm⟩
  exact ⟨M, hMK, hM.prop.1, hM.prop.2.1, hM.prop.2.2,
    fun _ hL hLne hLT hLM => hM.eq_of_subset ⟨hL, hLne, hLT⟩ hLM⟩

/-- In a minimal forward-invariant set the homeomorphism restricts to a
homeomorphism onto that same set. All positive orbits are dense there. -/
theorem orbit_subsystem [CompactSpace X] (T : X ≃ₜ X) (x : X) :
    ∃ M : Set X, M ⊆ closure (range fun n : ℕ => T^[n + 1] x) ∧
      IsClosed M ∧ M.Nonempty ∧ ∃ R : M ≃ₜ M,
        Semiconj (Subtype.val : M → X) R T ∧ ForwardMinimal R := by
  obtain ⟨M, hMK, hc, hne, hm, hmin⟩ := minimal_closed_subset T _
    isClosed_closure (range_nonempty _).closure (positive_orbit_invariant T x)
  have him : T '' M = M := by
    refine hmin _ (T.isClosedMap _ hc) (hne.image T) ?_ hm.image_subset
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hm hy, rfl⟩
  have hinv : M = T ⁻¹' M := by
    ext y
    refine ⟨fun hy => hm hy, fun hy => ?_⟩
    have hTy : T y ∈ T '' M := him.symm ▸ (show T y ∈ M from hy)
    obtain ⟨z, hz, he⟩ := hTy
    exact T.injective he ▸ hz
  let R : M ≃ₜ M := T.sets hinv
  have hsemi : Semiconj (Subtype.val : M → X) R T := fun _ => rfl
  refine ⟨M, hMK, hc, hne, R, hsemi, ?_⟩
  intro y V hV hVne
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨z, hz⟩ := hVne
  have horb : closure (range fun n : ℕ => T^[n+1] y.val) = M := by
    refine hmin _ isClosed_closure (range_nonempty _).closure
      (positive_orbit_invariant T y.val) (closure_minimal ?_ hc)
    rintro _ ⟨n, rfl⟩
    exact hm.iterate (n + 1) y.prop
  have hz' : z.val ∈ closure (range fun n : ℕ => T^[n+1] y.val) := horb.symm ▸ z.prop
  obtain ⟨_, hw, n, rfl⟩ := mem_closure_iff.mp hz' W hW hz
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  change ((R^[n+1] y).val) ∈ W
  rw [hsemi.iterate_right (n + 1) y]
  exact hw

/-- Multiple recurrence in the minimal subsystem is witnessed by an actual
segment of the original orbit because finitely many open tests are open. -/
theorem orbit_cover {X : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X]
    {S : Set ℕ} {r : ℕ} (h : ClopenRecurrence S r) (T : X ≃ₜ X) (x : X)
    (U : Fin r → Set X) (hc : ∀ i, IsClopen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i)
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ i a d, 0 < a ∧ 0 < d ∧ d ∈ S ∧ ∀ j : ℕ, j ≤ ℓ → T^[a + j * d] x ∈ U i := by
  obtain ⟨M, hMK, hcM, hne, R, hsemi, hmin⟩ := orbit_subsystem T x
  let : CompactSpace M := isCompact_iff_compactSpace.mp hcM.isCompact
  let : Nonempty M := hne.coe_sort
  obtain ⟨i, d, hdS, hd, y, hy⟩ := h M R hmin
    (fun i => Subtype.val ⁻¹' U i) (fun i => (hc i).preimage continuous_subtype_val)
    (fun y => hcov y.val) ℓ hℓ
  let W := ⋂ j ∈ Finset.range (ℓ + 1), ((T : X → X)^[j*d]) ⁻¹' U i
  have hW : IsOpen W :=
    isOpen_biInter_finset fun j _ => (hc i).isOpen.preimage (T.continuous.iterate _)
  have hyW : y.val ∈ W := by
    refine mem_iInter₂.mpr fun j hj => ?_
    change T^[j * d] y.val ∈ U i
    rw [← hsemi.iterate_right (j * d) y]
    exact hy j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨_, hw, n, rfl⟩ := mem_closure_iff.mp (hMK y.prop) W hW hyW
  refine ⟨i, n + 1, d, Nat.succ_pos _, hd, hdS, ?_⟩
  intro j hj
  rw [Nat.add_comm, iterate_add_apply]
  exact mem_iInter₂.mp hw j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- The two-sided shift. The negative coordinates allow invertibility. -/
def shift (r : ℕ) : (ℤ → Fin r) ≃ₜ (ℤ → Fin r) where
  toFun u z := u (z + 1)
  invFun u z := u (z - 1)
  left_inv u := by ext z; simp
  right_inv u := by ext z; simp
  continuous_toFun := continuous_pi fun z => continuous_apply (z + 1)
  continuous_invFun := continuous_pi fun z => continuous_apply (z - 1)

theorem shift_iterate {r : ℕ} (u : ℤ → Fin r) (n : ℕ) (z : ℤ) :
    (shift r)^[n] u z = u (z + n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (shift r)^[n] u (z + 1) = _
    rw [ih]
    congr 1
    omega

end ClopenCorrespondence

/-- An arithmetic progression along a single orbit suffices for this implication. -/
theorem RLarge.clopenRecurrence {S : Set ℕ} {r : ℕ} (h : RLarge S r) :
    ClopenRecurrence S r := by
  intro X _ _ _ _ T _ U _ hcov ℓ hℓ
  let x : X := Classical.ofNonempty
  choose c hc using (fun n : ℕ => hcov (T^[n] x))
  obtain ⟨a, d, _, hd, hdS, hmono⟩ := h (ℓ + 1) (by omega) c
  refine ⟨c a, d, hdS, hd, T^[a] x, ?_⟩
  intro j hj
  rw [← iterate_add_apply, Nat.add_comm, ← hmono j (by omega)]
  exact hc _

/-- Use the shift orbit of the given coloring, reading only positive indices. -/
theorem ClopenRecurrence.rLarge {S : Set ℕ} {r : ℕ} (h : ClopenRecurrence S r) :
    RLarge S r := by
  intro k hk c
  let u : ℤ → Fin r := fun z => c z.toNat
  let U : Fin r → Set (ℤ → Fin r) := fun i => (fun v => v 0) ⁻¹' {i}
  have hc : ∀ i, IsClopen (U i) :=
    fun i => (isClopen_discrete ({i} : Set (Fin r))).preimage (continuous_apply (0 : ℤ))
  obtain ⟨i, a, d, ha, hd, hdS, hAP⟩ :=
    ClopenCorrespondence.orbit_cover h (ClopenCorrespondence.shift r) u U hc
      (fun v => ⟨v 0, rfl⟩) (k - 1) (by omega)
  have hall : ∀ j : ℕ, j < k → c (a + j * d) = i := by
    intro j hj
    have he := hAP j (by omega)
    change (ClopenCorrespondence.shift r)^[a + j * d] u 0 = i at he
    rw [ClopenCorrespondence.shift_iterate] at he
    simpa only [u, zero_add, Int.toNat_natCast] using he
  refine ⟨a, d, ha, hd, hdS, ?_⟩
  intro j hj
  have ha0 : c a = i := by simpa using hall 0 (by omega)
  exact (hall j hj).trans ha0.symm

/-- Proposition 4.4. The proof also covers zero or one color. -/
theorem rLarge_iff_clopenRecurrence (S : Set ℕ) (r : ℕ) :
    RLarge S r ↔ ClopenRecurrence S r :=
  ⟨RLarge.clopenRecurrence, ClopenRecurrence.rLarge⟩

/-- The binary instance used in the proof of Theorem 1.7(ii). -/
theorem twoLarge_iff_clopenRecurrence (S : Set ℕ) :
    TwoLarge S ↔ ClopenRecurrence S 2 :=
  rLarge_iff_clopenRecurrence S 2

end NilBohr
end

/-! ## SimultaneousReturns -/

/-!
# Arithmetic return neighborhoods and finite families of multiples

The finite-stage return-neighborhood theorem implies the multiple-return
conclusion directly. Dilating the argument of a special generalized polynomial
changes the coefficient at every level of the expression. Taking the family of
all these dilates reduces the desired simultaneous returns to Definition 1.6.
-/

section
noncomputable section

namespace NilBohr

/-- Substitute q·t for t throughout a special generalized polynomial. -/
def SpecialGP.dilateInput (q : ℝ) : SpecialGP → SpecialGP
  | .atom a w hw => .atom (a * q ^ w) w hw
  | .nest a w hw Q => .nest (a * q ^ w) w hw (Q.dilateInput q)

theorem SpecialGP.eval_dilateInput (q t : ℝ) (P : SpecialGP) :
    (P.dilateInput q).eval t = P.eval (q * t) := by
  induction P with
  | atom a w hw => simp only [dilateInput, eval, mul_pow, mul_assoc]
  | nest a w hw Q ih => simp only [dilateInput, eval, ih, mul_pow, mul_assoc]

/-- Simultaneous positive multiples in a fixed arithmetic neighborhood. -/
theorem NilBohrRecurrent.simultaneous {S : Set ℕ} (hs : NilBohrRecurrent S)
    {m : ℕ} (hm : 0 < m) (P : Fin m → SpecialGP) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    ∃ d ∈ S, 0 < d ∧ ∀ j : ℕ, 0 < j → j ≤ ℓ → j * d ∈ specialNeighborhood P ε := by
  let e : Fin m × Fin (ℓ + 1) ≃ Fin (m * (ℓ + 1)) := finProdFinEquiv
  let Q : Fin (m * (ℓ + 1)) → SpecialGP := fun i =>
    (P (e.symm i).1).dilateInput ((e.symm i).2.val : ℝ)
  obtain ⟨d, hd, hS, hQ⟩ := hs _ (Nat.mul_pos hm (Nat.succ_pos ℓ)) Q ε hε
  refine ⟨d, hS, hd, ?_⟩
  intro j hj hjℓ
  refine ⟨Nat.mul_pos hj hd, fun i => ?_⟩
  simpa only [Q, Equiv.symm_apply_apply, SpecialGP.eval_dilateInput, Nat.cast_mul] using
    hQ (e (i, ⟨j, Nat.lt_succ_of_le hjℓ⟩))

namespace NilSystems

open ProLimits TopologicalReturnTimes TopologicalSpace

/-- The precise return-neighborhood property of Theorem 4.1 for a class K. -/
def Theorem41 (K : SystemClass) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), K X T → ForwardMinimal T →
    ∀ x : X, HasSpecialReturnNeighborhoods T x

variable {K : SystemClass} {S : Set ℕ}

/-- The dual characterization by recurrence. In the reverse implication,
apply pointwise recurrence to the complement of a return set. -/
theorem theorem41_iff :
    Theorem41 K ↔ (∀ S : Set ℕ, NilBohrRecurrent S → Pointwise K S) := by
  constructor
  · intro h S hs X _ _ _ _ T hK hT x U hU hx
    obtain ⟨m, hm, P, ε, hε, hsub⟩ := h X T hK hT x U hU hx
    obtain ⟨d, hd, hdS, hP⟩ := hs m hm P ε hε
    exact ⟨d, hdS, hsub ⟨hd, hP⟩⟩
  · intro h X _ _ _ _ T hK hT x U hU hx
    let A := returnTimes T x U
    have hnot : ¬ NilBohrRecurrent Aᶜ := by
      intro hs
      obtain ⟨d, hd, hp, hdU⟩ := h _ hs X T hK hT x U hU hx
      exact hd ⟨hp, hdU⟩
    by_contra hn
    apply hnot
    intro m hm P ε hε
    have hf : ¬ specialNeighborhood P ε ⊆ A :=
      fun hsub => hn ⟨m, hm, P, ε, hε, hsub⟩
    obtain ⟨d, hd, hA⟩ := Set.not_subset.mp hf
    exact ⟨d, hd.1, hA, hd.2⟩

/-- A single return-neighborhood theorem suffices for every multiple return,
without any further input from a theorem comparing the two kinds of recurrence. -/
theorem multiple_of_theorem41 (h : Theorem41 K) (hs : NilBohrRecurrent S) :
    Multiple K S := by
  intro X _ _ _ _ T hK hT U hU hne ℓ _
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm, P, ε, hε, hsub⟩ := h X T hK hT x U hU hx
  obtain ⟨d, hdS, hd, hP⟩ := hs.simultaneous hm P hε ℓ
  refine ⟨d, hdS, hd, x, ?_⟩
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simpa using hx
  · exact (hsub (hP j hpos hj)).2

/-- Positive multiples recurrence passes to all inverse limits of K-systems. -/
theorem pro_multiple_of_theorem41 (h : Theorem41 K) (hs : NilBohrRecurrent S) :
    Multiple (IsPro K) S :=
  multiple_iff.mpr (multiple_of_theorem41 h hs)

/-- The arithmetic neighborhood conclusion itself persists on inverse limits. -/
theorem pro_theorem41_iff : Theorem41 (IsPro K) ↔ Theorem41 K := by
  rw [theorem41_iff, theorem41_iff]
  simp only [pointwise_iff]

end NilSystems
end NilBohr
end
end

/-! ## ThreeColors -/

/-! # The arithmetic construction of Corollary 4.5 and Remark 4.6 -/

section
namespace NilBohr

def offThree : Set ℕ := {n | n % 3 ≠ 0}

theorem offThree_syndetic : Syndetic offThree := by
  refine ⟨1, fun a _ => ?_⟩
  by_cases ha : a % 3 = 0
  · exact ⟨1, le_rfl, by change (a+1) % 3 ≠ 0; omega⟩
  · exact ⟨0, by decide, ha⟩

theorem offThree_not_twoLarge : ¬ TwoLarge offThree := by
  intro h
  let c : ℕ → Fin 2 := fun a => if a % 3 = 0 then 0 else 1
  obtain ⟨a, d, _, _, hd, hm⟩ := h 3 (by decide) c
  have h1 := hm 1 (by decide)
  have h2 := hm 2 (by decide)
  change d % 3 ≠ 0 at hd
  simp only [c, one_mul] at h1 h2
  rw [Nat.add_mod a d] at h1
  rw [Nat.add_mod a (2*d), Nat.mul_mod 2 d] at h2
  have aux : ∀ x y : Fin 3, y.val ≠ 0 →
      (if (x.val + y.val) % 3 = 0 then (0 : Fin 2) else 1) = (if x.val = 0 then 0 else 1) →
      (if (x.val + (2%3*y.val)%3) % 3 = 0 then (0 : Fin 2) else 1) =
        (if x.val = 0 then 0 else 1) → False := by decide
  exact aux ⟨a%3, by omega⟩ ⟨d%3, by omega⟩ hd h1 h2

def liftColor (χ : ℕ → Fin 2) (n : ℕ) : Fin 3 :=
  ⟨(n + (χ n).val) % 3, Nat.mod_lt _ (by decide)⟩

theorem liftColor_mod {χ : ℕ → Fin 2} {a d : ℕ}
    (h1 : liftColor χ (a + 1*d) = liftColor χ a)
    (h2 : liftColor χ (a + 2*d) = liftColor χ a) : d % 3 = 0 := by
  have e1 := congrArg Fin.val h1
  have e2 := congrArg Fin.val h2
  simp only [liftColor, one_mul] at e1 e2
  rw [Nat.add_mod (a+d), Nat.add_mod a d, Nat.add_mod a (χ a).val] at e1
  rw [Nat.add_mod (a+2*d), Nat.add_mod a (2*d), Nat.mul_mod 2 d, Nat.add_mod a (χ a).val] at e2
  have aux : ∀ x y : Fin 3, ∀ u v w : Fin 2,
      ((x.val+y.val)%3+v.val%3)%3 = (x.val+u.val%3)%3 →
      ((x.val+(2%3*y.val)%3)%3+w.val%3)%3 = (x.val+u.val%3)%3 →
      y.val = 0 := by decide
  exact aux ⟨a%3, by omega⟩ ⟨d%3, by omega⟩ (χ a) (χ (a+d)) (χ (a+2*d)) e1 e2

theorem liftColor_decode {χ : ℕ → Fin 2} {a d j : ℕ}
    (hd : d % 3 = 0) (he : liftColor χ (a+j*d) = liftColor χ a) :
    χ (a+j*d) = χ a := by
  have hj : j*d % 3 = 0 := by rw [Nat.mul_mod, hd, mul_zero]; rfl
  have h := congrArg Fin.val he
  simp only [liftColor] at h
  exact Fin.ext (by omega)

/-- The negative half of Corollary 4.5 works for every binary obstruction. -/
theorem not_three_large_union {E : Set ℕ} (h : ¬ TwoLarge E) :
    ¬ RLarge (offThree ∪ E) 3 := by
  intro h3
  apply h
  intro k hk χ
  obtain ⟨a, d, ha, hd, hmem, hm⟩ := h3 (max 3 k) (by omega) (liftColor χ)
  have hmod := liftColor_mod (hm 1 (by omega)) (hm 2 (by omega))
  have he : d ∈ E := hmem.resolve_left (fun hn => hn hmod)
  exact ⟨a, d, ha, hd, he, fun j hj => liftColor_decode hmod (hm j (by omega))⟩

theorem NilBohrRecurrent.mono {S R : Set ℕ} (h : NilBohrRecurrent S) (hs : S ⊆ R) :
    NilBohrRecurrent R := by
  intro m hm P ε hε
  obtain ⟨d, hd, hdS, ha⟩ := h m hm P ε hε
  exact ⟨d, hd, hs hdS, ha⟩

theorem TwoLarge.mono {S R : Set ℕ} (h : TwoLarge S) (hs : S ⊆ R) : TwoLarge R := by
  intro k hk c
  obtain ⟨a,d,ha,hd,hS,hm⟩ := h k hk c
  exact ⟨a,d,ha,hd,hs hS,hm⟩

/-- Use an actual partition, removing the overlap with the first cell. -/
theorem split_offThree (E : Set ℕ) (hE : ¬ TwoLarge E) :
    Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
    ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) := by
  refine ⟨Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha), ?_, offThree_not_twoLarge,
    fun h => hE (h.mono Set.sdiff_subset)⟩
  ext n
  simp only [Set.mem_union, Set.mem_sdiff]
  tauto

end NilBohr
end

/-! ## FactorArgument -/

/-! # From characteristic factors to arithmetic largeness -/

section
namespace NilBohr
open Set Function TopologicalSpace ProLimits NilSystems

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure FactorMap (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y) : Prop where
  cont : Continuous π
  onto : Surjective π
  intertwine : Semiconj π T R

theorem FactorMap.minimal {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y}
    (h : FactorMap T R π) (hm : ForwardMinimal T) : ForwardMinimal R := by
  intro y W ho hn
  obtain ⟨x, rfl⟩ := h.onto y
  obtain ⟨z, hz⟩ := hn
  obtain ⟨w, rfl⟩ := h.onto z
  obtain ⟨n, hn, hi⟩ := hm x _ (ho.preimage h.cont) ⟨w,hz⟩
  exact ⟨n, hn, by rw [← h.intertwine.iterate_right n x]; exact hi⟩

/-- The maximal factor among inverse limits of members of K. -/
structure MaximalProFactor (K : SystemClass) (T : X ≃ₜ X) (R : Y ≃ₜ Y)
    (π : X → Y) : Prop extends FactorMap T R π where
  pro : IsPro K Y R
  maximal : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
    (Q : Z ≃ₜ Z) (f : X → Z), FactorMap T Q f → IsPro K Z Q →
      ∃ g : Y → Z, FactorMap R Q g ∧ f = g ∘ π

/-- Existence and the qualitative linear characteristic property are kept
separate. Neither assumes the exceptional set bound of Theorem 4.3. -/
def HasMaximalFactors (K : SystemClass) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X), ForwardMinimal T →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (R : Y ≃ₜ Y) (π : X → Y), MaximalProFactor K T R π

def Characteristic (K : SystemClass) : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y), ForwardMinimal T →
    MaximalProFactor K T R π → LinearLifting T π

variable [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
  [Nonempty X] {K : SystemClass} {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y}

/-- Theorem 4.3 for every factor satisfying linear lifting. -/
theorem exceptional_returns (hm : ForwardMinimal T) (h : FactorMap T R π)
    (hl : LinearLifting T π) (U : Set X) (ho : IsOpen U) (ℓ : ℕ) :
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) := by
  let : Nonempty Y := ⟨π (Classical.ofNonempty : X)⟩
  exact exceptional_not_piecewise
    (multipleReturns_image_interior T R π h.cont h.onto h.intertwine hm U ho ℓ)
    (finite_shift_lift T R π h.intertwine hm (h.minimal hm) hl U ho ℓ)

/-- Theorem 4.3 from the qualitative characteristic-factor theorem. -/
theorem theorem43 (hc : Characteristic K) (hm : ForwardMinimal T)
    (h : MaximalProFactor K T R π) (U : Set X) (ho : IsOpen U) (ℓ : ℕ) :
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) :=
  exceptional_returns hm h.toFactorMap (hc _ _ T R π hm h) U ho ℓ

theorem PiecewiseSyndetic.positive {S : Set ℕ} (hS : PiecewiseSyndetic S) :
    PiecewiseSyndetic (S ∩ {n | 0 < n}) := by
  obtain ⟨B,C,⟨b,hb⟩,ht,rfl⟩ := hS
  refine ⟨B ∩ {n | 0 < n}, C, ⟨b, fun a ha => ?_⟩, ht, by ext; simp; tauto⟩
  obtain ⟨i, hi, hi'⟩ := hb a ha
  exact ⟨i, hi, hi', show 0 < a+i by omega⟩

/-- The two cases in the proof of Theorem 1.7(ii). -/
theorem two_cells {S : Set ℕ} (hS : PiecewiseSyndetic S) (hm : ForwardMinimal T)
    (h : FactorMap T R π) (hl : LinearLifting T π)
    (hret : ∀ V : Set Y, IsOpen V → V.Nonempty → ∀ ℓ : ℕ, 0 < ℓ →
      (S ∩ multipleReturns R V ℓ).Nonempty)
    (U : Fin 2 → Set X) (ho : ∀ i, IsClopen (U i))
    (hcov : ∀ x, ∃ i, x ∈ U i) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ i, (S ∩ multipleReturns T (U i) ℓ).Nonempty := by
  by_cases hall : π '' U 0 = univ
  · refine ⟨0, ?_⟩
    by_contra hn
    apply exceptional_returns hm h hl (U 0) (ho 0).isOpen ℓ
    apply hS.positive.mono
    rintro d ⟨hd, hdpos⟩
    rw [hall, interior_univ]
    exact ⟨⟨hdpos, π (Classical.ofNonempty : X), fun _ _ => trivial⟩, fun h' => hn ⟨d,hd,h'⟩⟩
  · let V := (π '' U 0)ᶜ
    have hv : IsOpen V := ((ho 0).isClosed.isCompact.image h.cont).isClosed.isOpen_compl
    have hn : V.Nonempty := Set.nonempty_compl.mpr hall
    obtain ⟨d,hd,hpos,y,hy⟩ := hret V hv hn ℓ hℓ
    obtain ⟨x,rfl⟩ := h.onto y
    refine ⟨1, d, hd, hpos, x, fun j hj => ?_⟩
    obtain ⟨i, hi⟩ := hcov (T^[j*d] x)
    fin_cases i
    · exact False.elim (hy j hj ⟨_, hi, h.intertwine.iterate_right _ x⟩)
    · exact hi

/-- Theorem 1.7(ii) from three distinct structural inputs. -/
theorem twoLarge_of_piecewise (h41 : Theorem41 K) (hex : HasMaximalFactors K)
    (hc : Characteristic K) {S : Set ℕ} (hS : PiecewiseSyndetic S)
    (hrec : NilBohrRecurrent S) : TwoLarge S := by
  apply (twoLarge_iff_clopenRecurrence S).mpr
  intro X _ _ _ _ T hmin
  obtain ⟨Y, top, comp, metr, R, π, h⟩ := hex X T hmin
  let : Nonempty Y := ⟨π (Classical.ofNonempty : X)⟩
  exact two_cells hS hmin h.toFactorMap (hc X Y T R π hmin h)
    (pro_multiple_of_theorem41 h41 hrec Y R h.pro (h.toFactorMap.minimal hmin))

end NilBohr
end

/-! ## Alweiss -/

/-!
# A binary obstruction on the phase set of Alweiss

This file gives a direct proof of the coloring obstruction using squared
circle distances. The recurrence property needed for this construction
is isolated here and proved in the subsequent modules using circle towers.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Filter Topology QuantitativeBohr

/-- Phase restrictions sufficient for the binary obstruction. All finite
partial sums are bounded, so the definition does not depend on the value
of an infinite sum in a nonsummable case. -/
def PhaseSet (α : ℕ → ℝ) : Set ℕ :=
  {d | 0 < d ∧ ∃ (i : ℕ) (z : ℕ → ℤ) (w : ℕ → ℝ),
    (∀ j, (d : ℝ) * α j = w j + (z j : ℝ)) ∧
    |w i + 1 / 100| ≤ 1 / 1000000 ∧
    (∀ j, j ≠ i → |w j| ≤ 1 / 1000000) ∧
    ∀ s : Finset ℕ, ∑ j ∈ s, |w j| ≤ 1 / 32}

/-- The recurrence part of the construction, separated from the coloring. -/
def RecurrenceInput : Prop :=
  ∃ α : ℕ → ℝ, Summable α ∧ NilBohrRecurrent (PhaseSet α)

/-- The energy of a frequency family at an integer time. -/
def value (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' j, integerDistance ((n : ℝ) * α j) ^ 2

/-- The two colors of consecutive energy bands of width 1/10. -/
def color (α : ℕ → ℝ) (n : ℕ) : Fin 2 :=
  ⟨(⌊10 * value α n⌋ % 2).toNat, by omega⟩

theorem value_converges {α : ℕ → ℝ} (hα : Summable α) (n : ℕ) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, integerDistance ((n : ℝ) * α j) ^ 2)
      atTop (𝓝 (value α n)) := by
  have h : Summable (fun j => integerDistance ((n : ℝ) * α j) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hα.mul_left (n : ℝ)).abs
    intro j
    have h₁ := integerDistance_le_half ((n : ℝ) * α j)
    have h₂ := integerDistance_nonneg ((n : ℝ) * α j)
    have h₃ := integerDistance_le_abs ((n : ℝ) * α j)
    nlinarith
  exact h.hasSum.tendsto_sum_nat

theorem phase_shift (a d t : ℕ) (β w : ℝ) (z : ℤ)
    (h : (d : ℝ) * β = w + z) :
    integerDistance (((a + t * d : ℕ) : ℝ) * β) =
      integerDistance ((a : ℝ) * β + (t : ℝ) * w) := by
  rw [show ((a + t * d : ℕ) : ℝ) * β =
      ((a : ℝ) * β + (t : ℝ) * w) + (((t : ℤ) * z : ℤ) : ℝ) by
        push_cast
        linear_combination (t : ℝ) * h]
  exact integerDistance_add_int _ _

theorem consecutive {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ) :
    |value α (a + d) - value α a| ≤ 1 / 32 := by
  obtain ⟨_, _, z, w, h, _, _, hsum⟩ := hd
  apply le_of_tendsto ((value_converges hα (a + d)).sub (value_converges hα a)).abs
  filter_upwards with N
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum ?_).trans (hsum (Finset.range N)))
  intro j _
  have hshift := phase_shift a d 1 (α j) (w j) (z j) (h j)
  simp only [Nat.cast_one, one_mul] at hshift
  rw [hshift]
  simpa only [add_sub_cancel_left] using
    squared_integerDistance_lipschitz ((a : ℝ) * α j + w j) ((a : ℝ) * α j)

theorem equal_band {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ) (hc : color α (a + d) = color α a) :
    ⌊10 * value α (a + d)⌋ = ⌊10 * value α a⌋ := by
  have h := abs_le.mp (consecutive hα hd a)
  have hup : ⌊10 * value α (a + d)⌋ < ⌊10 * value α a⌋ + 2 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith [Int.floor_le (10 * value α (a + d)), Int.lt_floor_add_one (10 * value α a)]
  have hdwn : ⌊10 * value α a⌋ < ⌊10 * value α (a + d)⌋ + 2 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith [Int.floor_le (10 * value α a), Int.lt_floor_add_one (10 * value α (a + d))]
  have hp := congrArg Fin.val hc
  simp only [color] at hp
  omega

/-- Squared distance to the integer lattice is the lower envelope of the
quadratics centered at integers, hence has this upper second difference. -/
theorem curvature (x w : ℝ) :
    integerDistance x ^ 2 - 2 * integerDistance (x + 50 * w) ^ 2 +
      integerDistance (x + 100 * w) ^ 2 ≤ 5000 * w ^ 2 := by
  let z := round (x + 50 * w)
  have h₁ : integerDistance x ^ 2 ≤ (x - (z : ℝ)) ^ 2 := by
    simpa only [integerDistance, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (round_le x z) 2
  have h₂ : integerDistance (x + 100 * w) ^ 2 ≤ (x + 100 * w - (z : ℝ)) ^ 2 := by
    simpa only [integerDistance, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (round_le (x + 100 * w) z) 2
  have hm : integerDistance (x + 50 * w) ^ 2 = (x + 50 * w - (z : ℝ)) ^ 2 :=
    sq_abs _
  rw [hm]
  linarith

/-- As the distinguished coordinate goes round the circle, three samples
fifty steps apart are near an integer, a half-integer and an integer. -/
theorem distinguished (x w : ℝ) (hw : |w + 1 / 100| ≤ 1 / 1000000) :
    ∃ t : ℕ, t < 100 ∧
      integerDistance (x + t * w) ^ 2 -
        2 * integerDistance (x + (t + 50 : ℝ) * w) ^ 2 +
        integerDistance (x + (t + 100 : ℝ) * w) ^ 2 ≤ -(2 / 5) := by
  let t := ⌊100 * Int.fract x⌋₊
  have ht : (t : ℝ) ≤ 100 * Int.fract x :=
    Nat.floor_le (mul_nonneg (by norm_num) (Int.fract_nonneg _))
  have ht' : 100 * Int.fract x < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl : (t : ℝ) < 100 := by linarith [Int.fract_lt_one x]
  refine ⟨t, by exact_mod_cast hl, ?_⟩
  have hw' := abs_le.mp hw
  have htw : |(t : ℝ) * (w + 1 / 100)| ≤ 100 / 1000000 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul hl.le hw (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have htw' := abs_le.mp htw
  have ha : |Int.fract x + t * w - 0| ≤ 1 / 50 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hb : |Int.fract x + (t + 50 : ℝ) * w - (-(1 / 2))| ≤ 1 / 50 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hc : |Int.fract x + (t + 100 : ℝ) * w - (-1)| ≤ 1 / 50 := by
    apply abs_le.mpr
    constructor <;> linarith
  have ha' := (squared_integerDistance_lipschitz _ _).trans ha
  have hb' := (squared_integerDistance_lipschitz _ _).trans hb
  have hc' := (squared_integerDistance_lipschitz _ _).trans hc
  have h0 : integerDistance 0 = 0 := by norm_num [integerDistance]
  have h1 : integerDistance (-1) = 0 := by norm_num [integerDistance]
  have hh : integerDistance (-(1 / 2)) = 1 / 2 := by
    norm_num [integerDistance, round_eq, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num]
  rw [h0] at ha'
  rw [hh] at hb'
  rw [h1] at hc'
  have hshift (v : ℝ) : integerDistance (x + v) = integerDistance (Int.fract x + v) := by
    rw [show x + v = Int.fract x + v + (⌊x⌋ : ℝ) by linarith [Int.fract_add_floor x]]
    exact integerDistance_add_int _ _
  rw [hshift, hshift, hshift]
  linarith [(abs_le.mp ha').2, (abs_le.mp hb').1, (abs_le.mp hc').2]

/-- An upper bound for the contribution of all the small phases. -/
theorem small_curvature (x w : ℝ) (hw : |w| ≤ 1 / 1000000) :
    integerDistance x ^ 2 - 2 * integerDistance (x + 50 * w) ^ 2 +
      integerDistance (x + 100 * w) ^ 2 ≤ |w| := by
  apply (curvature x w).trans
  nlinarith [mul_le_mul_of_nonneg_right hw (abs_nonneg w), abs_nonneg w, sq_abs w]

theorem negative_second_difference {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ) :
    ∃ t : ℕ, t < 100 ∧
      value α (a + t * d) - 2 * value α (a + (t + 50) * d) +
        value α (a + (t + 100) * d) ≤ -(1 / 3) := by
  obtain ⟨_, i, z, w, h, hi, hsmall, hsum⟩ := hd
  obtain ⟨t, ht, hbig⟩ := distinguished ((a : ℝ) * α i) (w i) hi
  refine ⟨t, ht, ?_⟩
  apply le_of_tendsto (((value_converges hα (a + t * d)).sub
    ((value_converges hα (a + (t + 50) * d)).const_mul (2 : ℝ))).add
      (value_converges hα (a + (t + 100) * d)))
  filter_upwards [eventually_gt_atTop i] with N hN
  have hin : i ∈ Finset.range N := Finset.mem_range.mpr hN
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  let f := fun j : ℕ =>
    integerDistance (((a + t * d : ℕ) : ℝ) * α j) ^ 2 -
    2 * integerDistance (((a + (t + 50) * d : ℕ) : ℝ) * α j) ^ 2 +
    integerDistance (((a + (t + 100) * d : ℕ) : ℝ) * α j) ^ 2
  change ∑ j ∈ Finset.range N, f j ≤ _
  have hf (j : ℕ) :
      f j = integerDistance ((a : ℝ) * α j + t * w j) ^ 2 -
        2 * integerDistance ((a : ℝ) * α j + (t + 50 : ℝ) * w j) ^ 2 +
        integerDistance ((a : ℝ) * α j + (t + 100 : ℝ) * w j) ^ 2 := by
    unfold f
    rw [phase_shift a d t _ _ _ (h j), phase_shift a d (t + 50) _ _ _ (h j),
      phase_shift a d (t + 100) _ _ _ (h j)]
    push_cast
    rfl
  have hrest : ∑ j ∈ (Finset.range N).erase i, f j ≤ 1 / 32 := by
    refine (Finset.sum_le_sum ?_).trans (hsum ((Finset.range N).erase i))
    intro j hj
    rw [hf j, add_mul (t : ℝ) 50, add_mul (t : ℝ) 100, ← add_assoc, ← add_assoc]
    exact small_curvature ((a : ℝ) * α j + t * w j) (w j) (hsmall _ (Finset.mem_erase.mp hj).1)
  rw [← Finset.add_sum_erase _ f hin, hf i]
  linarith

/-- No 200-term monochromatic progression has a difference in this phase set. -/
theorem blocks {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ)
    (hc : ∀ j : ℕ, j < 200 → color α (a + j * d) = color α a) : False := by
  have heq (j : ℕ) (hj : j < 200) :
      ⌊10 * value α (a + j * d)⌋ = ⌊10 * value α a⌋ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      refine (equal_band hα hd _ ?_).trans (ih (by omega))
      rw [Nat.add_assoc, ← Nat.succ_mul, hc _ hj, hc _ (by omega)]
  have hband (j : ℕ) (hj : j < 200) :
      (⌊10 * value α a⌋ : ℝ) ≤ 10 * value α (a + j * d) ∧
      10 * value α (a + j * d) < (⌊10 * value α a⌋ : ℝ) + 1 := by
    rw [← heq j hj]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  obtain ⟨t, ht, hneg⟩ := negative_second_difference hα hd a
  linarith [(hband t (by omega)).1, (hband (t + 50) (by omega)).2,
    (hband (t + 100) (by omega)).1]

theorem not_twoLarge {α : ℕ → ℝ} (hα : Summable α) : ¬ TwoLarge (PhaseSet α) := by
  intro h
  obtain ⟨a, d, _, _, hd, hc⟩ := h 200 (by decide) (color α)
  exact blocks hα hd a hc

/-- The exact input needed for the modulo-three construction of Corollary 4.5. -/
theorem seed (h : RecurrenceInput) : ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E := by
  obtain ⟨α, hα, hrec⟩ := h
  exact ⟨PhaseSet α, hrec, not_twoLarge hα⟩

end NilBohr.Alweiss
end
end

/-! ## Odd -/

/-! # The odd-difference construction of Remark 4.6

On the four residue classes modulo four, encode a pair of bits by the
ordered pairs of colors (0,1), (1,2), (0,2), (1,2), respectively. No
color is available on all four residues. Within each parity class a
color determines the original bit, even when the residue changes by two.
-/

section

namespace NilBohr

/-- The complement of the even integers. -/
def offTwo : Set ℕ := {d | d % 2 ≠ 0}

theorem offTwo_syndetic : Syndetic offTwo := by
  refine ⟨1, fun a _ => ?_⟩
  by_cases h : a % 2 = 0
  · exact ⟨1, le_rfl, by change (a + 1) % 2 ≠ 0; omega⟩
  · exact ⟨0, by decide, h⟩

theorem offTwo_not_twoLarge : ¬ TwoLarge offTwo := by
  intro h
  let c : ℕ → Fin 2 := fun n => ⟨n % 2, Nat.mod_lt _ (by decide)⟩
  obtain ⟨a, d, _, _, hd, hmono⟩ := h 2 le_rfl c
  have he := congrArg Fin.val (hmono 1 (by decide))
  change d % 2 ≠ 0 at hd
  simp only [c, one_mul] at he
  omega

namespace OddLift

/-- The allowed colors on a given residue class. -/
def allowed (m : ℕ) (e : Fin 3) : Prop :=
  (m = 0 → e.val ≠ 2) ∧ (m = 2 → e.val ≠ 1) ∧ (m = 1 ∨ m = 3 → e.val ≠ 0)

instance (m : ℕ) (e : Fin 3) : Decidable (allowed m e) := by unfold allowed; infer_instance

def color (χ : ℕ → Fin 2) (n : ℕ) : Fin 3 :=
  if n % 2 = 0 then
    if χ n = 0 then 0 else if n % 4 = 0 then 1 else 2
  else if χ n = 0 then 1 else 2

theorem color_allowed (χ : ℕ → Fin 2) (n : ℕ) : allowed (n % 4) (color χ n) := by
  unfold color
  split_ifs <;> simp only [allowed, Fin.val_zero, Fin.val_one, Fin.val_two] <;> omega

theorem even_step {χ : ℕ → Fin 2} {a d : ℕ}
    (h1 : color χ (a + 1*d) = color χ a)
    (h2 : color χ (a + 2*d) = color χ a)
    (h3 : color χ (a + 3*d) = color χ a) : d % 2 = 0 := by
  have ha := color_allowed χ a
  have h1' := color_allowed χ (a + 1*d)
  have h2' := color_allowed χ (a + 2*d)
  have h3' := color_allowed χ (a + 3*d)
  rw [h1, one_mul, Nat.add_mod a d] at h1'
  rw [h2, Nat.add_mod a (2*d), Nat.mul_mod 2 d] at h2'
  rw [h3, Nat.add_mod a (3*d), Nat.mul_mod 3 d] at h3'
  have aux : ∀ x y : Fin 4, ∀ e : Fin 3,
      allowed x.val e → allowed ((x.val + y.val) % 4) e →
      allowed ((x.val + (2%4*y.val)%4)%4) e →
      allowed ((x.val + (3%4*y.val)%4)%4) e → y.val % 2 = 0 := by decide
  have he := aux ⟨a%4, by omega⟩ ⟨d%4, by omega⟩ (color χ a) ha h1' h2' h3'
  change d % 4 % 2 = 0 at he
  omega

theorem decode {χ : ℕ → Fin 2} {a d j : ℕ}
    (hd : d % 2 = 0) (he : color χ (a + j*d) = color χ a) :
    χ (a + j*d) = χ a := by
  have heven : j*d % 2 = 0 := by rw [Nat.mul_mod, hd, mul_zero]; rfl
  have hp : (a + j*d) % 2 = a % 2 := by omega
  unfold color at he
  rw [hp] at he
  split_ifs at he <;> first | contradiction | omega

end OddLift

/-- Remark 4.6. Adjoining all odd differences to any failure of binary
largeness still leaves a failure of ternary largeness. -/
theorem not_three_large_union_odd {E : Set ℕ} (h : ¬ TwoLarge E) :
    ¬ RLarge (offTwo ∪ E) 3 := by
  intro h3
  apply h
  intro k hk χ
  obtain ⟨a, d, ha, hd, hmem, hm⟩ := h3 (max 4 k) (by omega) (OddLift.color χ)
  have hev := OddLift.even_step (hm 1 (by omega)) (hm 2 (by omega)) (hm 3 (by omega))
  have he : d ∈ E := hmem.resolve_left (fun hn => hn hev)
  exact ⟨a, d, ha, hd, he, fun j hj => OddLift.decode hev (hm j (by omega))⟩

end NilBohr
end

/-! ## NilSystems -/

/-!
# The nilsystem class in Section 4

The class consists of systems conjugate to left translations on compact
quotients by discrete subgroups of finite-dimensional nilpotent real Lie
groups. Connectedness and simple connectedness are not imposed. The two
reverse implications from finite-stage recurrence and the forward theorem
on neighborhoods remain explicit inputs to the final proposition.
-/

section
noncomputable section

namespace NilBohr.NilSystems

open ProLimits TopologicalReturnTimes TopologicalSpace
open scoped Manifold ContDiff

/-- A finite-dimensional nilpotent real Lie group with a discrete cocompact
subgroup and a translating element. No normality of the subgroup is needed. -/
structure Nilrotation where
  E : Type
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [dimension : FiniteDimensional ℝ E]
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [hausdorff : T2Space G]
  [secondCountable : SecondCountableTopology G]
  [charts : ChartedSpace E G]
  [lie : LieGroup 𝓘(ℝ, E) ∞ G]
  [nilpotent : Group.IsNilpotent G]
  Γ : Subgroup G
  [discrete : DiscreteTopology Γ]
  [cocompact : CompactSpace (G ⧸ Γ)]
  g : G

attribute [instance] Nilrotation.norm Nilrotation.space Nilrotation.dimension
  Nilrotation.group Nilrotation.top Nilrotation.hausdorff Nilrotation.secondCountable
  Nilrotation.charts Nilrotation.lie Nilrotation.nilpotent Nilrotation.discrete
  Nilrotation.cocompact

/-- Nilsystems of arbitrary finite nilpotency class, up to conjugacy. -/
def IsNil : SystemClass := fun X _ T =>
  ∃ M : Nilrotation, ∃ e : X ≃ₜ (M.G ⧸ M.Γ), ∀ x, e (T x) = M.g • e x

/-- The return-neighborhood statement for actual nilrotations is equivalent
to the indicated implication for all arithmetically recurrent sets. -/
theorem nil_return_duality :
    Theorem41 IsNil ↔ (∀ S : Set ℕ, NilBohrRecurrent S → Pointwise IsNil S) :=
  theorem41_iff

/-- The finite-stage reverse characterizations may be given by local witnesses.
Each arithmetic neighborhood contains a point return set and a multiple return
set, possibly in different minimal systems. -/
def HasPointModels (K : SystemClass) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP, ∀ ε : ℝ, 0 < ε →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
      K X T ∧ ForwardMinimal T ∧ ∃ (x : X) (U : Set X),
        IsOpen U ∧ x ∈ U ∧ returnTimes T x U ⊆ specialNeighborhood P ε

/-- Local multiple-return models for arithmetic neighborhoods. -/
def HasMultipleModels (K : SystemClass) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP, ∀ ε : ℝ, 0 < ε →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
      K X T ∧ ForwardMinimal T ∧ ∃ (U : Set X) (ℓ : ℕ),
        IsOpen U ∧ U.Nonempty ∧ 0 < ℓ ∧ multipleReturns T U ℓ ⊆ specialNeighborhood P ε

variable {K : SystemClass} {S : Set ℕ}

/-- Reverse implication from a single-stage point model of each arithmetic test. -/
theorem arithmetic_of_pointwise (models : HasPointModels K) (hr : Pointwise K S) :
    NilBohrRecurrent S := by
  intro m hm P ε hε
  obtain ⟨X, t, c, b, n, T, hK, hT, x, U, hU, hx, hsub⟩ := models m hm P ε hε
  obtain ⟨d, hdS, hd, hdU⟩ := hr X T hK hT x U hU hx
  exact ⟨d, hd, hdS, (hsub ⟨hd, hdU⟩).2⟩

/-- Reverse implication from a single-stage multiple model of each arithmetic test. -/
theorem arithmetic_of_multiple (models : HasMultipleModels K) (hr : Multiple K S) :
    NilBohrRecurrent S := by
  intro m hm P ε hε
  obtain ⟨X, t, c, b, n, T, hK, hT, U, ℓ, hU, hx, hℓ, hsub⟩ := models m hm P ε hε
  obtain ⟨d, hdS, hdU⟩ := hr X T hK hT U hU hx ℓ hℓ
  exact ⟨d, hdU.1, hdS, (hsub hdU).2⟩

/-- Proposition 4.2 for Lie nilsystems, conditional on the three indicated
finite-stage neighborhood theorems. -/
theorem nil_proposition_4_2 (h41 : Theorem41 IsNil) (hp : HasPointModels IsNil)
    (hm : HasMultipleModels IsNil) (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) := by
  have hp' : NilBohrRecurrent S ↔ Pointwise IsNil S :=
    ⟨theorem41_iff.mp h41 S, arithmetic_of_pointwise hp⟩
  have hm' : NilBohrRecurrent S ↔ Multiple IsNil S :=
    ⟨multiple_of_theorem41 h41, arithmetic_of_multiple hm⟩
  exact proposition_4_2 hp' (hp'.symm.trans hm')

end NilBohr.NilSystems
end
end

/-! ## Separation -/

/-! # The main implications in Section 4 of arXiv 2610.16605v4

Every outside input is an explicit argument. The proof of the separation
uses only the forward part of the return-neighborhood characterization.
-/

section
namespace NilBohr
open ProLimits NilSystems

theorem Theorems.piecewise_iff (h41 : Theorem41 IsNil)
    (hex : HasMaximalFactors IsNil) (hc : Characteristic IsNil)
    {S : Set ℕ} (hS : PiecewiseSyndetic S) : TwoLarge S ↔ NilBohrRecurrent S :=
  ⟨Theorems.twoLarge_nilBohrRecurrent, twoLarge_of_piecewise h41 hex hc hS⟩

/-- The disproof and the failure of partition regularity use the same set. -/
theorem separation_of_seed {K : SystemClass}
    (h41 : Theorem41 K) (hex : HasMaximalFactors K) (hc : Characteristic K)
    {E : Set ℕ} (hr : NilBohrRecurrent E) (he : ¬ TwoLarge E) :
    TwoLarge (offThree ∪ E) ∧ ¬ RLarge (offThree ∪ E) 3 ∧
    ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
    Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
    ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) := by
  have ht := not_three_large_union he
  exact ⟨twoLarge_of_piecewise h41 hex hc (offThree_syndetic.piecewise.mono
    Set.subset_union_left) (hr.mono Set.subset_union_right), ht,
    fun h => ht (h 3 (by decide)), split_offThree E he⟩

/-- Corollary 4.5, with the external recurrence and structure inputs displayed. -/
theorem Theorems.corollary45 (h41 : Theorem41 IsNil)
    (hex : HasMaximalFactors IsNil) (hc : Characteristic IsNil)
    (ha : Alweiss.RecurrenceInput) : ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 := by
  obtain ⟨E,hr,he⟩ := Alweiss.seed ha
  obtain ⟨h, h', _⟩ := separation_of_seed h41 hex hc hr he
  exact ⟨_, h, h'⟩

/-- A partition into two disjoint cells each failing binary largeness. -/
theorem Theorems.not_partition_regular (h41 : Theorem41 IsNil)
    (hex : HasMaximalFactors IsNil) (hc : Characteristic IsNil)
    (ha : Alweiss.RecurrenceInput) :
    ∃ A B : Set ℕ, Disjoint A B ∧ TwoLarge (A ∪ B) ∧ ¬ TwoLarge A ∧ ¬ TwoLarge B := by
  obtain ⟨E,hr,he⟩ := Alweiss.seed ha
  obtain ⟨h, _, _, hd, hu, hA, hB⟩ := separation_of_seed h41 hex hc hr he
  exact ⟨_, _, hd, hu.symm ▸ h, hA, hB⟩

theorem Theorems.odd_variant (h41 : Theorem41 IsNil)
    (hex : HasMaximalFactors IsNil) (hc : Characteristic IsNil)
    {E : Set ℕ} (hr : NilBohrRecurrent E) (he : ¬ TwoLarge E) :
    TwoLarge (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 :=
  ⟨twoLarge_of_piecewise h41 hex hc (offTwo_syndetic.piecewise.mono
    Set.subset_union_left) (hr.mono Set.subset_union_right), not_three_large_union_odd he⟩

end NilBohr
end

/-! ## AlweissPrefix -/

/-!
# Passing from uniform finite phase tests to a single Alweiss example

Each stage keeps the previous frequencies fixed and chooses finitely many
new ones under a prescribed geometric bound. A stage handles all test
families of bounded size and syntactic complexity, with coefficients in
a bounded box. This file proves the infinite passage including the common
choice of frequencies for uncountably many real test families.

The finite extension estimate `PrefixInput` is an explicit hypothesis.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Finset

/-- An integer bound on every real coefficient and every exponent in a test. -/
def complexity : SpecialGP → ℕ
  | .atom a k _ => max ⌈|a|⌉₊ k
  | .nest a k _ P => max ⌈|a|⌉₊ (k + complexity P)

/-- Only the indices strictly below `len` are fixed. `cut` bounds witness times. -/
structure Prefix where
  len : ℕ
  cut : ℕ
  freq : ℕ → ℝ

def Prefix.Extends (s t : Prefix) : Prop :=
  s.len < t.len ∧ s.cut ≤ t.cut ∧
  (∀ j, j < s.len → t.freq j = s.freq j) ∧
  ∀ j, s.len ≤ j → j < t.len →
    ((s.cut : ℝ) + 1) * |t.freq j| ≤ (1 / 2 : ℝ) ^ j / 1000000

theorem Prefix.Extends.trans {s t u : Prefix} (h : s.Extends t) (g : t.Extends u) :
    s.Extends u := by
  refine ⟨h.1.trans g.1, h.2.1.trans g.2.1, ?_, ?_⟩
  · intro j hj
    rw [g.2.2.1 j (hj.trans h.1), h.2.2.1 j hj]
  · intro j hs hu
    by_cases ht : j < t.len
    · rw [g.2.2.1 j ht]
      exact h.2.2.2 j hs ht
    · refine le_trans ?_ (g.2.2.2 j (le_of_not_gt ht) hu)
      exact mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr h.2.1) _) (abs_nonneg _)

/-- A single finite test, including enough slack in the sum for the tail. -/
def Prefix.Good (s : Prefix) (d : ℕ) : Prop :=
  0 < d ∧ d ≤ s.cut ∧ ∃ (i : ℕ) (z : ℕ → ℤ) (w : ℕ → ℝ), i < s.len ∧
    (∀ j, j < s.len → (d : ℝ) * s.freq j = w j + (z j : ℝ)) ∧
    |w i + 1 / 100| ≤ 1 / 1000000 ∧
    (∀ j, j < s.len → j ≠ i → |w j| ≤ 1 / 1000000) ∧
    ∑ j ∈ range s.len, |w j| ≤ 1 / 40

/-- Uniformity is only required on a bounded coefficient box. -/
def Prefix.Hits (s : Prefix) (k : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
    ∃ d : ℕ, s.Good d ∧
      ∀ i, integerDistance ((P i).eval (d : ℝ)) < 1 / ((k : ℝ) + 1)

/-- Finite extension estimate. Only finitely many phase coordinates and a
finite interval of witness times occur in each conclusion. No infinite
frequency family or binary coloring is postulated. -/
def PrefixInput : Prop :=
  ∀ (s : Prefix) (k : ℕ), ∃ t : Prefix, s.Extends t ∧ t.Hits k

def emptyPrefix : Prefix := ⟨0, 0, fun _ => 0⟩

theorem exists_tower (h : PrefixInput) : ∃ p : ℕ → Prefix,
    p 0 = emptyPrefix ∧
    (∀ n, (p n).Extends (p (n + 1)) ∧ (p (n + 1)).Hits n) := by
  choose next hn using h
  let p : ℕ → Prefix := Nat.rec emptyPrefix (fun n s => next s n)
  exact ⟨p, rfl, fun n => hn (p n) n⟩

theorem tower_extends {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {a b : ℕ} (hab : a < b) : (p a).Extends (p b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | heq
    · exact (ih hlt).trans (h b)
    · subst b
      exact h a

def diagonal (p : ℕ → Prefix) (j : ℕ) := (p (j + 1)).freq j

theorem tower_long {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1))) (n : ℕ) :
    n ≤ (p n).len := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h n).1)

theorem diagonal_agrees {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {n j : ℕ} (hj : j < (p n).len) : diagonal p j = (p n).freq j := by
  unfold diagonal
  rcases lt_trichotomy n (j + 1) with hlt | heq | hgt
  · exact (tower_extends h hlt).2.2.1 j hj
  · rw [heq]
  · exact ((tower_extends h hgt).2.2.1 j (tower_long h (j + 1))).symm

theorem diagonal_control {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {n j : ℕ} (hj : (p n).len ≤ j) :
    (((p n).cut : ℝ) + 1) * |diagonal p j| ≤ (1 / 2 : ℝ) ^ j / 1000000 := by
  have hlt : n < j + 1 := Nat.lt_succ_of_le ((tower_long h n).trans hj)
  exact (tower_extends h hlt).2.2.2 j hj (tower_long h (j + 1))

theorem diagonal_summable {p : ℕ → Prefix} (hp : p 0 = emptyPrefix)
    (h : ∀ n, (p n).Extends (p (n + 1))) : Summable (diagonal p) := by
  apply summable_geometric_two.of_norm_bounded
  intro j
  have hj := diagonal_control h (n := 0) (j := j) (by rw [hp]; exact Nat.zero_le _)
  rw [hp] at hj
  simp only [emptyPrefix, Nat.cast_zero, zero_add, one_mul] at hj
  rw [Real.norm_eq_abs]
  exact hj.trans (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity])

theorem good_persists {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {n d : ℕ} (hd : (p n).Good d) : d ∈ PhaseSet (diagonal p) := by
  obtain ⟨hd, hcut, i, z, w, hi, he, hbig, hsmall, hsum⟩ := hd
  let s := p n
  let u (j : ℕ) : ℝ := if j < s.len then w j else (d : ℝ) * diagonal p j
  have htail (j : ℕ) (hj : ¬ j < s.len) :
      |u j| ≤ (1 / 2 : ℝ) ^ j / 1000000 := by
    simp only [u, ite_eq_right hj, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ d from Nat.cast_nonneg _)]
    refine le_trans ?_ (diagonal_control h (n := n) (le_of_not_gt hj))
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (show (d : ℝ) ≤ (p n).cut from Nat.cast_le.mpr hcut).trans (by linarith)
  refine ⟨hd, i, fun j => if j < s.len then z j else 0, u, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j < s.len
    · simp only [u, ite_eq_left hj]
      rw [diagonal_agrees h (n := n) hj]
      exact he _ hj
    · simp [u, hj]
  · simpa only [u, ite_eq_left (show i < s.len from hi)] using hbig
  · intro j hji
    by_cases hj : j < s.len
    · simpa only [u, ite_eq_left hj] using hsmall j hj hji
    · exact (htail j hj).trans (div_le_div_of_nonneg_right
        (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num))
  · intro t
    have hp : ∑ j ∈ t.filter (fun j => j < s.len), |u j| ≤ 1 / 40 := by
      refine le_trans (b := ∑ j ∈ t.filter (fun j => j < s.len), |w j|) ?_ ?_
      · apply le_of_eq
        exact sum_congr rfl fun j hj => by rw [show u j = w j from ite_eq_left (mem_filter.mp hj).2]
      · refine le_trans ?_ hsum
        exact sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_range.mpr (mem_filter.mp hj).2) (fun _ _ _ => abs_nonneg _)
    have ht : ∑ j ∈ t.filter (fun j => ¬ j < s.len), |u j| ≤ 2 / 1000000 := by
      refine (sum_le_sum fun j hj => htail j (mem_filter.mp hj).2).trans ?_
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
        tsum_geometric_two
    rw [← Finset.sum_filter_add_sum_filter_not t (fun j => j < s.len)]
    linarith

/-- Diagonalization from bounded finite tests. The stage for a given test
is chosen after its coefficients, the family and the error have been fixed. -/
theorem fromPrefix (h : PrefixInput) : RecurrenceInput := by
  obtain ⟨p, hp, hs⟩ := exists_tower h
  have he := fun n => (hs n).1
  refine ⟨diagonal p, diagonal_summable hp he, ?_⟩
  intro m hm P ε hε
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt hε
  let k := max b (max m (univ.sup fun i => complexity (P i)))
  have hmk : m ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk (i : Fin m) : complexity (P i) ≤ k :=
    (Finset.le_sup (f := fun j => complexity (P j)) (mem_univ i)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨d, hd, htest⟩ := (hs k).2 m hm hmk P hk
  refine ⟨d, hd.1, good_persists he hd, fun i => (htest i).trans_le ?_⟩
  refine le_trans ?_ hb.le
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (show b ≤ k from le_max_left _ _)) _)

end NilBohr.Alweiss
end
end

/-! ## AlweissJoining -/

/-!
# A compact abelian rotation joined to a minimal system

The return fiber is a closed subgroup. The quotient rotation is a
continuous image of the original system, with the image allowed to be a
proper subset of the quotient when the rotation vector is not minimal.
The proof does not assume that the original system is distal.
-/

section
noncomputable section
namespace NilBohr.Alweiss
open ClopenCorrespondence Set Function Topology

variable {X A : Type} [TopologicalSpace X]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

def joint (T : X ≃ₜ X) (a : A) := T.prodCongr (Homeomorph.addRight a)

def translate (u : A) (p : X × A) := (p.1, p.2 + u)

theorem translate_cont (u : A) : Continuous (translate (X := X) u) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

theorem joint_iterate (T : X ≃ₜ X) (a : A) (x : X) (u : A) (n : ℕ) :
    (joint T a)^[n] (x, u) = (T^[n] x, u + n • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply', succ_nsmul, ← add_assoc]
    rfl

/-- Vertical translations preserving the entire minimal subset. -/
def stabilizer (M : Set (X × A)) : AddSubgroup A where
  carrier := {u | ∀ x y, (x,y) ∈ M ↔ (x,y+u) ∈ M}
  add_mem' := by
    intro u v hu hv x y
    rw [← add_assoc]
    exact (hu x y).trans (hv x (y + u))
  zero_mem' := fun x y => by simp
  neg_mem' := by
    intro u hu x y
    simpa only [neg_add_cancel_right] using (hu x (y + -u)).symm

variable [CompactSpace X] [T2Space X] [CompactSpace A]

/-- A minimal subset of the product projects onto the base. Its vertical
fibers are exactly the cosets of one closed subgroup. -/
theorem joint_fiber (T : X ≃ₜ X) (hT : ForwardMinimal T) (a : A) (x : X) :
    ∃ (H : AddSubgroup A) (π : X → A ⧸ H), IsClosed (H : Set A) ∧ Continuous π ∧
      (∀ y, π (T y) = π y + (a : A ⧸ H)) ∧
      ∀ b ∈ H, (x, b) ∈ closure (range fun n : ℕ => (T^[n+1] x, (n+1) • a)) := by
  let F := joint T a
  obtain ⟨M, _, hc, hne, hf, hmin⟩ := minimal_closed_subset F univ isClosed_univ
    ⟨(x,0), mem_univ _⟩ (mapsTo_univ _ _)
  have honto : ∀ y : X, ∃ u : A, (y,u) ∈ M := by
    intro y
    obtain ⟨⟨z,v⟩, hz⟩ := hne
    have hm : y ∈ Prod.fst '' M := by
      by_contra hy
      obtain ⟨n, _, hn⟩ := hT z _ (hc.isCompact.image continuous_fst).isClosed.isOpen_compl ⟨y,hy⟩
      refine hn ⟨F^[n] (z,v), hf.iterate n hz, ?_⟩
      rw [show F = joint T a from rfl, joint_iterate]
    obtain ⟨⟨_,u⟩, hu, rfl⟩ := hm
    exact ⟨u,hu⟩
  have htrans (u : A) (y : X) (v : A) (hv : (y,v) ∈ M) (hv' : (y,v+u) ∈ M) :
      ∀ z w, (z,w) ∈ M → (z,w+u) ∈ M := by
    have hEq : M ∩ (translate u ⁻¹' M) = M := by
      refine hmin _ (hc.inter (hc.preimage (translate_cont u))) ⟨(y,v),hv,hv'⟩ ?_ inter_subset_left
      rintro ⟨z,w⟩ ⟨hz, hw⟩
      refine ⟨hf hz, ?_⟩
      change (T z, w + a + u) ∈ M
      rw [add_right_comm]
      exact hf hw
    intro z w hzw
    exact (show (z,w) ∈ M ∩ (translate u ⁻¹' M) by rw [hEq]; exact hzw).2
  let H := stabilizer M
  have hdiff (y : X) (u v : A) (hu : (y,u) ∈ M) (hv : (y,v) ∈ M) : u - v ∈ H := by
    intro z w
    constructor
    · exact htrans (u - v) y v hv (by simpa using hu) z w
    · intro hw
      have hsub := htrans (v - u) y u hu (by simpa using hv) z (w + (u-v)) hw
      rwa [show w + (u - v) + (v - u) = w by abel] at hsub
  choose g hg using honto
  have hclosed : IsClosed (H : Set A) := by
    have heq : (H : Set A) = (fun b => (x, g x + b)) ⁻¹' M := by
      ext b
      constructor
      · intro hb
        exact (hb x (g x)).mp (hg x)
      · intro hb
        simpa using hdiff x (g x + b) (g x) hb (hg x)
    rw [heq]
    exact hc.preimage (continuous_const.prodMk (continuous_const.add continuous_id))
  let π (y : X) := (g y : A ⧸ H)
  have hπ (y : X) (u : A) (hu : (y,u) ∈ M) : π y = (u : A ⧸ H) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (hdiff _ _ _ (hg y) hu)
  have hcont : Continuous π := by
    let : CompactSpace M := isCompact_iff_compactSpace.mp hc.isCompact
    let p : M → X := fun z => z.val.1
    have hp : Continuous p := continuous_fst.comp continuous_subtype_val
    have hsurj : Surjective p := fun y => ⟨⟨(y,g y), hg y⟩,rfl⟩
    apply (hp.isClosedMap.isQuotientMap hp hsurj).continuous_iff.mpr
    have heq : π ∘ p = fun z : M => (z.val.2 : A ⧸ H) := funext fun z => hπ _ _ z.prop
    rw [heq]
    exact QuotientAddGroup.continuous_mk.comp (continuous_snd.comp continuous_subtype_val)
  refine ⟨H, π, hclosed, hcont, ?_, ?_⟩
  · intro y
    rw [hπ (T y) (g y + a) (hf (hg y)), QuotientAddGroup.mk_add]
  · intro b hb
    have hmem : (x,g x + b) ∈ M := (hb x _).mp (hg x)
    have hclosure : closure (range fun n : ℕ => F^[n+1] (x,g x)) = M := by
      refine hmin _ isClosed_closure (range_nonempty _).closure
        (positive_orbit_invariant _ _) (closure_minimal ?_ hc)
      rintro _ ⟨n,rfl⟩
      exact hf.iterate _ (hg x)
    have horb : (x,g x + b) ∈ closure (range fun n : ℕ => F^[n+1] (x,g x)) := by
      rwa [hclosure]
    have hmap : MapsTo (translate (-g x)) (range fun n : ℕ => F^[n+1] (x,g x))
        (range fun n : ℕ => (T^[n+1] x, (n+1) • a)) := by
      rintro _ ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      dsimp only
      rw [show F = joint T a from rfl, joint_iterate]
      simp [translate, add_right_comm]
    simpa [translate, add_right_comm] using (hmap.closure (translate_cont _)) horb

end NilBohr.Alweiss
end
end

/-! ## ArithmeticFilter -/

/-!
# Simultaneous approximation of integral rounding expressions

A set belongs to the arithmetic filter exactly when it contains a basic
special-generalized-polynomial neighborhood of zero. The integer corrections
used below are finite signed sums of constants and rounded special generalized
polynomials. Multiplication by an ordinary polynomial with zero constant term
can be rounded back into that class with an error tending to zero along the
filter.
-/

section
noncomputable section

namespace NilBohr.Arithmetic

open Filter Polynomial
open scoped Topology

/-- The filter generated by simultaneous approximation conditions of Definition 1.6. -/
def arithmeticFilter : Filter ℕ where
  sets := {U | ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP,
    ∃ ε : ℝ, 0 < ε ∧ specialNeighborhood P ε ⊆ U}
  univ_sets := ⟨1, by decide, fun _ => .atom 0 1 (by decide), 1, one_pos, Set.subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨m, hm, P, ε, hε, hsub⟩ h
    exact ⟨m, hm, P, ε, hε, hsub.trans h⟩
  inter_sets := by
    rintro _ _ ⟨m, hm, P, ε, hε, hp⟩ ⟨n, _, Q, δ, hδ, hq⟩
    let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
    let R : Fin (m+n) → SpecialGP := fun i => Sum.elim P Q (e.symm i)
    refine ⟨m+n, by omega, R, min ε δ, lt_min hε hδ, ?_⟩
    intro d hd
    refine ⟨hp ⟨hd.1, fun i => ?_⟩, hq ⟨hd.1, fun i => ?_⟩⟩
    · simpa only [R, Equiv.symm_apply_apply, Sum.elim_inl] using
        (lt_min_iff.mp (hd.2 (e (.inl i)))).1
    · simpa only [R, Equiv.symm_apply_apply, Sum.elim_inr] using
        (lt_min_iff.mp (hd.2 (e (.inr i)))).2

theorem mem_arithmeticFilter {U : Set ℕ} :
    U ∈ arithmeticFilter ↔ ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP,
      ∃ ε : ℝ, 0 < ε ∧ specialNeighborhood P ε ⊆ U := Iff.rfl

theorem eventually_pos : ∀ᶠ d in arithmeticFilter, 0 < d :=
  mem_arithmeticFilter.mpr ⟨1, by decide, fun _ => .atom 0 1 (by decide),
    1, one_pos, fun _ h => h.1⟩

/-- Continuity of the orbit map at zero for the arithmetic filter gives
the neighborhood containment in Theorem 4.1. -/
theorem hasSpecialReturnNeighborhoods_of_tendsto {X : Type*} [TopologicalSpace X]
    {T : X → X} {x : X}
    (h : Tendsto (fun d => T^[d] x) arithmeticFilter (𝓝 x)) :
    TopologicalReturnTimes.HasSpecialReturnNeighborhoods T x := by
  intro U hU hx
  exact mem_arithmeticFilter.mp (eventually_pos.and (h.eventually (hU.eventually_mem hx)))

/-- Each signed residual tends to zero by a single coordinate test. -/
theorem special_residual (P : SpecialGP) :
    Tendsto (fun d : ℕ => P.eval d - (round (P.eval d) : ℝ)) arithmeticFilter (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  apply mem_arithmeticFilter.mpr
  refine ⟨1, by decide, fun _ => P, ε, hε, ?_⟩
  intro d hd
  simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, integerDistance] using hd.2 0

/-- Finite signed sums of rounded special expressions and the constant one. -/
inductive Span : (ℕ → ℝ) → Prop where
  | zero : Span (fun _ => 0)
  | one : Span (fun _ => 1)
  | rounded (P : SpecialGP) : Span (fun d => (round (P.eval d) : ℝ))
  | add {x y : ℕ → ℝ} (hx : Span x) (hy : Span y) : Span (fun d => x d + y d)
  | neg {x : ℕ → ℝ} (hx : Span x) : Span (fun d => - x d)

theorem Span.integral {x : ℕ → ℝ} (hx : Span x) (d : ℕ) : ∃ z : ℤ, (z : ℝ) = x d := by
  induction hx with
  | zero => exact ⟨0, Int.cast_zero⟩
  | one => exact ⟨1, Int.cast_one⟩
  | rounded P => exact ⟨_, rfl⟩
  | add _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ik
    exact ⟨a + b, by rw [Int.cast_add, ha, hb]⟩
  | neg _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨-a, by rw [Int.cast_neg, ha]⟩

/-- A real sequence with a small error after adding a member of the span. -/
def Correctable (x : ℕ → ℝ) : Prop :=
  ∃ z : ℕ → ℝ, Span z ∧ Tendsto (fun d => x d + z d) arithmeticFilter (𝓝 0)

namespace Correctable

theorem zero : Correctable (fun _ => 0) :=
  ⟨_, .zero, by simp only [add_zero]; exact tendsto_const_nhds⟩

theorem add {x y : ℕ → ℝ} (hx : Correctable x) (hy : Correctable y) :
    Correctable (fun d => x d + y d) := by
  obtain ⟨z, hz, ht⟩ := hx
  obtain ⟨w, hw, hu⟩ := hy
  refine ⟨_, hz.add hw, ?_⟩
  simpa only [add_add_add_comm (x _) (z _) (y _) (w _), add_zero] using ht.add hu

theorem neg {x : ℕ → ℝ} (hx : Correctable x) :
    Correctable (fun d => -x d) := by
  obtain ⟨z, hz, ht⟩ := hx
  refine ⟨_, hz.neg, ?_⟩
  simpa only [neg_add, neg_zero] using ht.neg

theorem sum {ι : Type*} (s : Finset ι) (x : ι → ℕ → ℝ)
    (hx : ∀ i ∈ s, Correctable (x i)) :
    Correctable (fun d => ∑ i ∈ s, x i d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

theorem eval (P : SpecialGP) : Correctable (fun d => P.eval d) := by
  refine ⟨_, (Span.rounded P).neg, ?_⟩
  simpa only [sub_eq_add_neg] using special_residual P

theorem monomial_mul_span (a : ℝ) (w : ℕ) (hw : 0 < w) {z : ℕ → ℝ} (hz : Span z) :
    Correctable (fun d => a * (d : ℝ) ^ w * z d) := by
  induction hz with
  | zero => simpa only [mul_zero] using zero
  | one => simpa only [mul_one, SpecialGP.eval] using eval (.atom a w hw)
  | rounded P => exact eval (.nest a w hw P)
  | add _ _ ih ik => simpa only [mul_add] using ih.add ik
  | neg _ ih => simpa only [mul_neg] using ih.neg

theorem polynomial_mul_span (p : ℝ[X]) (hp : p.eval 0 = 0)
    {z : ℕ → ℝ} (hz : Span z) :
    Correctable (fun d => p.eval (d : ℝ) * z d) := by
  have hc : p.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero p).trans hp
  simp only [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply sum _ (fun i d => p.coeff i * (d : ℝ) ^ i * z d)
  intro i _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [hc, zero_mul]
    exact zero
  · exact monomial_mul_span _ _ hi hz

end Correctable

end NilBohr.Arithmetic
end
end

/-! ## TriangularReturns -/

/-!
# Polynomial returns on the unitriangular quotient

Right multiplication by a matrix of integer corrections reduces an arbitrary
polynomial unitriangular orbit based at the identity to an orbit converging
to the identity along the arithmetic filter. This proves the neighborhood
containment directly for continuous observables on the quotient. Neither
minimality nor the general nilsystem characterization is used.
-/

section
noncomputable section

namespace NilBohr.TriangularReturns

open Arithmetic WeightedMatrices PolynomialRounding SizeFunction WeightedInverse
open Filter Polynomial Matrix
open scoped Topology

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Each scalar entry has a polynomial expression on the nonnegative integers. -/
def PolynomialEntries (A : ℕ → Mat n) : Prop :=
  ∀ i j, ∃ p : ℝ[X], ∀ d : ℕ, A d i j = p.eval (d : ℝ)

/-- The off-diagonal contribution of a row can be corrected using only
the previously available rounded special expressions. -/
theorem row_correctable {A C : ℕ → Mat n} (hA : PolynomialEntries A)
    (h0 : A 0 = 1) (hC : ∀ i j, Span (fun d => C d i j)) (i j : Fin n) :
    Correctable (fun d => (A d * C d) i j - C d i j) := by
  have heq : (fun d => (A d * C d) i j - C d i j) =
      (fun d => ∑ k, (A d i k - (1 : Mat n) i k) * C d k j) := by
    funext d
    change _ = ((A d - 1) * C d) i j
    rw [sub_mul, one_mul, Matrix.sub_apply]
  rw [heq]
  apply Correctable.sum _ (fun k d => (A d i k - (1 : Mat n) i k) * C d k j)
  intro k _
  obtain ⟨p, hp⟩ := hA i k
  have hp0 : p.eval 0 = (1 : Mat n) i k := by
    simpa only [h0, Nat.cast_zero] using (hp 0).symm
  have hz : (p - Polynomial.C ((1 : Mat n) i k)).eval 0 = 0 := by
    simp only [eval_sub, eval_C, hp0, sub_self]
  simpa only [hp, eval_sub, eval_C] using
    Correctable.polynomial_mul_span _ hz (hC k j)

/-- A single global sequence of integral right corrections works for every
entry. The induction runs from the bottom row to the top row. -/
theorem exists_corrections {A : ℕ → Mat n} (hA : PolynomialEntries A)
    (hu : ∀ d, UnitUpper (A d)) (h0 : A 0 = 1) :
    ∃ C : ℕ → Mat n, (∀ d, UnitUpper (C d)) ∧ (∀ d, IntegralMatrix (C d)) ∧
      Tendsto (fun d => A d * C d) arithmeticFilter (𝓝 1) := by
  have stage : ∀ g : ℕ, ∃ C : ℕ → Mat n, (∀ d, UnitUpper (C d)) ∧
      (∀ i j, Span (fun d => C d i j)) ∧
      ∀ i j : Fin n, n ≤ i.val + g → i < j →
        Tendsto (fun d => (A d * C d) i j) arithmeticFilter (𝓝 0) := by
    intro g
    induction g with
    | zero =>
      refine ⟨fun _ => 1, fun _ => unitUpper_one, ?_, ?_⟩
      · intro i j
        by_cases h : i = j
        · simp only [Matrix.one_apply, ite_eq_left h]
          exact .one
        · simp only [Matrix.one_apply, ite_eq_right h]
          exact .zero
      · intro i j hi
        have := i.isLt
        omega
    | succ g ih =>
      obtain ⟨C, hc, hs, ht⟩ := ih
      have hex : ∀ i j : Fin n, ∃ z : ℕ → ℝ, Span z ∧
          Tendsto (fun d => ((A d * C d) i j - C d i j) + z d)
            arithmeticFilter (𝓝 0) := fun i j => row_correctable hA h0 hs i j
      choose z hz hconv using hex
      let D : ℕ → Mat n := fun d i j =>
        if i.val + (g+1) = n ∧ i < j then z i j d else C d i j
      refine ⟨D, ?_, ?_, ?_⟩
      · intro d
        constructor
        · intro i j hji
          simpa only [D, ite_eq_right (show ¬ (i.val + (g+1) = n ∧ i < j)
            from fun h => lt_asymm h.2 hji)] using (hc d).1 i j hji
        · intro i
          simp [D, (hc d).2 i]
      · intro i j
        by_cases h : i.val + (g+1) = n ∧ i < j
        · simp only [D, ite_eq_left h]
          exact hz i j
        · simp only [D, ite_eq_right h]
          exact hs i j
      · intro i j hrow hij
        have split (d : ℕ) : (A d * D d) i j - D d i j = (A d * C d) i j - C d i j := by
          apply mul_entry_sub_eq _ _ _ (hu d)
          intro k hik
          have hv : i.val < k.val := hik
          have hn : k.val + (g+1) ≠ n := by omega
          simp [D, hn]
        by_cases he : i.val + (g+1) = n
        · have heq : (fun d => (A d * D d) i j) =
              fun d => ((A d * C d) i j - C d i j) + z i j d := by
            funext d
            rw [← split d, show D d i j = z i j d from ite_eq_left ⟨he, hij⟩, sub_add_cancel]
          rw [heq]
          exact hconv i j
        · have heq : (fun d => (A d * D d) i j) = fun d => (A d * C d) i j := by
            funext d
            have h := split d
            rw [show D d i j = C d i j from ite_eq_right (fun h => he h.1)] at h
            linarith [h]
          rw [heq]
          exact ht i j (by omega) hij
  obtain ⟨C, hc, hs, ht⟩ := stage n
  refine ⟨C, hc, fun d i j => (hs i j).integral d, ?_⟩
  change Tendsto (fun d i j => (A d * C d) i j) arithmeticFilter
    (𝓝 (fun i j => (1 : Mat n) i j))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hu' (d : ℕ) := unitUpper_mul _ _ (hu d) (hc d)
  rcases lt_trichotomy i j with h | rfl | h
  · simpa only [Matrix.one_apply, ite_eq_right h.ne] using ht i j (by omega) h
  · simp only [fun d => (hu' d).2 i, Matrix.one_apply, ite_true]
    exact tendsto_const_nhds
  · simp only [fun d => (hu' d).1 i j h, Matrix.one_apply, ite_eq_right h.ne']
    exact tendsto_const_nhds

/-- Products of polynomial sequences have polynomial entries. -/
theorem PolynomialEntries.mul {A B : ℕ → Mat n}
    (hA : PolynomialEntries A) (hB : PolynomialEntries B) :
    PolynomialEntries (fun d => A d * B d) := by
  choose p hp using hA
  choose q hq using hB
  intro i j
  refine ⟨∑ k, p i k * q k j, fun d => ?_⟩
  simp only [Matrix.mul_apply, hp, hq, Polynomial.eval_finsetSum, eval_mul]

theorem polynomialEntries_const (B : Mat n) : PolynomialEntries (fun _ => B) :=
  fun i j => ⟨Polynomial.C (B i j), fun _ => (eval_C).symm⟩

theorem unitUpper_pow (B : Mat n) (hB : UnitUpper B) (k : ℕ) : UnitUpper (B ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact unitUpper_one
  | succ k ih => rw [pow_succ]; exact unitUpper_mul _ _ ih hB

/-- The binomial series for a unipotent matrix terminates after the
ambient dimension, uniformly in the exponent. -/
theorem power_formula (B : Mat n) (hB : UnitUpper B) (d : ℕ) :
    B ^ d = ∑ k ∈ Finset.range n, d.choose k • (B - 1) ^ k := by
  let N := B - 1
  have hn : N ^ n = 0 := by
    apply strict_upper_pow_dimension_eq_zero
    intro i j h
    rw [show N = -(1-B) from (neg_sub _ _).symm, Matrix.neg_apply,
      one_sub_strictUpper B hB i j h, neg_zero]
  have he : B ^ d = ∑ k ∈ Finset.range (d+1), d.choose k • N ^ k := by
    calc
      B ^ d = (N + 1) ^ d := by simp [N]
      _ = _ := by
        rw [(Commute.one_right N).add_pow]
        apply Finset.sum_congr rfl
        intro k _
        rw [one_pow, mul_one, nsmul_eq_mul, Nat.cast_comm]
  rw [he]
  rcases le_total (d+1) n with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    have hdk : d < k := by simp only [Finset.mem_range] at hk; omega
    rw [Nat.choose_eq_zero_of_lt hdk, zero_smul]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    have hnk : n ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    rw [pow_eq_zero_of_le hnk hn, smul_zero]

/-- All nonnegative powers of a real unitriangular matrix are described
entrywise by ordinary real polynomials. -/
theorem polynomialEntries_pow (B : Mat n) (hB : UnitUpper B) :
    PolynomialEntries (fun d => B ^ d) := by
  intro i j
  refine ⟨∑ k ∈ Finset.range n, descPochhammer ℝ k *
      Polynomial.C ((k.factorial : ℝ)⁻¹) * Polynomial.C (((B - 1) ^ k) i j), fun d => ?_⟩
  change (B ^ d) i j = _
  rw [power_formula B hB d, Matrix.sum_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_choose_eq_descPochhammer_div,
      eval_mul, eval_mul, eval_C, eval_C, div_eq_mul_inv]

/-- The orbit projected to the integer quotient converges to its basepoint
along the arithmetic filter. The map q can be the quotient map itself,
or any continuous map that identifies lattice translates. -/
theorem tendsto_projection {Y : Type*} [TopologicalSpace Y] {A : ℕ → Mat n}
    (hA : PolynomialEntries A) (hu : ∀ d, UnitUpper (A d)) (h0 : A 0 = 1)
    (q : Unitriangular n → Y) (hq : Continuous q)
    (hinv : ∀ (B : Mat n) (hB : UnitUpper B) (C : Lattice n),
      q ⟨B * C.val, unitUpper_mul _ _ hB C.property.1⟩ = q ⟨B, hB⟩) :
    Tendsto (fun d => q ⟨A d, hu d⟩) arithmeticFilter (𝓝 (q ⟨1, unitUpper_one⟩)) := by
  obtain ⟨C, hc, hi, ht⟩ := exists_corrections hA hu h0
  let r : ℕ → Unitriangular n := fun d => ⟨A d * C d, unitUpper_mul _ _ (hu d) (hc d)⟩
  have hr : Tendsto r arithmeticFilter (𝓝 (⟨1, unitUpper_one⟩ : Unitriangular n)) :=
    tendsto_subtype_rng.mpr ht
  apply (hq.continuousAt.tendsto.comp hr).congr'
  exact Eventually.of_forall fun d => hinv _ (hu d) ⟨C d, hc d, hi d⟩

/-- A continuous map from the real unitriangular group, constant on right
lattice cosets, carries left translations to a system on its image. At
every starting point the system has special-polynomial return neighborhoods. -/
theorem hasSpecialReturnNeighborhoods_of_left_translation
    {Y : Type*} [TopologicalSpace Y] (T : Y → Y)
    (G : Mat n) (hG : UnitUpper G)
    (q : Unitriangular n → Y) (hq : Continuous q)
    (hinv : ∀ (B : Mat n) (hB : UnitUpper B) (C : Lattice n),
      q ⟨B * C.val, unitUpper_mul _ _ hB C.property.1⟩ = q ⟨B, hB⟩)
    (hcomm : ∀ (B : Mat n) (hB : UnitUpper B),
      q ⟨G * B, unitUpper_mul _ _ hG hB⟩ = T (q ⟨B, hB⟩)) (x : Unitriangular n) :
    TopologicalReturnTimes.HasSpecialReturnNeighborhoods T (q x) := by
  let B := x.val
  let I := inverseSeries B
  have hB : UnitUpper B := x.property
  have hI : UnitUpper I := inverseSeries_unitUpper _ hB
  have hi : I * B = 1 := inverseSeries_mul _ hB
  have hi' : B * I = 1 := mul_inverseSeries _ hB
  let A : ℕ → Mat n := fun d => I * G ^ d * B
  have ha : PolynomialEntries A :=
    ((polynomialEntries_const I).mul (polynomialEntries_pow G hG)).mul
      (polynomialEntries_const B)
  have hu (d : ℕ) : UnitUpper (A d) :=
    unitUpper_mul _ _ (unitUpper_mul _ _ hI (unitUpper_pow G hG d)) hB
  have h0 : A 0 = 1 := by simp only [A, pow_zero, mul_one, hi]
  let lift : Unitriangular n → Unitriangular n :=
    fun R => ⟨B * R.val, unitUpper_mul _ _ hB R.property⟩
  have hcont : Continuous lift :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hq' : Continuous (q ∘ lift) := hq.comp hcont
  have hinv' : ∀ (D : Mat n) (hD : UnitUpper D) (C : Lattice n),
      (q ∘ lift) ⟨D * C.val, unitUpper_mul _ _ hD C.property.1⟩ =
        (q ∘ lift) ⟨D, hD⟩ := by
    intro D hD C
    apply Eq.trans _ (hinv _ (unitUpper_mul _ _ hB hD) C)
    apply congrArg q
    exact Subtype.ext (mul_assoc B D C.val).symm
  have ht := tendsto_projection ha hu h0 _ hq' hinv'
  have horbit (d : ℕ) : q ⟨G ^ d * B, unitUpper_mul _ _ (unitUpper_pow G hG d) hB⟩ =
      T^[d] (q x) := by
    induction d with
    | zero =>
      apply congrArg q
      exact Subtype.ext (by change G ^ 0 * B = B; rw [pow_zero, one_mul])
    | succ d ih =>
      rw [Function.iterate_succ_apply', ← ih, ← hcomm]
      apply congrArg q
      exact Subtype.ext (by change G ^ (d+1) * B = G * (G ^ d * B)
                            rw [pow_succ', mul_assoc])
  have he : lift ⟨1, unitUpper_one⟩ = x := Subtype.ext (mul_one B)
  rw [Function.comp_apply, he] at ht
  apply hasSpecialReturnNeighborhoods_of_tendsto
  apply ht.congr'
  apply Eventually.of_forall
  intro d
  change q (lift ⟨A d, hu d⟩) = T^[d] (q x)
  rw [← horbit d]
  apply congrArg q
  apply Subtype.ext
  change B * (I * G ^ d * B) = G ^ d * B
  rw [← mul_assoc, ← mul_assoc, hi', one_mul]

end NilBohr.TriangularReturns
end
end

/-! ## NilCoordinates -/

/-!
# A geometric reduction of the nilrotation return theorem

The arithmetic input is proved for polynomial matrix orbits. We now give a
sufficient condition for a nilsystem to be covered by that proof. A positive
power is allowed so that a finite component group causes no arithmetic
difficulty. One concrete way to supply the condition is a continuous matrix
representation for which the inverse image of the integer subgroup is the
given lattice. No existence theorem for such representations is assumed
as an axiom.
-/

section
noncomputable section

namespace NilBohr.NilSystems

open Arithmetic TriangularReturns PolynomialRounding SizeFunction WeightedInverse
open Filter TopologicalReturnTimes ProLimits
open scoped Topology

/-- A rational frequency forces divisibility inside the arithmetic filter. -/
theorem eventually_dvd {q : ℕ} (hq : 0 < q) : ∀ᶠ d in arithmeticFilter, q ∣ d := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have h := (special_residual (.atom (q : ℝ)⁻¹ 1 (by decide))).const_mul (q : ℝ)
  rw [mul_zero] at h
  filter_upwards [(Metric.tendsto_nhds.mp h) 1 one_pos] with d hd
  let z := round ((q : ℝ)⁻¹ * d)
  have he : |(d : ℝ) - q * (z : ℝ)| < 1 := by
    simpa only [SpecialGP.eval, pow_one, Real.dist_eq, sub_zero, mul_sub,
      ← mul_assoc, mul_inv_cancel₀ hq'.ne', one_mul, z] using hd
  have hint : IsIntegralReal ((d : ℝ) - q * (z : ℝ)) :=
    ⟨(d : ℤ) - (q : ℤ) * z, by push_cast; rfl⟩
  have heq := sub_eq_zero.mp (hint.eq_zero_of_abs_lt_one he)
  exact Int.natCast_dvd_natCast.mp ⟨z, by exact_mod_cast heq⟩

/-- Dividing an arithmetic return by q preserves convergence to zero in
the arithmetic filter. The times in question are eventually multiples of q. -/
theorem tendsto_div {q : ℕ} (hq : 0 < q) :
    Tendsto (fun d => d / q) arithmeticFilter arithmeticFilter := by
  intro U hU
  obtain ⟨m, hm, P, ε, hε, hsub⟩ := mem_arithmeticFilter.mp hU
  let Q := fun i => (P i).dilateInput (q : ℝ)⁻¹
  have hQ : specialNeighborhood Q ε ∈ arithmeticFilter :=
    mem_arithmeticFilter.mpr ⟨_, hm, Q, ε, hε, fun _ h => h⟩
  change {d | d / q ∈ U} ∈ arithmeticFilter
  filter_upwards [eventually_dvd hq, hQ] with d hd hdQ
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hq]
  apply hsub
  refine ⟨pos_of_mul_pos_right hdQ.1 (Nat.zero_le _), fun i => ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simpa only [Q, SpecialGP.eval_dilateInput, Nat.cast_mul, inv_mul_cancel_left₀ hq'] using
    hdQ.2 i

/-- A fixed positive power of a system suffices to obtain the original
arithmetic return-neighborhood conclusion. -/
theorem tendsto_of_subsequence {X : Type*} [TopologicalSpace X] {x : X}
    {a : ℕ → X} {q : ℕ} (hq : 0 < q)
    (h : Tendsto (fun d => a (q*d)) arithmeticFilter (𝓝 x)) :
    Tendsto a arithmeticFilter (𝓝 x) := by
  apply (h.comp (tendsto_div hq)).congr'
  filter_upwards [eventually_dvd hq] with d hd
  exact congrArg a (Nat.mul_div_cancel' hd)

/-- At the identity, the size function vanishes. -/
theorem size_one (n : ℕ) : size (1 : Mat n) = 0 := by
  apply le_antisymm _ (size_nonneg _)
  apply (size_le _ (latticeOne n)).trans
  simp only [latticeOne, one_mul, energy]
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i < j
  · simp [h, h.ne]
  · simp [h]

/-- Vanishing of size detects an integral unitriangular matrix. -/
theorem integral_of_size_zero {n : ℕ} {A : Mat n} (hu : UnitUpper A) (hz : size A = 0) :
    IntegralMatrix A := by
  obtain ⟨C, hc⟩ := exists_minimizer _ hu
  have hv := unitUpper_mul _ _ hu C.property.1
  have he : A * C.val = 1 := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · have hsq := entry_sq_le_energy (A * C.val) i j h
      rw [← hc, hz] at hsq
      rw [Matrix.one_apply, ite_eq_right h.ne]
      nlinarith
    · simpa only [Matrix.one_apply, ite_true] using hv.2 i
    · simpa only [Matrix.one_apply, ite_eq_right h.ne'] using hv.1 i j h
  obtain ⟨D, _, hi, hD⟩ := integral_unitUpper_rightInverse _ C.property.1 C.property.2
  rwa [show A = D by calc
    A = A * (C.val * D) := by rw [hD, mul_one]
    _ = D := by rw [← mul_assoc, he, one_mul]]

/-- A local real coordinate statistic on a compact system, evaluated from
a polynomial unitriangular lift of a subsequence of the orbit. -/
def HasPolynomialCoordinates {X : Type} [TopologicalSpace X] (T : X → X) (x : X) : Prop :=
  ∃ (q n : ℕ) (A : ℕ → Mat n) (F : X → ℝ),
    0 < q ∧ PolynomialEntries A ∧ (∀ d, UnitUpper (A d)) ∧ A 0 = 1 ∧
    Continuous F ∧ (∀ y, F y = 0 → y = x) ∧ ∀ d, F (T^[q*d] x) = size (A d)

/-- Theorem 4.1 for every compact system with the stated orbit coordinates. -/
theorem returns_of_polynomial_coordinates {X : Type} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} {x : X} (h : HasPolynomialCoordinates T x) :
    HasSpecialReturnNeighborhoods T x := by
  obtain ⟨q, n, A, F, hq, hp, hu, h0, hF, hdet, horb⟩ := h
  have ht := tendsto_projection hp hu h0 _ continuous_size
    (fun B _ C => size_mul_lattice B C)
  change Tendsto (fun d => size (A d)) arithmeticFilter (𝓝 (size (1 : Mat n))) at ht
  rw [size_one] at ht
  have hsub : Tendsto (fun d => T^[q*d] x) arithmeticFilter (𝓝 x) := by
    rw [tendsto_nhds]
    intro U hU hx
    have hopen := (hU.isClosed_compl.isCompact.image hF).isClosed.isOpen_compl
    have hm : (0 : ℝ) ∈ (F '' Uᶜ)ᶜ := by
      rintro ⟨y, hy, he⟩
      exact hy ((hdet y he).symm ▸ hx)
    filter_upwards [ht.eventually (hopen.eventually_mem hm)] with d hd
    by_contra ho
    exact hd ⟨_, ho, horb d⟩
  exact hasSpecialReturnNeighborhoods_of_tendsto (tendsto_of_subsequence
    (a := fun d => T^[d] x) hq hsub)

/-- The outstanding geometric representation statement for minimal nilsystems. -/
def CoordinateInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), IsNil X T → ForwardMinimal T →
      ∀ x, HasPolynomialCoordinates T x

theorem theorem41_of_coordinates (h : CoordinateInput) : Theorem41 IsNil := by
  intro X _ _ _ _ T hK hT x
  exact returns_of_polynomial_coordinates (h X T hK hT x)

/-- A real matrix representation in which integrality detects precisely the
lattice. Injectivity on the group is not required. -/
structure IntegralRepresentation (M : Nilrotation) where
  dim : ℕ
  ρ : M.G →* Mat dim
  cont : Continuous ρ
  upper : ∀ g, UnitUpper (ρ g)
  lattice : ∀ g, IntegralMatrix (ρ g) ↔ g ∈ M.Γ

namespace IntegralRepresentation

variable {M : Nilrotation} (R : IntegralRepresentation M)

/-- Descend a matrix size statistic for the displacement from a basepoint
to a continuous real function on the coset space. -/
theorem quotient_coordinate (a : M.G) :
    ∃ F : (M.G ⧸ M.Γ) → ℝ, Continuous F ∧ (∀ y, F y = 0 → y = (a : M.G ⧸ M.Γ)) ∧
      ∀ b : M.G, F (b : M.G ⧸ M.Γ) = size (R.ρ (a⁻¹ * b)) := by
  let f : M.G → ℝ := fun b => size (R.ρ (a⁻¹ * b))
  have hc : Continuous (fun b => R.ρ (a⁻¹ * b)) := by
    simp only [map_mul]
    exact continuous_const.mul R.cont
  have hf : Continuous f := continuous_size_comp _ hc (fun _ => R.upper _)
  have he : ∀ b c : M.G, QuotientGroup.leftRel M.Γ b c → f b = f c := by
    intro b c hbc
    let L : Lattice R.dim := ⟨R.ρ (b⁻¹ * c), R.upper _,
      (R.lattice _).mpr (QuotientGroup.leftRel_apply.mp hbc)⟩
    have hmul : R.ρ (a⁻¹ * c) = R.ρ (a⁻¹ * b) * L.val := by
      change _ = _ * R.ρ (b⁻¹ * c)
      rw [← map_mul, mul_assoc, mul_inv_cancel_left]
    unfold f
    rw [hmul, size_mul_lattice]
  let F : (M.G ⧸ M.Γ) → ℝ := fun y => Quotient.liftOn' y f he
  refine ⟨F, hf.quotient_liftOn' he, ?_, fun _ => rfl⟩
  intro y hy
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  exact (QuotientGroup.eq.mpr ((R.lattice (a⁻¹ * b)).mp
    (integral_of_size_zero (R.upper _) hy))).symm

include R in
/-- A lattice-detecting representation supplies the polynomial orbit
coordinates at every basepoint, with q = 1. -/
theorem coordinates {X : Type} [TopologicalSpace X] (T : X → X)
    (e : X ≃ₜ (M.G ⧸ M.Γ)) (he : ∀ x, e (T x) = M.g • e x) (x : X) :
    HasPolynomialCoordinates T x := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e x)
  obtain ⟨F, hF, hdet, hf⟩ := R.quotient_coordinate a
  let A : ℕ → Mat R.dim := fun d => R.ρ (a⁻¹ * (M.g ^ d * a))
  have hA : A = (fun d => R.ρ a⁻¹ * ((R.ρ M.g) ^ d * R.ρ a)) := by
    funext d
    simp only [A, map_mul, map_pow]
  have hp : PolynomialEntries A := by
    rw [hA]
    exact (polynomialEntries_const _).mul
      ((polynomialEntries_pow _ (R.upper _)).mul (polynomialEntries_const _))
  refine ⟨1, R.dim, A, F ∘ e, one_pos, hp, fun _ => R.upper _,
    by simp only [A, pow_zero, one_mul, inv_mul_cancel, map_one], hF.comp e.continuous, ?_, ?_⟩
  · exact fun y hy => e.injective ((hdet _ hy).trans ha)
  · have horbit (d : ℕ) : e (T^[d] x) = ((M.g ^ d * a : M.G) : M.G ⧸ M.Γ) := by
      induction d with
      | zero => simpa using ha.symm
      | succ d ih =>
        rw [Function.iterate_succ_apply', he, ih, pow_succ', mul_assoc]
        rfl
    intro d
    rw [Function.comp_apply, one_mul, horbit, hf]

include R in
/-- Theorem 4.1 for every quotient admitting a lattice-detecting representation. -/
theorem returns {X : Type} [TopologicalSpace X] [CompactSpace X] (T : X → X)
    (e : X ≃ₜ (M.G ⧸ M.Γ)) (he : ∀ x, e (T x) = M.g • e x) (x : X) :
    HasSpecialReturnNeighborhoods T x :=
  returns_of_polynomial_coordinates (R.coordinates T e he x)

end IntegralRepresentation

end NilBohr.NilSystems
end
end

/-! ## ReverseModels -/

/-!
# Recovering arithmetic neighborhoods from dilated matrix orbits

The only dynamical input here is a minimal orbit representation of the real
sequence given by the size of a weighted dilation. The pointwise model uses
direct decoding near size zero. For the multiple model we predilate the
matrix and apply Proposition 3.7 to a segment of the orbit inside the first
open shell. The two models may use different matrices and different systems.
-/

section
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
end
end

/-! ## AlweissCompact -/

/-!
# Compactness for bounded special generalized polynomial families

At a witness for a limiting test we ask that every internal expression
avoid half-integer ties. This makes evaluation continuous there. We can
then obtain one finite bound on all witness times for all the bounded
families at a stage.
-/

section
noncomputable section
namespace NilBohr.Alweiss
open Filter Topology

/-- All proper tails of this expression are strictly closer than 1/2
to their respective nearest integers. -/
def Safe : SpecialGP → ℕ → Prop
  | .atom _ _ _, _ => True
  | .nest _ _ _ P, d => Safe P d ∧ integerDistance (P.eval d) < 1 / 2

theorem eventually_round {x : ℝ} (hx : integerDistance x < 1 / 2) :
    ∀ᶠ y in 𝓝 x, round y = round x := by
  have h := abs_lt.mp hx
  filter_upwards [lt_mem_nhds (show (round x : ℝ) - 1 / 2 < x by linarith),
    gt_mem_nhds (show x < (round x : ℝ) + 1 / 2 by linarith)] with y hy hy'
  exact round_eq_iff.mpr ⟨le_of_lt hy, hy'⟩

theorem limit_coeff (f : Ultrafilter ℕ) (a : ℕ → ℝ) (k : ℕ)
    (h : ∀ᶠ n in (f : Filter ℕ), ⌈|a n|⌉₊ ≤ k) :
    ∃ x : ℝ, ⌈|x|⌉₊ ≤ k ∧ Tendsto a f (𝓝 x) := by
  have hmem : (f.map a : Filter ℝ) ≤ 𝓟 (Set.Icc (-(k : ℝ)) k) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact h.mono fun n hn => abs_le.mp (Nat.ceil_le.mp hn)
  obtain ⟨x, hx, hx'⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmem
  rw [Ultrafilter.coe_map] at hx'
  exact ⟨x, Nat.ceil_le.mpr (abs_le.mpr hx), hx'⟩

theorem limit_integer (f : Ultrafilter ℕ) (w : ℕ → ℕ) (k : ℕ)
    (h : ∀ᶠ n in (f : Filter ℕ), 0 < w n ∧ w n ≤ k) :
    ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ ∀ᶠ n in (f : Filter ℕ), w n = j := by
  have h' : ∃ᶠ n in (f : Filter ℕ), ∃ j ∈ Set.Icc 1 k, w n = j :=
    (h.mono fun n hn => ⟨w n, hn, rfl⟩).frequently
  obtain ⟨j, hj, hj'⟩ := (frequently_exists_finite (Set.finite_Icc _ _)).mp h'
  exact ⟨j, hj.1, hj.2, Ultrafilter.frequently_iff_eventually.mp hj'⟩

def lead : SpecialGP → ℝ
  | .atom a _ _ | .nest a _ _ _ => a

def exponent : SpecialGP → ℕ
  | .atom _ w _ | .nest _ w _ _ => w

def suffix : SpecialGP → SpecialGP
  | .atom a w h => .atom a w h
  | .nest _ _ _ P => P

def terminal : SpecialGP → Prop
  | .atom _ _ _ => True
  | .nest _ _ _ _ => False

theorem compact_single (f : Ultrafilter ℕ) (k : ℕ) (P : ℕ → SpecialGP)
    (h : ∀ᶠ n in (f : Filter ℕ), complexity (P n) ≤ k) :
    ∃ Q : SpecialGP, complexity Q ≤ k ∧ ∀ d : ℕ, Safe Q d →
      Tendsto (fun n => (P n).eval d) (f : Filter ℕ) (𝓝 (Q.eval d)) := by
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    have hbounds : ∀ᶠ n in (f : Filter ℕ),
        ⌈|lead (P n)|⌉₊ ≤ k ∧ 0 < exponent (P n) ∧ exponent (P n) ≤ k := by
      filter_upwards [h] with n hn
      generalize P n = R at *
      cases R with
      | atom _ _ hw => simp only [complexity, max_le_iff] at hn; exact ⟨hn.1, hw, hn.2⟩
      | nest _ _ hw _ =>
        simp only [complexity, max_le_iff] at hn
        exact ⟨hn.1, hw, Nat.le_trans (Nat.le_add_right _ _) hn.2⟩
    obtain ⟨x, hx, hlim⟩ := limit_coeff f (fun n => lead (P n)) k
      (hbounds.mono fun _ hn => hn.1)
    obtain ⟨w, hw, hwk, hw'⟩ := limit_integer f (fun n => exponent (P n)) k
      (hbounds.mono fun _ hn => hn.2)
    have ht : ∀ᶠ n in (f : Filter ℕ), terminal (P n) ∨ ¬ terminal (P n) :=
      Eventually.of_forall fun _ => Classical.em _
    rcases Ultrafilter.eventually_or.mp ht with he | he
    · refine ⟨.atom x w hw, max_le hx hwk, ?_⟩
      intro d _
      have hlim' := hlim.mul_const ((d : ℝ) ^ w)
      apply hlim'.congr'
      filter_upwards [hw', he] with n hn he'

      generalize P n = R at *
      cases R with
      | atom a j _ => change j = w at hn; subst j; rfl
      | nest => exact False.elim he'
    · have hs : ∀ᶠ n in (f : Filter ℕ), complexity (suffix (P n)) ≤ k - w := by
        filter_upwards [h, hw', he] with n hn hw₁ he'

        generalize P n = R at *
        cases R with
        | atom => exact False.elim (he' trivial)
        | nest a j _ R =>
          simp only [complexity, max_le_iff] at hn
          change j = w at hw₁
          change complexity R ≤ _
          omega
      obtain ⟨Q, hQ, hconv⟩ := ih (k - w) (by omega) (fun n => suffix (P n)) hs
      refine ⟨.nest x w hw Q, max_le hx (by omega), ?_⟩
      intro d hd
      have hround := (hconv d hd.1).eventually (eventually_round hd.2)
      have hlim' := (hlim.mul_const ((d : ℝ) ^ w)).mul_const (round (Q.eval d) : ℝ)
      apply hlim'.congr'
      filter_upwards [hw', he, hround] with n hn he' hr

      generalize P n = R at *
      cases R with
      | atom => exact False.elim (he' trivial)
      | nest a j hpos R =>
        change j = w at hn
        subst j
        change round (R.eval d) = round (Q.eval d) at hr
        rw [← hr]
        rfl

/-- Pointwise finite-dimensional hitting. The chosen frequencies must work
for all eligible families, but the witness time can be as large as needed.
The enlarged cutoff is used solely to express the absence of a time bound. -/
def PointwiseInput : Prop :=
  ∀ (s : Prefix) (k : ℕ), ∃ t : Prefix, s.Extends t ∧
    ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
      ∃ d : ℕ, ({t with cut := d} : Prefix).Good d ∧
        ∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < 1 / ((k : ℝ) + 1)

theorem fromPointwise (h : PointwiseInput) : PrefixInput := by
  intro s k
  obtain ⟨t, he, hw⟩ := h s k
  suffices ∃ N : ℕ, ({t with cut := max t.cut N} : Prefix).Hits k by
    obtain ⟨N, hN⟩ := this
    exact ⟨{t with cut := max t.cut N},
      ⟨he.1, he.2.1.trans (le_max_left _ _), he.2.2⟩, hN⟩
  by_contra! hfail
  unfold Prefix.Hits at hfail
  push Not at hfail
  choose m hm hmk P hbound hn using hfail
  let f := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨r, hr, hrk, hr'⟩ := limit_integer f m k
    (Eventually.of_forall fun n => ⟨hm n, hmk n⟩)
  let test (n : ℕ) (i : Fin r) :=
    if hi : i.val < m n then P n ⟨i.val, hi⟩ else SpecialGP.atom 0 1 one_pos
  have htest (i : Fin r) : ∀ᶠ n in (f : Filter ℕ), complexity (test n i) ≤ k := by
    filter_upwards [hr'] with n hn'
    have hlt : i.val < m n := hn'.symm ▸ i.isLt
    simp only [test, dite_eq_left hlt]
    exact hbound _ _
  choose Q hQ hconv using fun i : Fin r => compact_single f k (fun n => test n i) (htest i)
  obtain ⟨d, hd, hdQ⟩ := hw r hr hrk Q hQ
  have hlim : ∀ᶠ n in (f : Filter ℕ), ∀ i : Fin r,
      integerDistance ((test n i).eval d) < 1 / ((k : ℝ) + 1) := by
    apply eventually_all.mpr
    intro i
    let v := (Q i).eval d
    have hh := (hconv i d (hdQ i).1).sub_const (round v : ℝ)
    have hdist := hh.abs.eventually (gt_mem_nhds (show |v - (round v : ℝ)| <
      1 / ((k : ℝ) + 1) from (hdQ i).2))
    exact hdist.mono fun n hdn => lt_of_le_of_lt (round_le _ _) hdn
  have hge : ∀ᶠ n in (f : Filter ℕ), d ≤ n :=
    (eventually_ge_atTop d).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n, hnr, hdn, hgood⟩ := (hr'.and (hge.and hlim)).exists
  obtain ⟨j, hj⟩ := hn n d ⟨hd.1, hdn.trans (le_max_right _ _), hd.2.2⟩
  have hy := hgood ⟨j.val, by rw [← hnr]; exact j.isLt⟩
  simp only [test, dite_eq_left j.isLt, Fin.eta] at hy
  exact (not_lt_of_ge hj) hy

end NilBohr.Alweiss
end
end

/-! ## BoundedDecoder -/

/-!
# A bounded decoder controlling all proper tails

Encode every iterated suffix together with the original expression. Because
each exponent is positive, the first `D + 1` suffixes suffice. Thus a single
orbit test, of dimension at most `m * (D + 1) * (D + 1)`, controls the family
and also excludes all internal rounding ties.
-/

section
noncomputable section

namespace NilBohr.Alweiss

open ReverseModels SizeFunction WeightedMatrices PolynomialRounding

theorem degree_le_complexity (P : SpecialGP) : P.degree ≤ complexity P := by
  induction P with
  | atom a w hw => exact le_max_right _ _
  | nest a w hw Q ih => exact (Nat.add_le_add_left ih w).trans (le_max_right _ _)

theorem suffix_degree (P : SpecialGP) : (suffix P).degree ≤ P.degree := by
  cases P <;> simp [suffix, SpecialGP.degree]

theorem iterate_suffix_degree (P : SpecialGP) (j : ℕ) :
    (suffix^[j] P).degree ≤ P.degree := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (suffix_degree _).trans ih

theorem safe_of_suffix_tests (P : SpecialGP) {d D : ℕ} (hD : P.degree ≤ D)
    (h : ∀ j : ℕ, j ≤ D → integerDistance ((suffix^[j] P).eval d) < 1/2) :
    Safe P d := by
  induction P generalizing D with
  | atom _ _ _ => trivial
  | nest a w hw Q ih =>
    simp only [SpecialGP.degree] at hD
    have hQ : Q.degree ≤ D - 1 := by omega
    have hall (j : ℕ) (hj : j ≤ D - 1) :
        integerDistance ((suffix^[j] Q).eval d) < 1/2 := by
      simpa only [Function.iterate_succ_apply, suffix] using h (j+1) (by omega)
    exact ⟨ih hQ hall, hall 0 (Nat.zero_le _)⟩

/-- Decode a simultaneous test with an explicit matrix dimension and weight
bound. Each proper tail avoids the discontinuities of nearest-integer rounding. -/
theorem bounded_decoder {m D : ℕ} (P : Fin m → SpecialGP) (hP : ∀ i, (P i).degree ≤ D) :
    ∃ n : ℕ, n ≤ m * (D+1) * (D+1) ∧
      ∃ (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      StrictMono a ∧ (∀ i, a i ≤ m * (D+1) * (D+1)) ∧ UnitUpper B ∧
      ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε →
        size (dilate a (d : ℝ) B) < (min (1/2) ε)^2 →
          ∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < ε := by
  let e : Fin m × Fin (D+1) ≃ Fin (m * (D+1)) := finProdFinEquiv
  let Q : Fin (m * (D+1)) → SpecialGP :=
    fun v => suffix^[(e.symm v).2.val] (P (e.symm v).1)
  have hQ (v : Fin (m * (D+1))) : (Q v).degree ≤ D :=
    (iterate_suffix_degree _ _).trans (hP _)
  obtain ⟨n, hn, a, B, ha, hab, hB, hdecode⟩ := encoded_matrix_bound Q hQ
  refine ⟨n, hn, a, B, ha, hab, hB, ?_⟩
  intro d hd ε hε hsmall i
  let δ : ℝ := min (1/2) ε
  have hδ : 0 < δ := lt_min (by norm_num) hε
  obtain ⟨γ, hγ, hiγ, hc⟩ := correction_of_small_size _
    (LeadingCoefficientControl.unitUpper_dilate a _ _ hB) hδ hsmall
  have hc' : ∀ k l, k < l → |(dilate a (d : ℝ) B * γ) k l| < min (1/2) δ := by
    rw [min_eq_right (show δ ≤ 1/2 from min_le_left _ _)]
    exact hc
  have h := (hdecode d δ hd γ _ hγ hiγ rfl hc').2
  have htest (j : ℕ) (hj : j ≤ D) :
      integerDistance ((suffix^[j] (P i)).eval d) < min (1/2) ε := by
    simpa only [Q, Equiv.symm_apply_apply] using h (e (i, ⟨j,Nat.lt_succ_of_le hj⟩))
  exact ⟨safe_of_suffix_tests _ (hP i) (fun j hj => (lt_min_iff.mp (htest j hj)).1),
    (lt_min_iff.mp (htest 0 (Nat.zero_le _))).2⟩

end NilBohr.Alweiss
end
end

/-! ## AlweissGraph -/

/-!
# From a finite-dimensional orbit closure to the phase configuration

The orbit condition has no distinguished coordinate or phase pattern.
It asks for arbitrarily many free coordinates, whose variation is accompanied
by linear changes in boundedly many other coordinates. The dimension bound
must precede the number of free coordinates. The proof below uses a box
partition on the dependent coordinates only.
-/

section
noncomputable section
namespace NilBohr.Alweiss
open Finset QuantitativeBohr

/-- The number of boxes along each dependent circle. -/
def bins (C : ℕ) : ℕ := 1000000000000 * (C + 1)

theorem bins_pos (C : ℕ) : 0 < bins C := by unfold bins; positivity

/-- One block of free indices, together with at most `C` dependent indices.
The column `A i` describes the response to changing coordinate `i`.
Coordinates outside the listed dependent indices do not change. -/
structure Graph (C : ℕ) where
  free : Finset ℕ
  dep : Fin C → ℕ
  A : ℕ → ℕ → ℝ
  zero : ∀ i j, j ∉ univ.image dep → A i j = 0

/-- Coordinates on the graph, including the change at dependent indices. -/
def Graph.point {C : ℕ} (G : Graph C) (x : ℕ → ℝ) (j : ℕ) :=
  x j + ∑ i ∈ G.free, x i * G.A i j

/-- A finite-dimensional joint density input. The bound `C` can depend on
the previous prefix and the test complexity. It cannot grow with the number
of requested free coordinates. The matrix and the list of dependent
coordinates may depend on the real test coefficients. -/
def GraphInput : Prop :=
  ∀ (s : Prefix) (k : ℕ), ∃ C : ℕ, ∀ L : ℕ, ∃ t : Prefix, s.Extends t ∧
    ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
      ∃ G : Graph C, G.free ⊆ range t.len ∧ L ≤ G.free.card ∧
      ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → ∀ ε : ℝ, 0 < ε →
        ∃ d : ℕ, 0 < d ∧
          (∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < ε) ∧
          ∃ z : ℕ → ℤ, ∀ j, j < t.len →
            |(d : ℝ) * t.freq j - z j - G.point x j| ≤ ε

/-- A bin contains an index and 20,000 further indices. -/
theorem same_box {C : ℕ} (G : Graph C)
    (hn : bins C ^ C * 20000 < G.free.card) :
    ∃ i ∈ G.free, ∃ J : Finset ℕ, J ⊆ G.free ∧ i ∉ J ∧ J.card = 20000 ∧
      ∀ a ∈ J, ∀ j ∈ univ.image G.dep,
        |Int.fract (G.A a j / 2000000) - Int.fract (G.A i j / 2000000)| ≤
          1 / (bins C : ℝ) := by
  let b (a : ℕ) (j : Fin C) :=
    fractionalBin (bins C) (bins_pos C) (G.A a (G.dep j) / 2000000)
  have hc : (univ : Finset (Fin C → Fin (bins C))).card * 20000 < G.free.card := by
    simpa using hn
  obtain ⟨y, _, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := G.free) (f := b) (fun a _ => mem_univ (b a)) hc
  let T := G.free.filter (fun a => b a = y)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < T.card from lt_trans (by decide) hy)
  have he : 20000 ≤ (T.erase i).card := by
    rw [card_erase_of_mem hi]
    change 20000 < T.card at hy
    omega
  obtain ⟨J, hJ, hj⟩ := exists_subset_card_eq he
  have hm (a : ℕ) (ha : a ∈ J) := mem_filter.mp (mem_erase.mp (hJ ha)).2
  refine ⟨i, (mem_filter.mp hi).1, J, fun a ha => (hm a ha).1,
    fun h => (mem_erase.mp (hJ h)).1 rfl, hj, ?_⟩
  intro a ha j hdep
  obtain ⟨u, _, rfl⟩ := mem_image.mp hdep
  exact (same_fractionalBin_close _ (bins_pos C) _ _
    (congrFun ((hm a ha).2.trans (mem_filter.mp hi).2.symm) u)).le

/-- A signed sum of elementary displacements. -/
def spike (i : ℕ) (J : Finset ℕ) (j : ℕ) : ℝ :=
  (if j ∈ J then 1 / 2000000 else 0) - (if j = i then 1 / 100 else 0)

theorem spike_sum (i : ℕ) (J : Finset ℕ) (hJ : J.card = 20000) (N : ℕ) :
    ∑ j ∈ range N, |spike i J j| ≤ 1 / 50 := by
  have hle (j : ℕ) : |spike i J j| ≤
      (if j ∈ J then (1 / 2000000 : ℝ) else 0) +
      (if j = i then (1 / 100 : ℝ) else 0) := by
    unfold spike
    split_ifs <;> norm_num
  refine (sum_le_sum fun j _ => hle j).trans ?_
  rw [sum_add_distrib, sum_ite_mem, sum_ite_eq', sum_const, nsmul_eq_mul]
  have hc : ((range N ∩ J).card : ℝ) ≤ 20000 := by
    exact_mod_cast (Finset.card_le_card inter_subset_right).trans_eq hJ
  split <;> linarith

theorem spike_image {C : ℕ} (G : Graph C) {i : ℕ} (hi : i ∈ G.free)
    {J : Finset ℕ} (hJ : J ⊆ G.free) (hj : J.card = 20000) (j : ℕ) :
    G.point (spike i J) j = spike i J j +
      ∑ a ∈ J, (G.A a j / 2000000 - G.A i j / 2000000) := by
  have hid (a : ℕ) : spike i J a * G.A a j =
      (if a ∈ J then G.A a j / 2000000 else 0) -
      (if a = i then G.A a j / 100 else 0) := by
    unfold spike
    split_ifs <;> ring
  unfold Graph.point
  simp_rw [hid]
  rw [sum_sub_distrib, sum_ite_mem, Finset.inter_eq_right.mpr hJ,
    sum_ite_eq', ite_eq_left hi, sum_sub_distrib, sum_const, hj, nsmul_eq_mul]
  push_cast
  ring

theorem graph_spike {C : ℕ} (G : Graph C)
    (hn : bins C ^ C * 20000 < G.free.card) :
    ∃ i ∈ G.free, ∃ J : Finset ℕ, J ⊆ G.free ∧ i ∉ J ∧ J.card = 20000 ∧
      ∃ u : ℕ → ℤ, ∀ j, |G.point (spike i J) j - u j - spike i J j| ≤
        if j ∈ univ.image G.dep then (20000 : ℝ) / bins C else 0 := by
  obtain ⟨i, hi, J, hJ, hni, hj, hc⟩ := same_box G hn
  let u (j : ℕ) := ∑ a ∈ J, (⌊G.A a j / 2000000⌋ - ⌊G.A i j / 2000000⌋)
  refine ⟨i, hi, J, hJ, hni, hj, u, ?_⟩
  intro j
  rw [spike_image G hi hJ hj]
  by_cases hd : j ∈ univ.image G.dep
  · rw [ite_eq_left hd]
    have he : spike i J j + ∑ a ∈ J, (G.A a j / 2000000 - G.A i j / 2000000) -
        (u j : ℝ) - spike i J j =
        ∑ a ∈ J, (Int.fract (G.A a j / 2000000) - Int.fract (G.A i j / 2000000)) := by
      unfold u
      push_cast
      simp only [Int.fract, sum_sub_distrib]
      ring
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a ha => hc a ha j hd).trans ?_)
    rw [sum_const, hj, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  · have hz (a : ℕ) := G.zero a j hd
    simp [u, hz, hd]

theorem graph_error_bound (C : ℕ) :
    ((C : ℝ) + 1) * (20000 / (bins C : ℝ)) ≤ 1 / 10000000 := by
  have hp : (0 : ℝ) < bins C := Nat.cast_pos.mpr (bins_pos C)
  rw [← mul_div_assoc, div_le_iff₀ hp]
  unfold bins
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) C]

theorem graph_error_sum (C N : ℕ) (dep : Fin C → ℕ) :
    ∑ j ∈ range N, (if j ∈ univ.image dep then (20000 : ℝ) / bins C else 0)
      ≤ 1 / 10000000 := by
  have hc : (range N ∩ univ.image dep).card ≤ C :=
    (card_le_card inter_subset_right).trans (card_image_le.trans (by simp))
  rw [sum_ite_mem, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (graph_error_bound C)
  exact (Nat.cast_le.mpr hc).trans (by linarith)

theorem graph_error (C : ℕ) : (20000 : ℝ) / bins C ≤ 1 / 10000000 := by
  apply le_trans _ (graph_error_bound C)
  exact le_mul_of_one_le_left (by positivity) (by simp)

theorem fromGraph (h : GraphInput) : PointwiseInput := by
  intro s k
  obtain ⟨C, hC⟩ := h s k
  obtain ⟨t, he, ht⟩ := hC (bins C ^ C * 20000 + 1)
  refine ⟨t, he, ?_⟩
  intro m hm hmk P hp
  obtain ⟨G, hsub, hcard, horbit⟩ := ht m hm hmk P hp
  obtain ⟨i, hi, J, hJ, hni, hj, u, hu⟩ := graph_spike G hcard
  have hs (j : ℕ) (hj' : j ∉ G.free) : spike i J j = 0 := by
    have hj₁ : j ∉ J := fun hmem => hj' (hJ hmem)
    have hj₂ : j ≠ i := fun heq => hj' (heq.symm ▸ hi)
    simp [spike, hj₁, hj₂]
  let ε := min (1 / ((k : ℝ) + 1)) (1 / (10000000 * ((t.len : ℝ) + 1)))
  have hε : 0 < ε := by unfold ε; positivity
  have heps : ((t.len : ℝ) + 1) * ε ≤ 1 / 10000000 := by
    have hh : ε ≤ 1 / (10000000 * ((t.len : ℝ) + 1)) := min_le_right _ _
    have ht' := (le_div_iff₀ (by positivity)).mp hh
    linarith
  have heps' : ε ≤ 1 / 10000000 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) t.len]
  obtain ⟨d, hd, htest, z, hphase⟩ := horbit (spike i J) hs ε hε
  let w (j : ℕ) := (d : ℝ) * t.freq j - ((z j + u j : ℤ) : ℝ)
  have herr (j : ℕ) (hjt : j < t.len) :
      |w j - spike i J j| ≤ ε +
        if j ∈ univ.image G.dep then (20000 : ℝ) / bins C else 0 := by
    rw [show w j - spike i J j =
        ((d : ℝ) * t.freq j - z j - G.point (spike i J) j) +
        (G.point (spike i J) j - u j - spike i J j) by unfold w; push_cast; ring]
    exact (abs_add_le _ _).trans (add_le_add (hphase j hjt) (hu j))
  have hclose (j : ℕ) (hjt : j < t.len) : |w j - spike i J j| ≤ 1 / 5000000 := by
    refine (herr j hjt).trans ?_
    split <;> linarith [graph_error C]
  have hit : i < t.len := mem_range.mp (hsub hi)
  refine ⟨d, ⟨hd, le_rfl, i, fun j => z j + u j, w, hit, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j _
    exact (sub_add_cancel _ _).symm
  · have hh := hclose i hit
    simp [spike, hni] at hh
    linarith
  · intro j hjt hji
    have hsmall : |spike i J j| ≤ 1 / 2000000 := by
      unfold spike
      rw [ite_eq_right hji]
      split <;> norm_num
    have ht' : |w j| ≤ |w j - spike i J j| + |spike i J j| := by
      simpa using abs_add_le (w j - spike i J j) (spike i J j)
    linarith [hclose j hjt]
  · have hsum : ∑ j ∈ range t.len, |w j - spike i J j| ≤ 1 / 5000000 := by
      refine (sum_le_sum fun j hj' => herr j (mem_range.mp hj')).trans ?_
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith [graph_error_sum C t.len G.dep]
    refine le_trans (b := ∑ j ∈ range t.len, (|w j - spike i J j| + |spike i J j|)) ?_ ?_
    · apply sum_le_sum
      intro j _
      simpa using abs_add_le (w j - spike i J j) (spike i J j)
    · rw [sum_add_distrib]
      linarith [spike_sum i J hj t.len]
  · intro a
    exact ⟨(htest a).1, (htest a).2.trans_le (min_le_left _ _)⟩

/-- The finite-dimensional graph estimate is sufficient for the seed.
The graph estimate is proved from the circle tower in `AlweissTowers`. -/
theorem seed_of_graph (h : GraphInput) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  seed (fromPrefix (fromPointwise (fromGraph h)))

end NilBohr.Alweiss
end
end

/-! ## AlweissFrequencies -/

/-!
# Extending a finite list by independent frequencies

Adjoin one frequency at a time. The old frequencies need not be independent.
For each choice of coefficients, a dependence involving the new coordinate
excludes at most one value. This still leaves choices in every small interval.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Finset

/-- In a relation modulo one, the coefficients in the new block must vanish. -/
def IndependentTail (s t : Prefix) : Prop :=
  ∀ w : ℕ → ℤ, ∀ z : ℤ, (∑ j ∈ range t.len, (w j : ℝ) * t.freq j) = (z : ℝ) →
    ∀ j, s.len ≤ j → j < t.len → w j = 0

/-- Choose a positive frequency as small as prescribed outside the rational
span of 1 and every previously chosen frequency. -/
theorem fresh_frequency (t : Prefix) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Set.Ioo 0 ε, ∀ (w : ℕ → ℤ) (z k : ℤ),
      (∑ j ∈ range t.len, (w j : ℝ) * t.freq j) + (k : ℝ) * x = (z : ℝ) → k = 0 := by
  let bad : (Fin t.len → ℤ) × ℤ × ℤ → ℝ := fun p =>
    ((p.2.1 : ℝ) - ∑ j : Fin t.len, (p.1 j : ℝ) * t.freq j) / (p.2.2 : ℝ)
  have hsub : ¬ Set.Ioo 0 ε ⊆ Set.range bad := by
    intro h
    exact hε.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_range bad).mono h))
  obtain ⟨x, hx, hgood⟩ := Set.not_subset.mp hsub
  refine ⟨x, hx, ?_⟩
  intro w z k he
  by_contra hk
  apply hgood
  refine ⟨(fun j : Fin t.len => w j, z, k), ?_⟩
  change ((z : ℝ) - ∑ j : Fin t.len, (w j : ℝ) * t.freq j) / (k : ℝ) = x
  rw [Fin.sum_univ_eq_sum_range (fun j => (w j : ℝ) * t.freq j)]
  exact (div_eq_iff (show (k : ℝ) ≠ 0 by exact_mod_cast hk)).mpr (by linarith)

theorem independent_step {s t : Prefix} (h : IndependentTail s t) :
    ∃ u : Prefix, t.Extends u ∧ IndependentTail s u := by
  let ε := (1 / 2 : ℝ) ^ t.len / 1000000 / ((t.cut : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨x, hx, hfresh⟩ := fresh_frequency t hε
  let u : Prefix := ⟨t.len + 1, t.cut, fun j => if j < t.len then t.freq j else x⟩
  have hagree (j : ℕ) (hj : j < t.len) : u.freq j = t.freq j := ite_eq_left hj
  have hlast : u.freq t.len = x := ite_eq_right (lt_irrefl _)
  have hlen : u.len = t.len + 1 := rfl
  refine ⟨u, ⟨Nat.lt_succ_self _, le_rfl, hagree, ?_⟩, ?_⟩
  · intro j hj hu
    have hje : j = t.len := by omega
    rw [hje, hlast, abs_of_pos hx.1, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (t.cut : ℝ) + 1)).mp hx.2.le
  · intro w z he j hj hu
    rw [hlen, sum_range_succ, hlast] at he
    have hsum : (∑ i ∈ range t.len, (w i : ℝ) * u.freq i) =
        ∑ i ∈ range t.len, (w i : ℝ) * t.freq i :=
      sum_congr rfl (fun i hi => by rw [hagree i (mem_range.mp hi)])
    rw [hsum] at he
    have hk := hfresh w z (w t.len) he
    by_cases hjt : j < t.len
    · rw [hk, Int.cast_zero, zero_mul, add_zero] at he
      exact h w z he j hj hjt
    · rwa [show j = t.len by omega]

/-- Arbitrarily many independent frequencies can be adjoined while observing
the same smallness bound used to preserve earlier phase witnesses. -/
theorem independent_extension (s : Prefix) (L : ℕ) :
    ∃ t : Prefix, s.Extends t ∧ s.len + L ≤ t.len ∧ IndependentTail s t := by
  induction L with
  | zero =>
    have h : IndependentTail s s := fun _ _ _ _ ha hb => (hb.not_ge ha).elim
    obtain ⟨t, hst, ht⟩ := independent_step h
    exact ⟨t, hst, hst.1.le, ht⟩
  | succ L ih =>
    obtain ⟨t, hst, hlen, ht⟩ := ih
    obtain ⟨u, htu, hu⟩ := independent_step ht
    exact ⟨u, hst.trans htu, Nat.succ_le_of_lt (hlen.trans_lt htu.1), hu⟩

end NilBohr.Alweiss
end
end

/-! ## AlweissOrbit -/

/-!
# The Alweiss construction from two properties of nilrotations

A dimension bound for the minimal systems realizing matrix dilations is
uniform in the entries of the matrix. A second bound controls the dimensions
of torus factors of these systems. The joint return fiber and its factor map
are constructed in `AlweissJoining`. The proof does not require quantitative
equidistribution.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open ProLimits NilSystems TopologicalReturnTimes SizeFunction ReverseModels
open WeightedMatrices PolynomialRounding TopologicalSpace

/-- A nilrotation on a space of dimension at most `D`. -/
def IsNilDim (D : ℕ) : SystemClass := fun X _ T =>
  ∃ M : Nilrotation, Module.finrank ℝ M.E ≤ D ∧
    ∃ e : X ≃ₜ (M.G ⧸ M.Γ), ∀ x, e (T x) = M.g • e x

/-- A strengthening of `OrbitInput IsNil`. Only the ambient dimension
and the dilation exponents enter the bound, independently of the entries. -/
def BoundedOrbitInput : Prop :=
  ∀ V : ℕ, ∃ D : ℕ, ∀ n : ℕ, n ≤ V → ∀ a : Fin n → ℕ, StrictMono a →
    (∀ i, a i ≤ V) → ∀ B : Matrix (Fin n) (Fin n) ℝ, UnitUpper B →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
        IsNilDim D X T ∧ ForwardMinimal T ∧ ∃ (x : X) (F : X → ℝ), Continuous F ∧
          ∀ d : ℕ, F (T^[d] x) = size (dilate a (d : ℝ) B)

theorem orbit_of_bounded (h : BoundedOrbitInput) : OrbitInput IsNil := by
  intro n a ha B hB
  obtain ⟨D, hD⟩ := h (n + Finset.univ.sup a)
  obtain ⟨X, τ, hc, hm, hn, T, ⟨M, _, e, he⟩, ht, hx⟩ :=
    hD n (Nat.le_add_right _ _) a ha
      (fun i => (Finset.le_sup (f := a) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)) B hB
  exact ⟨X, τ, hc, hm, hn, T, ⟨M, e, he⟩, ht, hx⟩

abbrev Torus (N : ℕ) := Fin N → UnitAddCircle

def torusPoint (N : ℕ) (x : ℕ → ℝ) : Torus N := fun i => (x i : UnitAddCircle)

/-- Recover real coordinate estimates from membership in a fiber. -/
theorem approximate_fiber {X : Type} [TopologicalSpace X] (T : X ≃ₜ X)
    {x : X} {F : X → ℝ} (hF : Continuous F) (hzero : F x = 0)
    {N : ℕ} {a y : ℕ → ℝ}
    (hjoint : (x, torusPoint N y) ∈ closure
      (Set.range fun n : ℕ => (T^[n+1] x, (n+1) • torusPoint N a)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ d : ℕ, 0 < d ∧ F (T^[d] x) < δ ∧ ∃ z : ℕ → ℤ, ∀ j, j < N →
      |(d : ℝ) * a j - z j - y j| ≤ ε := by
  let U := F ⁻¹' Set.Iio δ
  let W := ⋂ i : Fin N, (fun b : Torus N => b i) ⁻¹' Metric.ball (torusPoint N y i) ε
  have hU : IsOpen U := isOpen_Iio.preimage hF
  have hW : IsOpen W := isOpen_iInter_of_finite fun i =>
    Metric.isOpen_ball.preimage (continuous_apply i)
  have hmem : (x, torusPoint N y) ∈ U ×ˢ W :=
    ⟨show F x < δ from hzero.trans_lt hδ, Set.mem_iInter.mpr fun i =>
      Metric.mem_ball_self hε⟩
  obtain ⟨_, ⟨h1, h2⟩, n, rfl⟩ := mem_closure_iff.mp hjoint _ (hU.prod hW) hmem
  let d := n + 1
  refine ⟨d, Nat.succ_pos _, h1, fun j => round ((d : ℝ) * a j - y j), ?_⟩
  intro j hj
  have hd : dist (d • (a j : UnitAddCircle)) (y j : UnitAddCircle) < ε :=
    Metric.mem_ball.mp (Set.mem_iInter.mp h2 ⟨j, hj⟩)
  rw [dist_eq_norm, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_sub,
    UnitAddCircle.norm_eq] at hd
  rw [sub_right_comm]
  exact hd.le

/-- A coordinate form of the torus rank bound. Independent new rotation
coordinates force the closed subgroup to contain a linear graph of
codimension at most `C`. The old coordinates are allowed to be dependent. -/
def GraphRankInput : Prop :=
  ∀ D : ℕ, ∀ s : Prefix, ∃ C : ℕ, ∀ t : Prefix, s.Extends t → IndependentTail s t →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      (T : X ≃ₜ X), IsNilDim D X T → ForwardMinimal T →
    ∀ H : AddSubgroup (Torus t.len), IsClosed (H : Set (Torus t.len)) →
    ∀ π : X → Torus t.len ⧸ H, Continuous π →
      (∀ y, π (T y) = π y + (torusPoint t.len t.freq : Torus t.len ⧸ H)) →
      ∃ G : Graph C, G.free ⊆ Finset.range t.len ∧ t.len ≤ G.free.card + C ∧
        ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → torusPoint t.len (G.point x) ∈ H

theorem graph_of_orbits (horbit : BoundedOrbitInput) (hrank : GraphRankInput) :
    GraphInput := by
  intro s k
  obtain ⟨D, hD⟩ := horbit (k * (k + 1) * (k + 1))
  obtain ⟨C, hC⟩ := hrank D s
  refine ⟨C, ?_⟩
  intro L
  obtain ⟨t, hst, hlen, hind⟩ := independent_extension s (C + L)
  refine ⟨t, hst, ?_⟩
  intro m _ hmk P hP
  obtain ⟨n, hn, a, B, ha, hb, hB, hdec⟩ := bounded_decoder (D := k) P
    (fun i => (degree_le_complexity (P i)).trans (hP i))
  have hm : m * (k + 1) * (k + 1) ≤ k * (k + 1) * (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmk)
  obtain ⟨X, τ, hc, hmtr, hne, T, hT, hmin, x, F, hF, hvalue⟩ :=
    hD n (hn.trans hm) a ha (fun i => (hb i).trans hm) B hB
  have hzero : F x = 0 := by
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, dilate_zero a ha B hB,
      size_one] using hvalue 0
  obtain ⟨H, π, hH, hπ, hfactor, hfiber⟩ :=
    joint_fiber T hmin (torusPoint t.len t.freq) x
  obtain ⟨G, hfree, hcount, hgraph⟩ := hC t hst hind X T hT hmin H hH π hπ hfactor
  refine ⟨G, hfree, by omega, ?_⟩
  intro y hy ε hε
  have hδ : 0 < (min (1/2) ε)^2 := by positivity
  obtain ⟨d, hd, hsmall, hz⟩ :=
    approximate_fiber T hF hzero (hfiber _ (hgraph y hy)) hε hδ
  rw [hvalue] at hsmall
  exact ⟨d, hd, hdec d hd ε hε hsmall, hz⟩

theorem seed_of_orbits (horbit : BoundedOrbitInput) (hrank : GraphRankInput) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  seed_of_graph (graph_of_orbits horbit hrank)

end NilBohr.Alweiss
end
end

/-! ## AlweissSeparation -/

/-! # Integer characters separate closed subgroups of a torus

A continuous function invariant by the subgroup has no Fourier coefficient
outside its annihilator. Apply uniqueness to the difference of two translates
of the distance to the subgroup. Only a zero series is summed pointwise.
-/

section
noncomputable section
namespace NilBohr.Alweiss
open UnitAddTorus AddCircle MeasureTheory Metric Set
variable {N : ℕ}

private theorem mult_add (w : Fin N → ℤ) (z y : UnitAddTorus (Fin N)) :
    mFourier w (z+y) = mFourier w z * mFourier w y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem mult_one (w : Fin N → ℤ) (z : UnitAddTorus (Fin N)) :
    mFourier w z = 1 ↔ ∑ j, w j • z j = 0 := by
  have h (s : Finset (Fin N)) :
      ∏ j ∈ s, fourier (w j) (z j) = (toCircle (∑ j ∈ s, w j • z j) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, toCircle_add,
        Circle.coe_mul, fourier_apply]
  change ∏ j, fourier (w j) (z j) = 1 ↔ _
  rw [h]
  refine ⟨fun hh => injective_toCircle one_ne_zero ?_, fun hh => by simp [hh]⟩
  exact Subtype.ext (by simpa using hh)

section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem translation (f : UnitAddTorus (Fin N) → ℂ)
    (b : UnitAddTorus (Fin N)) (w : Fin N → ℤ) :
    mFourierCoeff f w =
      mFourier (-w) b * mFourierCoeff (fun z => f (b + z)) w := by
  unfold mFourierCoeff
  rw [← integral_add_left_eq_self (fun z => mFourier (-w) z • f z) b]
  simp only [mult_add, smul_eq_mul, mul_assoc, integral_const_mul]

private theorem subtract (f g : C(UnitAddTorus (Fin N), ℂ)) (w : Fin N → ℤ) :
    mFourierCoeff (f-g) w = mFourierCoeff f w - mFourierCoeff g w := by
  simp only [mFourierCoeff, ContinuousMap.sub_apply, smul_sub]
  exact integral_sub
    (((mFourier (-w)).continuous.smul f.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((mFourier (-w)).continuous.smul g.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))

end

theorem separate (H : AddSubgroup (Fin N → UnitAddCircle))
    (hc : IsClosed (H : Set (Fin N → UnitAddCircle))) (x : Fin N → UnitAddCircle)
    (hx : x ∉ H) :
    ∃ w : Fin N → ℤ, (∀ b ∈ H, ∑ j, w j • b j = 0) ∧ ∑ j, w j • x j ≠ 0 := by
  classical
  let f : C(UnitAddTorus (Fin N), ℂ) :=
    ⟨fun z => (infDist z (H : Set (Fin N → UnitAddCircle)) : ℂ),
      Complex.continuous_ofReal.comp (continuous_infDist_pt _)⟩
  let g : C(UnitAddTorus (Fin N), ℂ) :=
    ⟨fun z => f (x + z), f.continuous.comp (continuous_const.add continuous_id)⟩
  have hf (b : Fin N → UnitAddCircle) (hb : b ∈ H) :
      (fun z => f (b+z)) = f := by
    have he : (fun z => b + z) '' (H : Set (Fin N → UnitAddCircle)) = H := by
      ext z
      exact ⟨by rintro ⟨y,hy,rfl⟩; exact H.add_mem hb hy,
        fun hz => ⟨z-b,H.sub_mem hz hb,add_sub_cancel _ _⟩⟩
    funext z
    apply congrArg Complex.ofReal
    have h := infDist_image (x := z) (t := (H : Set (Fin N → UnitAddCircle)))
      (isometry_add_left b)
    rwa [he] at h
  by_contra! hn
  have hcoeff (w : Fin N → ℤ) : mFourierCoeff (f-g) w = 0 := by
    rw [subtract, sub_eq_zero]
    by_cases hw : ∀ b ∈ H, ∑ j, (-w) j • b j = 0
    · have he := translation f x w
      rw [(mult_one _ _).mpr (hn (-w) hw), one_mul] at he
      exact he
    push Not at hw
    obtain ⟨b,hb,hb'⟩ := hw
    have hm : mFourier (-w) b ≠ 1 := mt (mult_one _ _).mp hb'
    have vanish (a : UnitAddTorus (Fin N) → ℂ) (ha : (fun z => a (b + z)) = a) :
        mFourierCoeff a w = 0 := by
      have he := translation a b w
      rw [ha] at he
      by_contra hz
      exact hm (mul_right_cancel₀ hz (he.symm.trans (one_mul _).symm))
    rw [vanish _ (hf b hb), vanish g ?_]
    funext z
    change f (x + (b + z)) = f (x + z)
    rw [add_left_comm]
    exact congrFun (hf b hb) (x+z)

  have hs : Summable (mFourierCoeff (f-g)) := by
    rw [show mFourierCoeff (f-g) = 0 from funext hcoeff]
    exact summable_zero
  have hts := hasSum_mFourier_series_apply_of_summable (f := f-g) hs 0
  simp only [hcoeff, zero_smul, ContinuousMap.sub_apply] at hts
  have ht := sub_eq_zero.mp (hts.unique hasSum_zero)
  change f 0 = f (x + 0) at ht
  rw [add_zero] at ht
  apply hx
  apply (hc.mem_iff_infDist_zero ⟨0,H.zero_mem⟩).mpr
  exact (Complex.ofReal_injective ht.symm).trans (infDist_zero_of_mem H.zero_mem)

end NilBohr.Alweiss
end
end

/-! ## AlweissAnnihilator -/

/-! # The real annihilator of the integral relations -/

section
namespace NilBohr.Alweiss
open AddCircle

theorem subspace_from_span {N C : ℕ} (H : AddSubgroup (Torus N))
    (hc : IsClosed (H : Set (Torus N))) (W : Submodule ℝ (Fin N → ℝ))
    (hw : Module.finrank ℝ W ≤ C)
    (hsub : ∀ w : Fin N → ℤ, (∀ b ∈ H, ∑ j, w j • b j = 0) →
      (fun j => (w j : ℝ)) ∈ W) :
    ∃ V : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ ((Fin N → ℝ) ⧸ V) ≤ C ∧
      ∀ v ∈ V, (fun i => (v i : UnitAddCircle)) ∈ H := by
  let b := Module.finBasis ℝ W
  let F : (Fin N → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    { toFun := fun v i => ∑ j, (b i).val j * v j
      map_add' := by
        intro x y
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        ext i
        simp [Finset.mul_sum, mul_left_comm] }
  refine ⟨LinearMap.ker F, ?_, ?_⟩
  · rw [LinearEquiv.finrank_eq F.quotKerEquivRange]
    exact (Submodule.finrank_le _).trans (by simpa using hw)
  intro v hv
  by_contra hn
  obtain ⟨w, hw', hne⟩ := separate H hc _ hn
  apply hne
  let u : W := ⟨fun j => (w j : ℝ), hsub w hw'⟩
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun t => ∑ j, t.val j * v j
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r x; simp [mul_assoc, Finset.mul_sum] }
  have hz (i) : L (b i) = 0 := congrFun (LinearMap.mem_ker.mp hv) i
  have hzero : L u = 0 := by
    rw [← b.sum_repr u, map_sum]
    simp only [map_smul, hz, smul_zero, Finset.sum_const_zero]
  change ∑ j, (w j : ℝ) * v j = 0 at hzero
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  have he := congrArg q hzero
  simp only [map_sum, ← zsmul_eq_mul, map_zsmul, map_zero] at he
  exact he

end NilBohr.Alweiss
end

/-! ## AlweissTowerDefs -/

/-!
# Towers of commuting circle extensions

At each stage the circle acts transitively on every fiber and commutes
with the dynamics. Freeness and minimality of the ambient spaces are not
required.
-/

section
noncomputable section
namespace NilBohr.Alweiss

def CircleStep (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (T : X ≃ₜ X) (S : Y ≃ₜ Y) : Prop :=
  ∃ (p : X → Y) (τ : UnitAddCircle → X → X), Continuous p ∧
    (∀ x, p (T x) = S (p x)) ∧ Continuous (Function.uncurry τ) ∧
    (∀ x, τ 0 x = x) ∧ (∀ a b x, τ (a+b) x = τ a (τ b x)) ∧
    (∀ a x, τ a (T x) = T (τ a x)) ∧
    (∀ x y, p x = p y → ∃ a, τ a x = y)

inductive CircleTower : ℕ → (X : Type) → [TopologicalSpace X] → (X ≃ₜ X) → Prop
  | base {X : Type} [TopologicalSpace X] [Subsingleton X] (T : X ≃ₜ X) : CircleTower 0 X T
  | step {k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y}
      (h : CircleStep X Y T S) (hY : CircleTower k Y S) : CircleTower (k + 1) X T

end NilBohr.Alweiss
end
end

/-! ## AlweissTowerMinimal -/

/-!
# Minimal orbit models inside a tower

A minimal subsystem below the given point always lifts to a minimal
subsystem upstairs through the given point. Choose any minimal subsystem
over the one below, then translate it in the circle direction.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Function Set ClopenCorrespondence

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A minimal subsystem presented by an embedding. -/
structure Submodel (R : Z ≃ₜ Z) (T : X ≃ₜ X) (g : Z → X) : Prop where
  minimal : ForwardMinimal R
  cont : Continuous g
  inj : Injective g
  intertwines : Semiconj g R T

/-- Pass to the image, taking account of all possible coincidences. -/
theorem minimal_image (R : Z ≃ₜ Z) (hR : ForwardMinimal R) (S : Y ≃ₜ Y)
    {q : Z → Y} (hq : Continuous q) (hs : Semiconj q R S) :
    ∃ S' : range q ≃ₜ range q, Submodel S' S Subtype.val ∧
      Semiconj (rangeFactorization q) R S' := by
  have he : range q = S ⁻¹' range q := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨R z, hs z⟩
    · rintro ⟨z, hz⟩
      refine ⟨R.symm z, S.injective ?_⟩
      rw [← hs, R.apply_symm_apply, hz]
  let S' := S.sets he
  have h' : Semiconj (rangeFactorization q) R S' := fun z => Subtype.ext (hs z)
  refine ⟨S', ⟨?_, continuous_subtype_val, Subtype.val_injective, fun _ => rfl⟩, h'⟩
  intro y U hu hne
  obtain ⟨z, hz⟩ := rangeFactorization_surjective y
  obtain ⟨u, hu'⟩ := hne
  obtain ⟨v, hv⟩ := rangeFactorization_surjective u
  obtain ⟨n, hn, h⟩ := hR z _ (hu.preimage hq.rangeFactorization) ⟨v, show rangeFactorization q v ∈ U by rwa [hv]⟩
  refine ⟨n, hn, ?_⟩
  change rangeFactorization q (R^[n] z) ∈ U at h
  rwa [h'.iterate_right n z, hz] at h

/-- Every point of a circle tower belongs to a compact minimal subsystem. -/
theorem CircleTower.minimal_model {k : ℕ} {T : X ≃ₜ X} (h : CircleTower k X T)
    [instc : CompactSpace X] [instt : T2Space X] (x : X) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (R : Z ≃ₜ Z) (g : Z → X), Submodel R T g ∧ ∃ z, g z = x := by
  revert instc instt x
  induction h with
  | base T =>
    intro _ _ x
    refine ⟨_, inferInstance, inferInstance, inferInstance, T, id,
      ⟨?_, continuous_id, injective_id, fun _ => rfl⟩, x, rfl⟩
    intro z U _ hne
    obtain ⟨u, hu⟩ := hne
    exact ⟨1, by decide, Subsingleton.elim u (T^[1] z) ▸ hu⟩
  | @step k X Y _ _ _ _ T S h _ ih =>
    intro _ _ x
    obtain ⟨p, τ, hp, hs, hτ, h0, hadd, ht, hf⟩ := h
    obtain ⟨Z, _, _, _, R, g, hg, z, hz⟩ := ih (p x)
    have hsemi : Semiconj p T S := hs
    have hr : IsClosed (range g) := isCompact_range hg.cont |>.isClosed
    have hsub : closure (range fun n : ℕ => T^[n+1] x) ⊆ p ⁻¹' range g := by
      apply closure_minimal _ (hr.preimage hp)
      rintro _ ⟨n, rfl⟩
      refine ⟨R^[n+1] z, ?_⟩
      rw [hg.intertwines.iterate_right, hz, hsemi.iterate_right]
    obtain ⟨M, hm, hc, hne, U, huv, hu⟩ := orbit_subsystem T x
    let : CompactSpace M := isCompact_iff_compactSpace.mp hc.isCompact
    have hpx : p x ∈ p '' M := by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨w, hw⟩ := hsub (hm ha)
      by_contra he
      have hopen := (hc.isCompact.image hp).isClosed.isOpen_compl.preimage hg.cont
      obtain ⟨n, _, hn⟩ := hg.minimal w _ hopen ⟨z, show g z ∉ p '' M by rwa [hz]⟩
      have hmem := (U^[n] (⟨a,ha⟩ : M)).property
      rw [huv.iterate_right] at hmem
      apply hn
      refine ⟨_, hmem, ?_⟩
      rw [hg.intertwines.iterate_right, hw, hsemi.iterate_right]
    obtain ⟨a, ha, he⟩ := hpx
    obtain ⟨u, hux⟩ := hf a x he
    have hl (y : X) : τ (-u) (τ u y) = y := by rw [← hadd, neg_add_cancel, h0]
    have hi : Injective (τ u) := LeftInverse.injective hl
    have hcont : Continuous (τ u) := hτ.comp (continuous_const.prodMk continuous_id)
    refine ⟨M, inferInstance, inferInstance, inferInstance, U, τ u ∘ Subtype.val,
      ⟨hu, hcont.comp continuous_subtype_val, hi.comp Subtype.val_injective, ?_⟩,
      ⟨a,ha⟩, hux⟩
    intro b
    exact (congrArg (τ u) (huv b)).trans (ht u b.val)

end NilBohr.Alweiss
end
end

/-! ## AlweissVertical -/

/-!
# Integer relations on vertical increments of eigenfunctions

Inside a minimal subsystem, the vertical shifts and the increments of a
circle-valued eigenfunction form a closed subgroup of the two-torus. A
separating character yields the required relation. This works without
deciding whether the vertical stabilizer is finite or the whole circle.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Set Function

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

def Vertical (g : Z → X) (τ : UnitAddCircle → X → X) (f : Z → UnitAddCircle)
    (m n : ℤ) : Prop :=
  ∀ a z y, τ a (g z) = g y → m • (f y - f z) = n • a

variable [CompactSpace Z] [T2Space X] {R : Z ≃ₜ Z} {T : X ≃ₜ X} {g : Z → X}

theorem vertical_relation (hg : Submodel R T g) (z₀ : Z) (τ : UnitAddCircle → X → X)
    (hτ : Continuous (uncurry τ)) (h0 : ∀ x, τ 0 x = x)
    (hadd : ∀ a b x, τ (a+b) x = τ a (τ b x)) (ht : ∀ a x, τ a (T x) = T (τ a x))
    {f : Z → UnitAddCircle} (hf : Continuous f)
    {u : UnitAddCircle} (he : ∀ z, f (R z) = f z + u) :
    ∃ m n : ℤ, m ≠ 0 ∧ Vertical g τ f m n := by
  let K := range (fun z => (g z, f z))
  have hK : IsClosed K := (isCompact_range (hg.cont.prodMk hf)).isClosed
  let G (b : Fin 2 → UnitAddCircle) (z : Z) := (τ (b 0) (g z), f z + b 1)
  have hG (b : Fin 2 → UnitAddCircle) : Continuous (G b) :=
    (hτ.comp (continuous_const.prodMk hg.cont)).prodMk (hf.add continuous_const)
  have hall (b : Fin 2 → UnitAddCircle) (z : Z) (hz : G b z ∈ K) : ∀ y, G b y ∈ K := by
    have hinv : MapsTo R (G b ⁻¹' K) (G b ⁻¹' K) := by
      intro y hy
      obtain ⟨w, hw⟩ := hy
      have h1 : g w = τ (b 0) (g y) := congrArg Prod.fst hw
      have h2 : f w = f y + b 1 := congrArg Prod.snd hw
      refine ⟨R w, Prod.ext ?_ ?_⟩
      · change g (R w) = τ (b 0) (g (R y))
        rw [hg.intertwines, hg.intertwines, ht, h1]
      · change f (R w) = f (R y) + b 1
        rw [he, he, h2, add_right_comm]
    intro y
    by_contra h
    obtain ⟨n, _, hn⟩ := hg.minimal z _ (hK.preimage (hG b)).isOpen_compl ⟨y, h⟩
    exact hn (hinv.iterate n hz)
  let H : AddSubgroup (Fin 2 → UnitAddCircle) := {
    carrier := {b | G b z₀ ∈ K}
    zero_mem' := ⟨z₀, by simp [G, h0]⟩
    add_mem' := by
      intro b c hb hc
      obtain ⟨w, hw⟩ := hall c z₀ hc z₀
      obtain ⟨v, hv⟩ := hall b z₀ hb w
      have h1 : g w = τ (c 0) (g z₀) := congrArg Prod.fst hw
      have h2 : f w = f z₀ + c 1 := congrArg Prod.snd hw
      refine ⟨v, hv.trans ?_⟩
      simp only [G, h1, h2, Pi.add_apply, hadd, add_assoc, add_comm (c 1) (b 1)]
    neg_mem' := by
      intro b hb
      obtain ⟨w, hw⟩ := hall b z₀ hb z₀
      have h1 : g w = τ (b 0) (g z₀) := congrArg Prod.fst hw
      have h2 : f w = f z₀ + b 1 := congrArg Prod.snd hw
      apply hall (-b) w _ z₀
      exact ⟨z₀, by simp [G, h1, h2, ← hadd, h0]⟩ }
  have hc : IsClosed (H : Set (Fin 2 → UnitAddCircle)) := by
    have h0c : Continuous (fun b : Fin 2 → UnitAddCircle => b 0) := continuous_apply _
    have h1c : Continuous (fun b : Fin 2 → UnitAddCircle => b 1) := continuous_apply _
    have hg' : Continuous (fun b : Fin 2 → UnitAddCircle => G b z₀) :=
      (hτ.comp (h0c.prodMk (continuous_const (y := g z₀)))).prodMk
        ((continuous_const (y := f z₀)).add h1c)
    exact hK.preimage hg'
  let c : UnitAddCircle := ((1/2 : ℝ) : UnitAddCircle)
  have hne : c ≠ 0 := by
    intro hc'
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hc'
    rw [zsmul_eq_mul, mul_one] at hn
    have hlt : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    have hgt : 0 < n := by exact_mod_cast (show 0 < (n : ℝ) by linarith)
    omega
  let b : Fin 2 → UnitAddCircle := ![0, c]
  have hb : b ∉ H := by
    intro h
    obtain ⟨w, hw⟩ := hall b z₀ h z₀
    have h1 : g w = τ 0 (g z₀) := congrArg Prod.fst hw
    have h2 : f w = f z₀ + c := congrArg Prod.snd hw
    rw [h0] at h1
    rw [hg.inj h1] at h2
    exact hne (add_left_cancel (h2.symm.trans (add_zero _).symm))
  obtain ⟨w, hw, hne'⟩ := separate H hc b hb
  refine ⟨w 1, - w 0, ?_, ?_⟩
  · intro h
    exact hne' (by simp [Fin.sum_univ_two, b, h])
  intro a z y hy
  let d : Fin 2 → UnitAddCircle := ![a, f y - f z]
  have hd : d ∈ H := by
    apply hall d z _ z₀
    exact ⟨y, by simp [G, d, hy]⟩
  have h := hw d hd
  rw [Fin.sum_univ_two] at h
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right h

end NilBohr.Alweiss
end
end

/-! ## AlweissSpectrumDefs -/

/-! # Eigenvalues parametrized by integer rows -/

section
noncomputable section
namespace NilBohr.Alweiss

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {N : ℕ}

def rowValue (a : Torus N) (w : Fin N → ℤ) : UnitAddCircle := ∑ i, w i • a i

def realRow (w : Fin N → ℤ) : Fin N → ℝ := fun i => (w i : ℝ)

def IsEigen (T : X ≃ₜ X) (u : UnitAddCircle) (f : X → UnitAddCircle) : Prop :=
  Continuous f ∧ ∀ z, f (T z) = f z + u

/-- A real vector space of rows capturing every eigenvalue at the fixed
list of frequencies. -/
def SpectrumBound (R : Z ≃ₜ Z) (a : Torus N) (D : ℕ) : Prop :=
  ∃ W : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ W ≤ D ∧
    ∀ w : Fin N → ℤ, ∀ f, IsEigen R (rowValue a w) f → realRow w ∈ W

end NilBohr.Alweiss
end
end

/-! ## AlweissSpectrumBase -/

/-! # The spectrum of a one-point system -/

section
noncomputable section
namespace NilBohr.Alweiss

theorem spectrum_base {Z : Type} [TopologicalSpace Z] [Subsingleton Z]
    (R : Z ≃ₜ Z) (z : Z) {s t : Prefix} (hind : IndependentTail s t) :
    SpectrumBound R (torusPoint t.len t.freq) s.len := by
  let F : (Fin s.len → ℝ) →ₗ[ℝ] (Fin t.len → ℝ) :=
    { toFun := fun v i => if hi : i.val < s.len then v ⟨i.val,hi⟩ else 0
      map_add' := by intro x y; ext i; by_cases h : i.val < s.len <;> simp [h]
      map_smul' := by intro r v; ext i; by_cases h : i.val < s.len <;> simp [h] }
  refine ⟨LinearMap.range F, (LinearMap.finrank_range_le F).trans (by simp), ?_⟩
  intro w f he
  have hz : rowValue (torusPoint t.len t.freq) w = 0 := by
    have h := he.2 z
    rw [Subsingleton.elim (R z) z] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let a : ℕ → ℤ := fun i => if hi : i < t.len then w ⟨i,hi⟩ else 0
  have ha (i : Fin t.len) : a i = w i := by simp [a]
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  have hzero : q (∑ j ∈ Finset.range t.len, (a j : ℝ) * t.freq j) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (a j : ℝ) * t.freq j)]
    simp only [map_sum, ha, ← zsmul_eq_mul, map_zsmul]
    exact hz
  obtain ⟨l,hl⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (show
    ((∑ j ∈ Finset.range t.len, (a j : ℝ) * t.freq j : ℝ) : UnitAddCircle) = 0 from hzero)
  have hsub := hind a l (by simpa only [zsmul_eq_mul,mul_one] using hl.symm)
  refine ⟨fun i => (a i : ℝ), ?_⟩
  ext i
  change (if hi : i.val < s.len then ((a (⟨i.val,hi⟩ : Fin s.len) : ℤ) : ℝ) else 0) = (w i : ℝ)
  by_cases hi : i.val < s.len
  · rw [dite_eq_left hi]; exact congrArg Int.cast (ha i)
  · rw [dite_eq_right hi, ← ha, hsub _ (le_of_not_gt hi) i.isLt, Int.cast_zero]

end NilBohr.Alweiss
end
end

/-! ## AlweissRank -/

/-!
# Passing from a dimension bound to graph coordinates

We take pivot indices by extending the empty independent family in the
quotient. The free indices are their complement. Only the number of pivots,
and not the size of any matrix coefficient, enters the proof.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Finset TopologicalSpace

/-- A real vector subspace of codimension at most `C` contains a graph
with at least `N - C` free coordinates. -/
theorem graph_in_subspace {N C : ℕ} (V : Submodule ℝ (Fin N → ℝ))
    (hV : Module.finrank ℝ ((Fin N → ℝ) ⧸ V) ≤ C) :
    ∃ G : Graph C, G.free ⊆ range N ∧ N ≤ G.free.card + C ∧
      ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → (fun i : Fin N => G.point x i) ∈ V := by
  classical
  let e : Fin N → Fin N → ℝ := fun i => Pi.single i 1
  let v := fun i => V.mkQ (e i)
  obtain ⟨I, _, _, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ v) (Set.empty_subset (Set.univ : Set (Fin N)))
  have hI : Fintype.card I ≤ C := (LinearIndependent.fintype_card_le_finrank hli).trans hV
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin C) by simpa using hI)
  let dep := Function.extend ι (fun i : I => i.val.val) (fun _ => 0)
  have hdep (i : I) : dep (ι i) = i.val.val := ι.injective.extend_apply _ _ i
  have hex (i : Fin N) : ∃ c : I → ℝ, ∑ j : I, c j • v j = v i := by
    have h : v i ∈ Submodule.span ℝ (v '' I) := hspan ⟨i, Set.mem_univ _, rfl⟩
    rw [Set.image_eq_range] at h
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  choose c hc using hex
  let w := fun i : Fin N => ∑ j : I, c i j • e j
  have hw (i : Fin N) : e i - w i ∈ V := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
    unfold w
    rw [map_sum]
    simp only [map_smul]
    exact (hc i).symm
  let A (i j : ℕ) := if hi : i < N then
      if hj : j < N then - w ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hA (i j : Fin N) : A i j = - w i j := by simp [A]
  have hzero (i j : ℕ) (hj : j ∉ univ.image dep) : A i j = 0 := by
    by_cases hi : i < N
    · by_cases h : j < N
      · rw [hA ⟨i, hi⟩ ⟨j, h⟩]
        unfold w
        rw [Finset.sum_apply, neg_eq_zero]
        apply sum_eq_zero
        intro b _
        have hb : (⟨j,h⟩ : Fin N) ≠ b.val := by
          intro he
          exact hj (mem_image.mpr ⟨ι b, mem_univ _, (hdep b).trans (congrArg Fin.val he.symm)⟩)
        simp [e, hb]
      · simp [A, hi, h]
    · simp [A, hi]
  let K := I.toFinsetᶜ
  let G : Graph C := ⟨K.image Fin.val, dep, A, hzero⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr j.isLt
  · change N ≤ (K.image Fin.val).card + C
    rw [card_image_of_injective _ Fin.val_injective]
    unfold K
    rw [card_compl, Fintype.card_fin, Set.toFinset_card]
    omega
  intro x hx
  have hsum : (fun i : Fin N => G.point x i) =
      ∑ j ∈ K, x j • (e j - w j) := by
    ext i
    have he : ∑ j ∈ K, x j * e j i = x i := by
      simp only [e, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq]
      split
      · rfl
      · rename_i hi
        apply Eq.symm
        apply hx
        intro hm
        obtain ⟨b, hb, heq⟩ := mem_image.mp hm
        exact hi (Fin.val_injective heq ▸ hb)
    change x i + ∑ j ∈ K.image Fin.val, x j * A j i = _
    rw [sum_image Fin.val_injective.injOn, Finset.sum_apply]
    simp only [hA, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, mul_neg,
      sum_sub_distrib, sum_neg_distrib, he]
    rw [sub_eq_add_neg]
  rw [hsum]
  exact V.sum_mem fun i _ => V.smul_mem _ (hw i)

/-- Dimension bound for a closed subgroup whose quotient rotation occurs
as a factor of a nilrotation of dimension at most `D`. The map is not
required to be surjective. The allowance of `s.len` old coordinates
accounts for any relations among the frequencies already chosen. -/
def RankInput : Prop :=
  ∀ D : ℕ, ∀ s t : Prefix, s.Extends t → IndependentTail s t →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      (T : X ≃ₜ X), IsNilDim D X T → ForwardMinimal T →
    ∀ H : AddSubgroup (Torus t.len), IsClosed (H : Set (Torus t.len)) →
    ∀ π : X → Torus t.len ⧸ H, Continuous π →
      (∀ y, π (T y) = π y + (torusPoint t.len t.freq : Torus t.len ⧸ H)) →
      ∃ V : Submodule ℝ (Fin t.len → ℝ),
        Module.finrank ℝ ((Fin t.len → ℝ) ⧸ V) ≤ D + s.len ∧
        ∀ v ∈ V, (fun i => (v i : UnitAddCircle)) ∈ H

theorem graphRank_of_rank (h : RankInput) : GraphRankInput := by
  intro D s
  refine ⟨D + s.len, ?_⟩
  intro t hst hind X τ hc hm hn T hT hmin H hH π hπ hfactor
  obtain ⟨V, hV, hsub⟩ := h D s t hst hind X T hT hmin H hH π hπ hfactor
  obtain ⟨G, hfree, hcard, hg⟩ := graph_in_subspace V hV
  exact ⟨G, hfree, hcard, fun x hx => hsub _ (hg x hx)⟩

theorem seed_of_rank (horbit : BoundedOrbitInput) (hrank : RankInput) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  seed_of_orbits horbit (graphRank_of_rank hrank)

end NilBohr.Alweiss
end
end

/-! ## AlweissRow -/

/-! # Lifting the annihilating characters to eigenfunctions -/

section
noncomputable section
namespace NilBohr.Alweiss

variable {X : Type} [TopologicalSpace X] {N D : ℕ}

def rowHom (w : Fin N → ℤ) : Torus N →+ UnitAddCircle where
  toFun := fun a => rowValue a w
  map_zero' := by simp [rowValue]
  map_add' := by intro a b; simp [rowValue, smul_add, Finset.sum_add_distrib]

theorem row_eigen {T : X ≃ₜ X} {a : Torus N} (H : AddSubgroup (Torus N))
    {π : X → Torus N ⧸ H} (hπ : Continuous π)
    (he : ∀ z, π (T z) = π z + (a : Torus N ⧸ H))
    (w : Fin N → ℤ) (hw : ∀ b ∈ H, ∑ j, w j • b j = 0) :
    ∃ f, IsEigen T (rowValue a w) f := by
  have hk : H ≤ (rowHom w).ker := fun b hb => hw b hb
  let q := QuotientAddGroup.lift H (rowHom w) hk
  have hc : Continuous (rowHom w) := by
    unfold rowHom
    change Continuous fun b : Torus N => ∑ i, w i • b i
    fun_prop
  have hq : Continuous q := by
    apply (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr
    exact hc
  refine ⟨q ∘ π, hq.comp hπ, ?_⟩
  intro z
  rw [Function.comp_apply, he, map_add]
  rfl

theorem SpectrumBound.graph {T : X ≃ₜ X} {a : Torus N} (h : SpectrumBound T a D)
    (H : AddSubgroup (Torus N)) (hc : IsClosed (H : Set (Torus N)))
    {π : X → Torus N ⧸ H} (hπ : Continuous π)
    (he : ∀ z, π (T z) = π z + (a : Torus N ⧸ H)) :
    ∃ G : Graph D, G.free ⊆ Finset.range N ∧ N ≤ G.free.card + D ∧
      ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → torusPoint N (G.point x) ∈ H := by
  obtain ⟨W, hw, hW⟩ := h
  have hs (w : Fin N → ℤ) (hb : ∀ b ∈ H, ∑ j, w j • b j = 0) :
      (fun j => (w j : ℝ)) ∈ W := by
    obtain ⟨f,hf⟩ := row_eigen H hπ he w hb
    exact hW w f hf
  obtain ⟨V, hv, hsub⟩ := subspace_from_span H hc W hw hs
  obtain ⟨G,hg,hcard,hmem⟩ := graph_in_subspace V hv
  exact ⟨G,hg,hcard,fun x hx => hsub _ (hmem x hx)⟩

end NilBohr.Alweiss
end
end

/-! ## AlweissSpectrum -/

/-!
# The rank of eigenvalues on a tower of circle extensions

For a fixed vector of frequencies we consider all integer rows evaluating
to eigenvalues. At one step of the tower we cancel the vertical increment
of each eigenfunction against that of a fixed pivot. The new eigenfunctions
descend to the base system. Thus the dimension of the span of these rows
increases by at most one per step.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Function Set

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {N : ℕ}

theorem rowValue_sub (a : Torus N) (w w' : Fin N → ℤ) (m n : ℤ) :
    rowValue a (m • w - n • w') = m • rowValue a w - n • rowValue a w' := by
  simp [rowValue, Finset.smul_sum, sub_smul, mul_smul, Finset.sum_sub_distrib]

theorem realRow_sub (w w' : Fin N → ℤ) (m n : ℤ) :
    realRow (m • w - n • w') = (m : ℝ) • realRow w - (n : ℝ) • realRow w' := by
  ext i
  simp [realRow]

theorem IsEigen.sub {T : X ≃ₜ X} {u v : UnitAddCircle} {f g : X → UnitAddCircle}
    (hf : IsEigen T u f) (hg : IsEigen T v g) (m n : ℤ) :
    IsEigen T (m • u - n • v) (fun z => m • f z - n • g z) := by
  refine ⟨((continuous_zsmul m).comp hf.1).sub ((continuous_zsmul n).comp hg.1), ?_⟩
  intro z
  dsimp only
  rw [hf.2, hg.2, smul_add, smul_add]
  abel

theorem eigen_descend [CompactSpace Z] [T2Space Y] {R : Z ≃ₜ Z}
    (q : Z → Y) (hq : Continuous q) (R' : range q ≃ₜ range q)
    (hs : Semiconj (rangeFactorization q) R R')
    {u : UnitAddCircle} {f : Z → UnitAddCircle} (hf : IsEigen R u f)
    (h : ∀ z w, q z = q w → f z = f w) :
    ∃ f' : range q → UnitAddCircle, IsEigen R' u f' := by
  let p := rangeFactorization q
  have hp : Surjective p := rangeFactorization_surjective
  have hc : Continuous p := hq.rangeFactorization
  choose g hg using (show Surjective p from hp)
  have he (z : Z) : f (g (p z)) = f z := h _ _ (congrArg Subtype.val (hg (p z)))
  refine ⟨f ∘ g, ?_, ?_⟩
  · apply (hc.isClosedMap.isQuotientMap hc hp).continuous_iff.mpr
    rw [show (f ∘ g) ∘ p = f from funext he]
    exact hf.1
  intro y
  obtain ⟨z, rfl⟩ := hp y
  change f (g (R' (p z))) = f (g (p z)) + u
  rw [← show p (R z) = R' (p z) from hs z, he, he, hf.2]

theorem one_step [CompactSpace Z] [T2Space X] [T2Space Y]
    {R : Z ≃ₜ Z} {T : X ≃ₜ X} {g : Z → X} (hg : Submodel R T g) (z₀ : Z)
    (p : X → Y) (hp : Continuous p) (τ : UnitAddCircle → X → X)
    (hτ : Continuous (uncurry τ)) (h0 : ∀ x, τ 0 x = x)
    (hadd : ∀ a b x, τ (a+b) x = τ a (τ b x)) (ht : ∀ a x, τ a (T x) = T (τ a x))
    (hfib : ∀ x y, p x = p y → ∃ a, τ a x = y)
    (R' : range (p ∘ g) ≃ₜ range (p ∘ g))
    (hs : Semiconj (rangeFactorization (p ∘ g)) R R')
    {a : Torus N} {D : ℕ} (hb : SpectrumBound R' a D) :
    SpectrumBound R a (D + 1) := by
  classical
  obtain ⟨W, hW, hbound⟩ := hb
  have eliminate (w : Fin N → ℤ) (f : Z → UnitAddCircle) (hf : IsEigen R (rowValue a w) f)
      (h : ∀ z y, p (g z) = p (g y) → f z = f y) : realRow w ∈ W := by
    obtain ⟨f', hf'⟩ := eigen_descend (p ∘ g) (hp.comp hg.cont) R' hs hf h
    exact hbound w f' hf'
  have undo (U : Submodule ℝ (Fin N → ℝ)) (w : Fin N → ℤ) (m : ℤ) (hm : m ≠ 0)
      (h : (m : ℝ) • realRow w ∈ U) : realRow w ∈ U := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    simpa only [inv_smul_smul₀ hm'] using U.smul_mem (m : ℝ)⁻¹ h
  by_cases hpivot : ∃ (v : Fin N → ℤ) (f : Z → UnitAddCircle) (r s : ℤ),
      IsEigen R (rowValue a v) f ∧ r ≠ 0 ∧ s ≠ 0 ∧ Vertical g τ f r s
  · obtain ⟨v, l, r, s, hl, _, hs', hvert⟩ := hpivot
    let U := W ⊔ Submodule.span ℝ {realRow v}
    have hW' : W ≤ U := le_sup_left
    have hv : realRow v ∈ U := (le_sup_right : Submodule.span ℝ {realRow v} ≤ U)
      (Submodule.subset_span (Set.mem_singleton _))
    refine ⟨U, ?_, ?_⟩
    · have hd : Module.finrank ℝ (Submodule.span ℝ {realRow v}) ≤ 1 := by
        simpa using (finrank_span_le_ncard (R := ℝ) {realRow v} (finite_singleton _))
      have hh := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {realRow v})
      unfold U
      omega
    intro w f hf
    obtain ⟨m, n, hm, hmn⟩ := vertical_relation hg z₀ τ hτ h0 hadd ht hf.1 hf.2
    have hnew : IsEigen R (rowValue a ((s*m) • w - (n*r) • v))
        (fun z => (s*m) • f z - (n*r) • l z) := by
      rw [rowValue_sub]
      exact hf.sub hl _ _
    have h := eliminate _ _ hnew (by
      intro z y he
      obtain ⟨b, hb⟩ := hfib _ _ he
      have heq : (s*m) • (f y - f z) = (n*r) • (l y - l z) := by
        rw [mul_smul, mul_smul, hmn b z y hb, hvert b z y hb, smul_comm]
      rw [smul_sub, smul_sub] at heq
      exact (sub_eq_sub_iff_sub_eq_sub.mp heq).symm)
    rw [realRow_sub] at h
    apply undo U w (s*m) (mul_ne_zero hs' hm)
    simpa only [sub_add_cancel] using U.add_mem (hW' h) (U.smul_mem ((n*r : ℤ) : ℝ) hv)
  refine ⟨W, hW.trans (Nat.le_succ _), ?_⟩
  intro w f hf
  obtain ⟨m, n, hm, hmn⟩ := vertical_relation hg z₀ τ hτ h0 hadd ht hf.1 hf.2
  have hn : n = 0 := Classical.byContradiction fun hn => hpivot ⟨w, f, m, n, hf, hm, hn, hmn⟩
  have hnew : IsEigen R (rowValue a (m • w - (0 : ℤ) • w))
      (fun z => m • f z - (0 : ℤ) • f z) := by
    rw [rowValue_sub]
    exact hf.sub hf _ _
  have h := eliminate _ _ hnew (by
    intro z y he
    obtain ⟨b, hb⟩ := hfib _ _ he
    have hz := hmn b z y hb
    simp only [hn, zero_smul, smul_sub, sub_eq_zero] at hz
    simp [hz])
  rw [realRow_sub, Int.cast_zero, zero_smul, sub_zero] at h
  exact undo W w m hm h

/-- Each circle layer contributes at most one independent eigenvalue, even
after passing to a minimal subsystem of the tower. -/
theorem CircleTower.spectrum {X : Type} [TopologicalSpace X] [hX : T2Space X]
    {T : X ≃ₜ X} {k : ℕ} (h : CircleTower k X T)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {R : Z ≃ₜ Z} {g : Z → X}
    (hg : Submodel R T g) (z₀ : Z) {s t : Prefix} (hind : IndependentTail s t) :
    SpectrumBound R (torusPoint t.len t.freq) (s.len + k) := by
  revert hX Z
  induction h with
  | base T =>
    intro _ Z _ _ R g hg z₀
    have : Subsingleton Z := ⟨fun a b => hg.inj (Subsingleton.elim (g a) (g b))⟩
    exact spectrum_base R z₀ hind
  | @step k X Y _ _ _ _ T S h _ ih =>
    intro _ Z _ _ R g hg z₀
    obtain ⟨p, τ, hp, hsemi, hτ, h0, hadd, ht, hfib⟩ := h
    have hq : Continuous (p ∘ g) := hp.comp hg.cont
    have hqs : Semiconj (p ∘ g) R S := by
      intro z
      exact (congrArg p (hg.intertwines z)).trans (hsemi (g z))
    obtain ⟨R', hR', hs⟩ := minimal_image R hg.minimal S hq hqs
    let : CompactSpace (range (p ∘ g)) := isCompact_iff_compactSpace.mp (isCompact_range hq)
    have hb := ih hR' (rangeFactorization (p ∘ g) z₀)
    exact one_step hg z₀ p hp τ hτ h0 hadd ht hfib R' hs hb

end NilBohr.Alweiss
end
end

/-! ## AlweissTowers -/

/-! # The recurrence construction from bounded circle towers -/

section
noncomputable section
namespace NilBohr.Alweiss

open SizeFunction PolynomialRounding WeightedMatrices ReverseModels

def TowerModels : Prop :=
  ∀ V : ℕ, ∃ D : ℕ, ∀ n : ℕ, n ≤ V → ∀ a : Fin n → ℕ, StrictMono a →
    (∀ i, a i ≤ V) → ∀ B : Matrix (Fin n) (Fin n) ℝ, UnitUpper B →
    ∃ (k : ℕ) (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (T : X ≃ₜ X), k ≤ D ∧ CircleTower k X T ∧
        ∃ (x : X) (F : X → ℝ), Continuous F ∧ ∀ d : ℕ, F (T^[d] x) = size (dilate a (d : ℝ) B)

/-- The scalar size observable is needed only along one orbit, so it
suffices to pass to a minimal subsystem through that orbit's basepoint. -/
theorem graph_of_towers (hmodel : TowerModels) :
    GraphInput := by
  intro s k
  obtain ⟨D, hD⟩ := hmodel (k * (k + 1) * (k + 1))
  refine ⟨s.len + D, ?_⟩
  intro L
  obtain ⟨t, hst, hlen, hind⟩ := independent_extension s (s.len + D + L)
  refine ⟨t, hst, ?_⟩
  intro m _ hmk P hP
  obtain ⟨n, hn, a, B, ha, hb, hB, hdec⟩ := bounded_decoder (D := k) P
    (fun i => (degree_le_complexity (P i)).trans (hP i))
  have hm : m * (k + 1) * (k + 1) ≤ k * (k + 1) * (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmk)
  obtain ⟨r, X, τ, hc, hmtr, T, hr, hT, x, F, hF, hvalue⟩ :=
    hD n (hn.trans hm) a ha (fun i => (hb i).trans hm) B hB
  obtain ⟨Z, τ', hc', ht', R, g, hg, z, hz⟩ := hT.minimal_model x
  have hval (d : ℕ) : (F ∘ g) (R^[d] z) = size (dilate a (d : ℝ) B) := by
    rw [Function.comp_apply, hg.intertwines.iterate_right, hz, hvalue]
  have hzero : (F ∘ g) z = 0 := by
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, dilate_zero a ha B hB,
      NilSystems.size_one] using hval 0
  obtain ⟨H, π, hH, hπ, hfactor, hfiber⟩ :=
    joint_fiber R hg.minimal (torusPoint t.len t.freq) z
  obtain ⟨W,hw,he⟩ := hT.spectrum hg z hind
  have hspec : SpectrumBound R (torusPoint t.len t.freq) (s.len + D) :=
    ⟨W,hw.trans (Nat.add_le_add_left hr _),he⟩
  obtain ⟨G, hfree, hcount, hgraph⟩ := hspec.graph H hH hπ hfactor
  refine ⟨G, hfree, by omega, ?_⟩
  intro y hy ε hε
  have hδ : 0 < (min (1/2) ε)^2 := by positivity
  obtain ⟨d, hd, hsmall, hw⟩ :=
    approximate_fiber R (hF.comp hg.cont) hzero (hfiber _ (hgraph y hy)) hε hδ
  rw [hval] at hsmall
  exact ⟨d, hd, hdec d hd ε hε hsmall, hw⟩

end NilBohr.Alweiss
end
end

/-! ## PolynomialReduction -/

/-!
# Reducing the coefficients of polynomial matrix orbits

Upon right multiplication by a unitriangular polynomial with integral
coefficients, every entry of a weighted polynomial matrix has coefficients
in the unit interval. This operation preserves the degree bounds and the
size sequence at all integer times. The proof runs up the rows and reduces
all coefficients of a given entry at once.
-/

section
noncomputable section

namespace NilBohr.PolynomialReduction

open Polynomial WeightedMatrices PolynomialRounding SizeFunction TriangularReturns

variable {n : ℕ}

abbrev PMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ[X]

/-- Reduce all coefficients of a polynomial modulo the integers. -/
theorem coefficient_reduction (p : ℝ[X]) (D : ℕ) (hp : p.natDegree ≤ D) :
    ∃ c : ℝ[X], c.natDegree ≤ D ∧ (∀ z : ℤ, IsIntegralReal (c.eval z)) ∧
      ∀ j : ℕ, (p + c).coeff j ∈ Set.Icc (0 : ℝ) 1 := by
  let v : Fin (D+1) → ℝ := fun j => -(⌊p.coeff j⌋ : ℝ)
  let c := coefficientPolynomial D v
  have hc : c.natDegree ≤ D := coefficientPolynomial_natDegree_le _ _
  refine ⟨c, hc, ?_, ?_⟩
  · intro z
    rw [show c = coefficientPolynomial D v from rfl, coefficientPolynomial_eval]
    apply IsIntegralReal.sum
    intro j _
    exact (IsIntegralReal.intCast _).neg.mul ⟨z ^ (j : ℕ), by push_cast; rfl⟩
  · intro j
    rw [coeff_add]
    by_cases hj : j < D+1
    · have cv : c.coeff j = -(⌊p.coeff j⌋ : ℝ) :=
        coefficientPolynomial_coeff D v ⟨j,hj⟩
      rw [cv]
      constructor <;> linarith [Int.floor_le (p.coeff j), Int.lt_floor_add_one (p.coeff j)]
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega),
        coeff_eq_zero_of_natDegree_lt (show c.natDegree < j by omega)]
      norm_num

/-- The dependency of an entry in the right product is triangular. -/
theorem split_entry (A B C : PMat n) (hA : UnitUpper A) (i j : Fin n)
    (hmatch : ∀ k, i < k → B k j = C k j) :
    (A * B) i j = ((A * C) i j - C i j) + B i j := by
  have he : (A * B) i j - (A * C) i j = B i j - C i j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [hA.2 i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hki | hik
      · simp [hA.1 i k hki]
      · simp [hmatch k hik]
    · simp
  rw [sub_eq_iff_eq_add.mp he]
  abel

/-- A polynomial matrix with the specified degree bounds has an equivalent
representative with all strict upper coefficients in the unit interval. -/
theorem bounded_correction (a : Fin n → ℕ) (ha : Monotone a)
    (A : PMat n) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    ∃ C : PMat n, UnitUpper C ∧ DegreeBound a C ∧ IntegerValued C ∧
      ∀ i j, i < j → ∀ k, ((A * C) i j).coeff k ∈ Set.Icc (0 : ℝ) 1 := by
  have stage : ∀ g : ℕ, ∃ C : PMat n, UnitUpper C ∧ DegreeBound a C ∧ IntegerValued C ∧
      ∀ i j, n ≤ i.val + g → i < j →
        ∀ k, ((A * C) i j).coeff k ∈ Set.Icc (0 : ℝ) 1 := by
    intro g
    induction g with
    | zero =>
      refine ⟨1, unitUpper_one, degreeBound_one a, integerValued_one, ?_⟩
      intro i j hrow
      have := i.isLt
      omega
    | succ g ih =>
      obtain ⟨C, hC, hdC, hiC, hc⟩ := ih
      let p (i j : Fin n) := (A * C) i j - C i j
      have hm (i j : Fin n) : (p i j).natDegree ≤ a j - a i :=
        (natDegree_sub_le _ _).trans
          (max_le (degreeBound_mul a ha _ _ hA.1 hC.1 hdA hdC i j) (hdC i j))
      choose c hdeg hint hred using fun i j => coefficient_reduction (p i j) _ (hm i j)
      let B : PMat n := fun i j =>
        if i.val + g + 1 = n ∧ i < j then c i j else C i j
      refine ⟨B, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro i j hji
          simp [B, not_lt_of_ge hji.le, hC.1 i j hji]
        · intro i
          simp [B, hC.2 i]
      · intro i j
        unfold B
        split
        · exact hdeg i j
        · exact hdC i j
      · intro z i j
        change IsIntegralReal ((B i j).eval z)
        unfold B
        split
        · exact hint i j z
        · exact hiC z i j
      · intro i j hrow hij k
        have hmatch (l : Fin n) (hil : i < l) : B l j = C l j := by
          have hil' : i.val < l.val := hil
          have hv : l.val + g + 1 ≠ n := by omega
          simp [B, hv]
        rw [split_entry A B C hA i j hmatch]
        by_cases hnew : i.val + g + 1 = n
        · rw [show B i j = c i j from ite_eq_left ⟨hnew,hij⟩]
          exact hred i j k
        · rw [show B i j = C i j from ite_eq_right (fun h => hnew h.1), sub_add_cancel]
          exact hc i j (by omega) hij k
  obtain ⟨C, hC, hdC, hiC, hc⟩ := stage n
  exact ⟨C, hC, hdC, hiC, fun i j h => hc i j (by omega) h⟩

/-- Coefficient reduction preserves all integer-time sizes. -/
theorem normalize (a : Fin n → ℕ) (ha : Monotone a)
    (A : PMat n) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    ∃ Q : PMat n, UnitUpper Q ∧ DegreeBound a Q ∧
      (∀ i j, i < j → ∀ k, (Q i j).coeff k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ z : ℤ, size (evalMat A z) = size (evalMat Q z) := by
  obtain ⟨C, hC, hdC, hiC, hc⟩ := bounded_correction a ha A hA hdA
  refine ⟨A * C, unitUpper_mul A C hA hC, degreeBound_mul a ha _ _ hA.1 hC.1 hdA hdC,
    hc, ?_⟩
  intro z
  rw [evalMat_mul]
  exact (size_mul_lattice _ ⟨_, unitUpper_evalMat C hC _, hiC z⟩).symm

end NilBohr.PolynomialReduction
end
end

/-! ## PolynomialGroup -/

/-!
# Weighted polynomial unitriangular groups

The group consists of real polynomial matrices with triangular degree
bounds, with the topology of evaluation at all real times. Integer-valued
matrices form a cocompact lattice. For our tower construction we only need
compactness for subgroups containing the integer-valued matrices.
-/

section
noncomputable section

namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding SizeFunction TriangularReturns
open WeightedInverse BoundedStepRounding PolynomialReduction TopologicalSpace

variable {n : ℕ} {a : Fin n → ℕ}

structure G {a : Fin n → ℕ} (h : Monotone a) where
  mat : PMat n
  upper : UnitUpper mat
  bound : DegreeBound a mat

variable {h : Monotone a}

@[ext] theorem G.ext {A B : G h} (e : A.mat = B.mat) : A = B := by
  cases A
  cases B
  cases e
  rfl

instance : Group (G h) where
  one := ⟨1, unitUpper_one, degreeBound_one a⟩
  mul A B := ⟨A.mat * B.mat, unitUpper_mul _ _ A.upper B.upper,
    degreeBound_mul a h _ _ A.upper.1 B.upper.1 A.bound B.bound⟩
  inv A := ⟨inverseSeries A.mat, inverseSeries_unitUpper _ A.upper,
    inverseSeries_degreeBound a h _ A.upper A.bound⟩
  one_mul A := G.ext (one_mul A.mat)
  mul_one A := G.ext (mul_one A.mat)
  mul_assoc A B C := G.ext (mul_assoc A.mat B.mat C.mat)
  inv_mul_cancel A := G.ext (inverseSeries_mul _ A.upper)

def val (A : G h) (t : ℝ) : Mat n := evalMat A.mat t

theorem unit_val (A : G h) (t : ℝ) : UnitUpper (val A t) := unitUpper_evalMat _ A.upper _

@[simp] theorem val_mul (A B : G h) (t : ℝ) :
    val (A * B) t = val A t * val B t := evalMat_mul A.mat B.mat t

@[simp] theorem val_one (t : ℝ) : val (1 : G h) t = 1 := by
  ext i j
  change ((1 : PMat n) i j).eval t = _
  by_cases e : i = j <;> simp [Matrix.one_apply, e]

theorem val_ext {A B : G h} (he : ∀ t, val A t = val B t) : A = B := by
  apply G.ext
  apply Matrix.ext
  intro i j
  exact Polynomial.funext fun t => congrFun (congrFun (he t) i) j

@[simp] theorem val_inv (A : G h) (t : ℝ) :
    val A⁻¹ t = inverseSeries (val A t) := by
  calc
    _ = val A⁻¹ t * (val A t * inverseSeries (val A t)) := by
      rw [mul_inverseSeries _ (unit_val A t), mul_one]
    _ = _ := by rw [← mul_assoc, ← val_mul, inv_mul_cancel, val_one, one_mul]

instance : TopologicalSpace (G h) := induced val inferInstance

theorem continuous_val (t : ℝ) : Continuous (fun A : G h => val A t) :=
  (continuous_apply t).comp (show Continuous (@val n a h) from continuous_induced_dom)

theorem continuous_to_group {X : Type*} [TopologicalSpace X] (f : X → G h)
    (hf : ∀ t : ℝ, Continuous (fun x => val (f x) t)) : Continuous f :=
  continuous_induced_rng.mpr (continuous_pi hf)

instance : IsTopologicalGroup (G h) where
  continuous_mul := by
    apply continuous_to_group
    intro t
    simp only [val_mul]
    exact ((continuous_val t).comp continuous_fst).mul ((continuous_val t).comp continuous_snd)
  continuous_inv := by
    apply continuous_to_group
    intro t
    simp only [val_inv, inverseSeries]
    apply continuous_finsetSum
    intro k _
    exact (continuous_const.sub (continuous_val t)).pow k

def move (b : ℝ) (A : G h) : G h :=
  ⟨affine A.mat b 1, unitUpper_affine _ A.upper _ _, degreeBound_affine a _ A.bound _ _⟩

@[simp] theorem val_move (b t : ℝ) (A : G h) : val (move b A) t = val A (b + t) := by
  unfold move val
  simp only [evalMat_affine, one_mul]

@[simp] theorem move_mul (b : ℝ) (A B : G h) : move b (A * B) = move b A * move b B :=
  val_ext fun t => by simp

theorem continuous_move (b : ℝ) : Continuous (move (h := h) b) :=
  continuous_to_group _ fun t => by simp only [val_move]; exact continuous_val _

def shift : G h ≃ₜ G h where
  toFun := move 1
  invFun := move (-1)
  left_inv A := val_ext fun t => by simp
  right_inv A := val_ext fun t => by simp
  continuous_toFun := continuous_move _
  continuous_invFun := continuous_move _

theorem shift_mul (A B : G h) : shift (A * B) = shift A * shift B := move_mul _ _ _

theorem shift_iterate (A : G h) (d : ℕ) (t : ℝ) :
    val (shift^[d] A) t = val A (d + t) := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    change val (move 1 _) _ = _
    rw [val_move, ih, Nat.cast_add, Nat.cast_one, add_assoc]

abbrev Data (a : Fin n → ℕ) := (i j : Fin n) → Fin (a j - a i + 1) → ℝ

def pack (h : Monotone a) (c : Data a) : G h where
  mat i j := if i < j then coefficientPolynomial _ (c i j) else (1 : PMat n) i j
  upper := by
    constructor
    · intro i j hji
      simp [not_lt_of_ge hji.le, hji.ne']
    · intro i
      simp
  bound := by
    intro i j
    by_cases e : i < j
    · simp only [ite_eq_left e]
      exact coefficientPolynomial_natDegree_le _ _
    · simp only [ite_eq_right e]
      exact degreeBound_one a _ _

theorem continuous_pack (h : Monotone a) : Continuous (pack h) := by
  apply continuous_to_group
  intro t
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hij : i < j
  · simp only [val, evalMat, pack, ite_eq_left hij, coefficientPolynomial_eval]
    apply continuous_finsetSum
    intro l _
    have hc : Continuous (fun c : Data a => c i) := continuous_apply i
    have hd : Continuous (fun c : Data a => c i j) := (continuous_apply j).comp hc
    have he : Continuous (fun c : Data a => c i j l) := (continuous_apply l).comp hd
    exact he.mul continuous_const
  · simp only [val, evalMat, pack, ite_eq_right hij]
    exact continuous_const

theorem compact_quot (H : Subgroup (G h))
    (hh : ∀ A : G h, IntegerValued A.mat → A ∈ H) : CompactSpace (G h ⧸ H) := by
  classical
  let f : Data a → G h ⧸ H := fun c => (pack h c : G h ⧸ H)
  have hf : Continuous f := QuotientGroup.continuous_mk.comp (continuous_pack h)
  have he : f '' Set.Icc 0 1 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨C, hC, hdC, hiC, hb⟩ := bounded_correction a h A.mat A.upper A.bound
    let B : G h := ⟨C, hC, hdC⟩
    let Q := A * B
    let c : Data a := fun i j k => if i < j then (Q.mat i j).coeff k else 0
    have hc (i j : Fin n) (k : Fin (a j - a i + 1)) : c i j k ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases e : i < j
      · rw [show c i j k = (Q.mat i j).coeff k from ite_eq_left e]
        exact hb i j e k
      · simp [c, e]
    refine ⟨c, ⟨fun i j k => (hc i j k).1, fun i j k => (hc i j k).2⟩, ?_⟩
    have hpack : pack h c = Q := by
      apply G.ext
      apply Matrix.ext
      intro i j
      rcases lt_trichotomy i j with e | rfl | e
      · have hcoe : c i j = Polynomial.toFn _ (Q.mat i j) := by
          funext k
          exact ite_eq_left e
        simp only [pack, ite_eq_left e, hcoe]
        exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (Q.bound i j))
      · simp [pack, Q.upper.2 i]
      · simp [pack, not_lt_of_ge e.le, Q.upper.1 i j e, e.ne']
    change (pack h c : G h ⧸ H) = (A : G h ⧸ H)
    rw [hpack]
    symm
    apply QuotientGroup.eq.mpr
    rw [show Q = A * B from rfl, inv_mul_cancel_left]
    exact hh _ hiC
  exact ⟨he ▸ isCompact_Icc.image hf⟩

end NilBohr.PolyGroup
end
end

/-! ## CircleKernel -/

/-!
# One circle stage from a character of a subgroup

A closed subgroup of the polynomial group contains all integer-valued
polynomials and is invariant under the shift. Cutting it by the kernel of a
shift-invariant circle character gives one stage of a circle tower. A
continuous lift from the real line suffices to prove continuity of the
circle action, without choosing a continuous section of the circle itself.
-/

section
noncomputable section
namespace NilBohr.PolyGroup

open PolynomialRounding Topology Alweiss

variable {n : ℕ} {a : Fin n → ℕ} {h : Monotone a}

structure Level {a : Fin n → ℕ} (h : Monotone a) where
  H : Subgroup (G h)
  closed : IsClosed (H : Set (G h))
  stable : ∀ A : G h, shift A ∈ H ↔ A ∈ H
  lattice : ∀ A : G h, IntegerValued A.mat → A ∈ H

namespace Level

variable (L : Level h)

abbrev Space := G h ⧸ L.H

theorem compact : CompactSpace L.Space := compact_quot L.H L.lattice

theorem hausdorff : T2Space L.Space := by
  apply (t2Space_iff_of_isOpenQuotientMap (QuotientGroup.isOpenQuotientMap_mk
    (G := G h) (N := L.H))).mpr
  simp only [QuotientGroup.eq]
  exact L.closed.preimage (continuous_fst.inv.mul continuous_snd)

theorem shift_eq (A B : G h) :
    (shift A : L.Space) = (shift B : L.Space) ↔ (A : L.Space) = (B : L.Space) := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← L.stable (A⁻¹ * B), shift_mul]
  have h1 : shift (1 : G h) = 1 := val_ext fun t => by
    change val (move 1 _) _ = _
    simp
  have hint : shift A⁻¹ = (shift A)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← shift_mul, inv_mul_cancel, h1]
  rw [hint]

/-- The shift descends to a homeomorphism of the coset space. -/
def action : L.Space ≃ₜ L.Space where
  toFun x := Quotient.liftOn' x (fun A : G h => (shift A : L.Space)) fun A B e =>
    (L.shift_eq A B).mpr (Quotient.sound' e)
  invFun x := Quotient.liftOn' x (fun A : G h => (shift.symm A : L.Space)) fun A B e =>
    (L.shift_eq _ _).mp (by simpa only [Homeomorph.apply_symm_apply] using
      (show (A : L.Space) = (B : L.Space) from Quotient.sound' e))
  left_inv := by
    intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg QuotientGroup.mk (shift.symm_apply_apply A)
  right_inv := by
    intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg QuotientGroup.mk (shift.apply_symm_apply A)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk L.H).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp shift.continuous)
  continuous_invFun := (QuotientGroup.isQuotientMap_mk L.H).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp shift.symm.continuous)

theorem action_mk (A : G h) : L.action (A : L.Space) = (shift A : L.Space) := rfl

theorem action_iterate (A : G h) (d : ℕ) :
    L.action^[d] (A : L.Space) = ((shift^[d] A) : L.Space) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', action_mk]

structure Character where
  φ : G h → UnitAddCircle
  cont : Continuous φ
  mul : ∀ A B, A ∈ L.H → B ∈ L.H → φ (A * B) = φ A + φ B
  fixed : ∀ A, A ∈ L.H → φ (shift A) = φ A
  zero : ∀ A : G h, IntegerValued A.mat → φ A = 0
  lift : ℝ → G h
  lift_cont : Continuous lift
  lift_mem : ∀ r, lift r ∈ L.H
  lift_val : ∀ r, φ (lift r) = (r : UnitAddCircle)

namespace Character

variable {L} (P : L.Character)

theorem one : P.φ 1 = 0 := P.zero _ integerValued_one

theorem inv (A : G h) (ha : A ∈ L.H) : P.φ A⁻¹ = -P.φ A := by
  apply eq_neg_of_add_eq_zero_left
  rw [← P.mul _ _ (L.H.inv_mem ha) ha, inv_mul_cancel, P.one]

def next : Level h where
  H := {
    carrier := {A | A ∈ L.H ∧ P.φ A = 0}
    one_mem' := ⟨L.H.one_mem, P.one⟩
    mul_mem' := by
      rintro A B ⟨ha, ea⟩ ⟨hb, eb⟩
      exact ⟨L.H.mul_mem ha hb, by rw [P.mul _ _ ha hb, ea, eb, add_zero]⟩
    inv_mem' := by
      rintro A ⟨ha, ea⟩
      exact ⟨L.H.inv_mem ha, by rw [P.inv _ ha, ea, neg_zero]⟩
  }
  closed := L.closed.inter (isClosed_eq P.cont continuous_const)
  stable := by
    intro A
    constructor
    · rintro ⟨ha, ea⟩
      have h := (L.stable A).mp ha
      exact ⟨h, (P.fixed _ h).symm.trans ea⟩
    · rintro ⟨ha, ea⟩
      exact ⟨(L.stable A).mpr ha, (P.fixed _ ha).trans ea⟩
  lattice := fun A ha => ⟨L.lattice A ha, P.zero A ha⟩

theorem eq_iff (A B : G h) : (A : P.next.Space) = (B : P.next.Space) ↔
    A⁻¹ * B ∈ L.H ∧ P.φ (A⁻¹ * B) = 0 := QuotientGroup.eq

/-- Equality in the smaller coset quotient is measured by one circle
coordinate on the fibers over the preceding quotient. -/
theorem compare (A B U V : G h) (hab : A⁻¹ * B ∈ L.H)
    (hu : U ∈ L.H) (hv : V ∈ L.H) :
    (A * U : P.next.Space) = (B * V : P.next.Space) ↔
      P.φ U = P.φ (A⁻¹ * B) + P.φ V := by
  rw [P.eq_iff, show (A * U)⁻¹ * (B * V) = U⁻¹ * ((A⁻¹ * B) * V) by group]
  rw [and_iff_right (L.H.mul_mem (L.H.inv_mem hu) (L.H.mul_mem hab hv)),
    P.mul _ _ (L.H.inv_mem hu) (L.H.mul_mem hab hv), P.mul _ _ hab hv,
    P.inv _ hu, neg_add_eq_zero]

/-- Define the right action by choosing representatives in both quotients. -/
def rotate (r : UnitAddCircle) (x : P.next.Space) : P.next.Space :=
  ((x.out * P.lift r.out : G h) : P.next.Space)

theorem rotate_mk (r : ℝ) (A : G h) :
    P.rotate (r : UnitAddCircle) (A : P.next.Space) = ((A * P.lift r : G h) : P.next.Space) := by
  have hi := (P.eq_iff _ A).mp (QuotientGroup.out_eq' (A : P.next.Space))
  exact (P.compare _ _ _ _ hi.1 (P.lift_mem _) (P.lift_mem r)).mpr (by
    rw [P.lift_val, P.lift_val, hi.2, zero_add]
    exact QuotientAddGroup.out_eq' (r : UnitAddCircle))

theorem continuous_rotate : Continuous (Function.uncurry P.rotate) := by
  have hx : IsOpenQuotientMap (fun r : ℝ => (r : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have hy : IsOpenQuotientMap (fun A : G h => (A : P.next.Space)) :=
    QuotientGroup.isOpenQuotientMap_mk
  apply (hx.prodMap hy).continuous_comp_iff.mp
  have he : Function.uncurry P.rotate ∘ Prod.map (fun r : ℝ => (r : UnitAddCircle))
      (fun A : G h => (A : P.next.Space)) =
      fun z : ℝ × G h => ((z.2 * P.lift z.1 : G h) : P.next.Space) :=
    funext fun z => P.rotate_mk z.1 z.2
  rw [he]
  exact QuotientGroup.continuous_mk.comp (continuous_snd.mul (P.lift_cont.comp continuous_fst))

theorem step : CircleStep P.next.Space L.Space P.next.action L.action := by
  let p : P.next.Space → L.Space := fun x => Quotient.liftOn' x (fun A : G h => (A : L.Space))
    fun A B e => QuotientGroup.eq.mpr ((P.eq_iff A B).mp (Quotient.sound' e)).1
  have hp : Continuous p := (QuotientGroup.isQuotientMap_mk P.next.H).continuous_iff.mpr
    QuotientGroup.continuous_mk
  have idc (A : G h) : A⁻¹ * A ∈ L.H := by rw [inv_mul_cancel]; exact L.H.one_mem
  refine ⟨p, P.rotate, hp, ?_, P.continuous_rotate, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  · intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rw [← AddCircle.coe_zero, P.rotate_mk]
    exact ((P.compare A A _ _ (idc A) (P.lift_mem 0) L.H.one_mem).mpr (by
      rw [P.lift_val, inv_mul_cancel, P.one, zero_add]; rfl)).trans
        (congrArg QuotientGroup.mk (mul_one A))
  · intro a b x
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rw [← AddCircle.coe_add, P.rotate_mk, P.rotate_mk, P.rotate_mk, mul_assoc]
    apply (P.compare A A _ _ (idc A) (P.lift_mem _) (L.H.mul_mem (P.lift_mem _) (P.lift_mem _))).mpr
    rw [P.mul _ _ (P.lift_mem _) (P.lift_mem _), inv_mul_cancel, P.one, zero_add,
      P.lift_val, P.lift_val, P.lift_val, AddCircle.coe_add, add_comm]
  · intro a x
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rw [action_mk, P.rotate_mk, P.rotate_mk, action_mk, shift_mul]
    apply (P.compare _ _ _ _ (idc _) (P.lift_mem _) ((L.stable _).mpr (P.lift_mem _))).mpr
    rw [inv_mul_cancel, P.one, zero_add, P.fixed _ (P.lift_mem _)]
  · intro x y
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective y
    intro e
    have hab : A⁻¹ * B ∈ L.H := QuotientGroup.eq.mp e
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (P.φ (A⁻¹ * B))
    refine ⟨(r : UnitAddCircle), ?_⟩
    rw [P.rotate_mk]
    exact ((P.compare A B _ _ hab (P.lift_mem _) L.H.one_mem).mpr (by
      rw [P.lift_val, P.one, add_zero]; exact hr)).trans (congrArg QuotientGroup.mk (mul_one B))

end Character
end Level
end NilBohr.PolyGroup
end
end

/-! ## NewtonCharacters -/

/-!
# Characters on successive polynomial subgroups

The coordinates are the Newton coefficients (forward differences at zero),
read modulo one. Once all smaller superdiagonals are integer-valued, a
coordinate on the next superdiagonal is additive modulo one. If the next
higher difference of that entry also vanishes modulo one, the character is
fixed by translation of the time variable. Binomial polynomials give a
continuous real lift which changes just one coordinate.
-/

section
noncomputable section
namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding
open Finset
variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

abbrev Index (n V : ℕ) := Fin n × Fin n × Fin (V+1)

def tests (a : Fin n → ℕ) (V : ℕ) : Finset (Index n V) :=
  univ.filter fun e => e.1 < e.2.1 ∧ e.2.2.val ≤ a e.2.1 - a e.1

def delta (f : ℝ → ℝ) (r : ℕ) : ℝ := ((fwdDiff (1 : ℝ))^[r]) f 0

theorem delta_add (f g : ℝ → ℝ) (r : ℕ) :
    delta (f + g) r = delta f r + delta g r := by
  simp only [delta, fwdDiff_iter_add, Pi.add_apply]

theorem delta_zero (f : ℝ → ℝ) (hzero : ∀ t, f t = 0) (r : ℕ) : delta f r = 0 := by
  simp [delta, fwdDiff_iter_eq_sum_shift, hzero]

def phase (A : G h) (i j : Fin n) (r : ℕ) : UnitAddCircle :=
  (delta (fun t => val A t i j) r : UnitAddCircle)

def coord (e : Index n V) (A : G h) : UnitAddCircle :=
  phase A e.1 e.2.1 e.2.2

theorem circle_zero (x : ℝ) : (x : UnitAddCircle) = 0 ↔ IsIntegralReal x := by
  simp only [AddCircle.coe_eq_zero_iff, IsIntegralReal, zsmul_eq_mul, mul_one]

theorem continuous_phase (i j : Fin n) (r : ℕ) :
    Continuous (fun A : G h => phase A i j r) := by
  apply (AddCircle.continuous_mk' (1 : ℝ)).comp
    (f := fun A : G h => delta (fun t => val A t i j) r)
  simp only [delta, fwdDiff_iter_eq_sum_shift]
  apply continuous_finsetSum
  intro k _
  rw [show (fun A : G h => ((-1 : ℤ) ^ (r - k) * r.choose k) •
    val A (0 + k • (1 : ℝ)) i j) = (fun A : G h =>
      (((-1 : ℤ) ^ (r-k) * r.choose k : ℤ) : ℝ) * val A (0 + k • (1 : ℝ)) i j)
      by simp only [zsmul_eq_mul]]
  exact continuous_const.mul ((continuous_val _).matrix_elem i j)

theorem phase_lattice (A : G h) (hA : IntegerValued A.mat) (i j : Fin n) (r : ℕ) :
    phase A i j r = 0 := by
  apply (circle_zero _).mpr
  apply fwdDiff_iter_integral_of_samples
  intro k _
  simpa only [zero_add, nsmul_eq_mul, mul_one, val, Int.cast_natCast] using hA (k : ℤ) i j

theorem phase_high (A : G h) (i j : Fin n) (r : ℕ) (hr : a j - a i < r) :
    phase A i j r = 0 := by
  change ((((fwdDiff (1 : ℝ))^[r]) (A.mat i j).eval 0 : ℝ) : UnitAddCircle) = 0
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt ((A.bound i j).trans_lt hr)]
  rfl

theorem phase_shift (A : G h) (i j : Fin n) (r : ℕ) :
    phase (shift A) i j r = phase A i j (r+1) + phase A i j r := by
  let f : ℝ → ℝ := fun t => val A t i j
  have he : (fun t => val (shift A) t i j) = fun t => f (t+1) := by
    funext t
    change val (move 1 A) t i j = val A _ i j
    rw [val_move, add_comm]
  unfold phase delta
  rw [he, fwdDiff_iter_comp_add, ← AddCircle.coe_add, fwdDiff_iter_succ_apply, sub_add_cancel]

theorem integral_entry (A : G h) (i j : Fin n)
    (hz : ∀ r, r ≤ a j - a i → phase A i j r = 0) (z : ℤ) :
    IsIntegralReal (val A z i j) := by
  apply polynomial_integral_on_int_of_initial_samples _ _ (A.bound i j)
  intro l hl
  have he := shift_eq_sum_fwdDiff_iter (1 : ℝ) (A.mat i j).eval l 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at he
  rw [he]
  apply IsIntegralReal.sum
  intro r hr
  have hint := (circle_zero _).mp (hz r (Nat.le_trans (Nat.le_of_lt_succ (mem_range.mp hr)) hl))
  exact (show IsIntegralReal ((l.choose r : ℕ) : ℝ) from
    ⟨(l.choose r : ℤ), by push_cast; rfl⟩).mul hint

/-- Isolate the two non-cross terms in one entry of a unitriangular product. -/
theorem cross_integral (A B : G h) {i j : Fin n} (hij : i < j)
    (ha : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val A z i k))
    (hb : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val B z k j)) (z : ℤ) :
    IsIntegralReal (val (A * B) z i j - (val A z i j + val B z i j)) := by
  let f (k : Fin n) := val A z i k * val B z k j
  have hi : i ∈ (univ : Finset (Fin n)) := mem_univ _
  have hj : j ∈ (univ : Finset (Fin n)).erase i := mem_erase.mpr ⟨hij.ne', mem_univ _⟩
  have he : val (A * B) z i j =
      ((∑ k ∈ (univ.erase i).erase j, f k) + val A z i j) + val B z i j := by
    rw [val_mul, Matrix.mul_apply]
    change (∑ k, f k) = _
    rw [← sum_erase_add _ f hi, ← sum_erase_add _ f hj]
    simp only [f, (unit_val A _).2 i, (unit_val B _).2 j, one_mul, mul_one]
  rw [he, add_assoc, add_sub_cancel_right]
  apply IsIntegralReal.sum
  intro k hk
  obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
  have hki := (mem_erase.mp hk').1
  rcases lt_or_gt_of_ne hki with hki | hik
  · rw [show f k = 0 by simp [f, (unit_val A _).1 i k hki]]
    exact IsIntegralReal.zero
  rcases lt_or_gt_of_ne hkj with hkj | hjk
  · exact (ha k hik hkj z).mul (hb k hik hkj z)
  rw [show f k = 0 by simp [f, (unit_val B _).1 k j hjk]]
  exact IsIntegralReal.zero

theorem phase_mul (A B : G h) {i j : Fin n} (hij : i < j)
    (ha : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val A z i k))
    (hb : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val B z k j)) (r : ℕ) :
    phase (A * B) i j r = phase A i j r + phase B i j r := by
  let f := fun t => val A t i j
  let g := fun t => val B t i j
  let e := fun t => val (A * B) t i j - (f t + g t)
  have he : (fun t => val (A * B) t i j) = e + (f + g) := by
    funext t
    simp [e]
  have he0 : (delta e r : UnitAddCircle) = 0 := by
    apply (circle_zero _).mpr
    apply fwdDiff_iter_integral_of_samples
    intro k _
    simpa only [e, f, g, zero_add, nsmul_eq_mul, mul_one, Int.cast_natCast] using
      cross_integral A B hij ha hb (k : ℤ)
  unfold phase
  rw [he, delta_add, delta_add, AddCircle.coe_add, he0, zero_add]
  rfl

end NilBohr.PolyGroup
end
end

/-! ## NewtonLifts -/

/-!
# Lifts for Newton coordinates

Real multiples of the binomial polynomial of order r change just the rth
Newton coordinate. Placing one such polynomial above the diagonal gives a
continuous lift for that coordinate in every intermediate quotient in which
the same coordinate has not yet been imposed.
-/

section
noncomputable section
namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding Finset

variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

def binom (r : ℕ) (x : ℝ) : ℝ[X] :=
  Polynomial.C (x / (r.factorial : ℝ)) * descPochhammer ℝ r

theorem binom_degree (r : ℕ) (x : ℝ) : (binom r x).natDegree ≤ r :=
  Polynomial.natDegree_mul_le.trans (by rw [natDegree_C, descPochhammer_natDegree, zero_add])

theorem binom_eval (r : ℕ) (x : ℝ) (l : ℕ) :
    (binom r x).eval (l : ℝ) = x * (l.choose r : ℝ) := by
  rw [binom, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div]
  ring

theorem delta_binom (r : ℕ) (x : ℝ) (k : ℕ) :
    delta (binom r x).eval k = if k = r then x else 0 := by
  rcases lt_trichotomy k r with h | rfl | h
  · rw [ite_eq_right h.ne, delta, fwdDiff_iter_eq_sum_shift]
    apply sum_eq_zero
    intro l hl
    have hlr := (Nat.le_of_lt_succ (mem_range.mp hl)).trans_lt h
    simp only [zero_add, nsmul_eq_mul, mul_one, binom_eval, Nat.choose_eq_zero_of_lt hlr,
      Nat.cast_zero, mul_zero, smul_zero]
  · rw [ite_eq_left rfl, delta, fwdDiff_iter_eq_partial_sum]
    rw [sum_eq_zero, zero_add, zero_add, binom_eval, Nat.choose_self, Nat.cast_one, mul_one]
    intro l hl
    rw [zero_add, binom_eval, Nat.choose_eq_zero_of_lt (mem_range.mp hl),
      Nat.cast_zero, mul_zero, smul_zero]
  · rw [ite_eq_right h.ne', delta,
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt ((binom_degree _ _).trans_lt h)]
    rfl

variable (h : Monotone a) (e : Index n V) (he : e ∈ tests a V)

include he in
def spike (x : ℝ) : G h where
  mat i j := if i = e.1 ∧ j = e.2.1 then binom e.2.2.val x else (1 : PolynomialReduction.PMat n) i j
  upper := by
    have hij := (mem_filter.mp he).2.1
    constructor
    · intro i j hji
      have hne : ¬ (i = e.1 ∧ j = e.2.1) := by
        rintro ⟨rfl,rfl⟩
        exact lt_asymm hij hji
      simp [hne, hji.ne']
    · intro i
      have hne : ¬ (i = e.1 ∧ i = e.2.1) := fun hv => hij.ne (hv.1.symm.trans hv.2)
      simp [hne]
  bound := by
    intro i j
    by_cases hpos : i = e.1 ∧ j = e.2.1
    · simp only [ite_eq_left hpos]
      rw [hpos.1,hpos.2]
      exact (binom_degree _ _).trans (mem_filter.mp he).2.2
    · simp only [ite_eq_right hpos]
      exact degreeBound_one a i j

theorem continuous_spike : Continuous (spike h e he) := by
  apply continuous_to_group
  intro t
  apply continuous_matrix
  intro i j
  by_cases hij : i = e.1 ∧ j = e.2.1
  · simp only [val, evalMat, spike, ite_eq_left hij, binom, eval_mul, eval_C]
    exact (continuous_id.div_const _).mul continuous_const
  · simp only [val, evalMat, spike, ite_eq_right hij]
    exact continuous_const

theorem coord_spike (x : ℝ) : coord e (spike h e he x) = (x : UnitAddCircle) := by
  unfold coord phase
  have he' : (fun t => val (spike h e he x) t e.1 e.2.1) =
      (binom e.2.2.val x).eval := by
    funext t
    simp [val, spike, evalMat]
  rw [he', delta_binom, ite_eq_left rfl]

theorem coord_spike_other (x : ℝ) (f : Index n V) (hf : f ∈ tests a V) (hne : f ≠ e) :
    coord f (spike h e he x) = 0 := by
  have hlt := (mem_filter.mp hf).2.1
  unfold coord phase
  by_cases hij : f.1 = e.1 ∧ f.2.1 = e.2.1
  · have hdeg : f.2.2.val ≠ e.2.2.val := fun ho =>
      hne (Prod.ext hij.1 (Prod.ext hij.2 (Fin.ext ho)))
    have he' : (fun t => val (spike h e he x) t f.1 f.2.1) =
        (binom e.2.2.val x).eval := by
      funext t
      simp only [val, spike, evalMat, ite_eq_left hij]
    rw [he', delta_binom, ite_eq_right hdeg]
    rfl
  · rw [delta_zero _ (fun t => by simp [val, evalMat, spike, hij, hlt.ne])]
    rfl

end NilBohr.PolyGroup
end
end

/-! ## NewtonTower -/

/-!
# The Newton coordinate tower

The successive characters are taken in order of increasing superdiagonal,
and in decreasing order of differences on any one entry. Every coordinate
used in a cross term is therefore already integral. The resulting tower
has height at most the number of positions times the number of coefficients.
-/

section
noncomputable section
namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding SizeFunction Finset Alweiss
open TopologicalSpace

variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

def gap (e : Index n V) := e.2.1.val - e.1.val

/-- The remaining finite set has a coordinate of least gap, and of
largest order among the remaining coordinates of that gap. -/
theorem first_test (s : Finset (Index n V)) (hs : s.Nonempty) :
    ∃ e ∈ s, (∀ f ∈ s, gap e ≤ gap f) ∧
      ∀ f ∈ s, gap f = gap e → f.2.2.val ≤ e.2.2.val := by
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image gap hs
  let S := s.filter fun f => gap f = gap u
  have hne : S.Nonempty := ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨e,he,hmax⟩ := S.exists_max_image (fun f => f.2.2.val) hne
  obtain ⟨he,hgap⟩ := mem_filter.mp he
  exact ⟨e,he,fun f hf => hgap.trans_le (hmin f hf),
    fun f hf heq => hmax f (mem_filter.mpr ⟨hf,heq.trans hgap⟩)⟩

variable (L : Level h)

/-- Membership of a group element is specified by the coordinates that
have already been processed. -/
def Imposed (s : Finset (Index n V)) : Prop :=
  ∀ A : G h, A ∈ L.H ↔ ∀ f ∈ tests a V, f ∉ s → coord f A = 0

theorem lower_integral (hv : ∀ i, a i ≤ V)
    {s : Finset (Index n V)} (hs : Imposed L s) (A : G h) (ha : A ∈ L.H)
    (i j : Fin n) (hij : i < j) (hgap : ∀ f ∈ s, j.val - i.val < gap f) :
    ∀ z : ℤ, IsIntegralReal (val A z i j) := by
  apply integral_entry
  intro r hr
  have hrv : r ≤ V := hr.trans ((Nat.sub_le _ _).trans (hv j))
  let f : Index n V := (i,j,⟨r,Nat.lt_succ_of_le hrv⟩)
  exact (hs A).mp ha f (mem_filter.mpr ⟨mem_univ _,hij,hr⟩)
    (fun hmem => (lt_irrefl _ (hgap f hmem)))

/-- Select a character that can be added to the list of imposed conditions. -/
theorem choose_character (hv : ∀ i, a i ≤ V) {s : Finset (Index n V)}
    (hs : Imposed L s) (hsub : s ⊆ tests a V) (hne : s.Nonempty) :
    ∃ e ∈ s, ∃ P : L.Character, P.φ = coord e := by
  obtain ⟨e,he,hmin,hmax⟩ := first_test s hne
  have hit := hsub he
  have hij := (mem_filter.mp hit).2.1
  refine ⟨e,he,{
    φ := coord e
    cont := continuous_phase _ _ _
    mul := ?_
    fixed := ?_
    zero := fun A hA => phase_lattice A hA _ _ _
    lift := spike h e hit
    lift_cont := continuous_spike h e hit
    lift_mem := ?_
    lift_val := coord_spike h e hit
  },rfl⟩
  · intro A B hA hB
    have hval : e.1.val < e.2.1.val := hij
    apply phase_mul A B hij
    · intro k hik hkj
      apply lower_integral L hv hs A hA _ _ hik
      intro f hf
      apply lt_of_lt_of_le _ (hmin f hf)
      change e.1.val < k.val at hik
      change k.val < e.2.1.val at hkj
      unfold gap
      omega
    · intro k hik hkj
      apply lower_integral L hv hs B hB _ _ hkj
      intro f hf
      apply lt_of_lt_of_le _ (hmin f hf)
      change e.1.val < k.val at hik
      change k.val < e.2.1.val at hkj
      unfold gap
      omega
  · intro A hA
    unfold coord
    rw [phase_shift]
    suffices phase A e.1 e.2.1 (e.2.2.val + 1) = 0 by rw [this,zero_add]
    by_cases hh : e.2.2.val + 1 ≤ a e.2.1 - a e.1
    · have ht : e.2.2.val + 1 ≤ V := hh.trans ((Nat.sub_le _ _).trans (hv _))
      let f : Index n V := (e.1,e.2.1,⟨e.2.2.val + 1,Nat.lt_succ_of_le ht⟩)
      exact (hs A).mp hA f (mem_filter.mpr ⟨mem_univ _,hij,hh⟩) (fun hf =>
        Nat.not_succ_le_self _ (hmax f hf rfl))
    · exact phase_high _ _ _ _ (lt_of_not_ge hh)
  · intro x
    apply (hs _).mpr
    intro f hf hnf
    exact coord_spike_other h e hit x f hf (fun hfe => hnf (hfe.symm ▸ he))

theorem finished {V : ℕ} (hv : ∀ i, a i ≤ V) (hs : Imposed L (∅ : Finset (Index n V))) :
    ∀ A ∈ L.H, IntegerValued A.mat := by
  intro A hA z i j
  change IsIntegralReal (val A z i j)
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact lower_integral L hv hs A hA i j hij (by simp) z
  · rw [(unit_val _ _).2]
    exact ⟨1, Int.cast_one⟩
  · rw [(unit_val _ _).1 _ _ hji]
    exact IsIntegralReal.zero

/-- Process the remaining coordinates one at a time, preserving the
tower structure and increasing its height by one per new condition. -/
theorem finish_tower (hv : ∀ i, a i ≤ V) (s : Finset (Index n V))
    (hsub : s ⊆ tests a V) (hs : Imposed L s) {k : ℕ} (ht : CircleTower k L.Space L.action) :
    ∃ M : Level h, CircleTower (k + s.card) M.Space M.action ∧
      ∀ A ∈ M.H, IntegerValued A.mat := by
  induction s using Finset.strongInductionOn generalizing L k with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨L,ht,finished L hv hs⟩
    obtain ⟨e,he,P,hφ⟩ := choose_character L hv hs hsub hne
    have hs' : Imposed P.next (s.erase e) := by
      intro A
      change (A ∈ L.H ∧ P.φ A = 0) ↔ _
      rw [hs A,hφ]
      constructor
      · rintro ⟨ha,h0⟩ f hf hnf
        by_cases heq : f = e
        · exact heq.symm ▸ h0
        · exact ha f hf (fun hfs => hnf (mem_erase.mpr ⟨heq,hfs⟩))
      · intro ha
        exact ⟨fun f hf hnf => ha f hf (fun hfe => hnf (mem_of_mem_erase hfe)),
          ha e (hsub he) (notMem_erase _ _)⟩
    let : CompactSpace L.Space := L.compact
    let : T2Space L.Space := L.hausdorff
    have ht' := CircleTower.step P.step ht
    obtain ⟨M, hm, hint⟩ := ih (s.erase e) (erase_ssubset he) P.next
      ((erase_subset _ _).trans hsub) hs' ht'
    refine ⟨M,?_,hint⟩
    rw [show k + s.card = k + 1 + (s.erase e).card by
      have := card_erase_add_one he
      omega]
    exact hm

def initial (h : Monotone a) : Level h where
  H := ⊤
  closed := isClosed_univ
  stable := fun _ => iff_of_true trivial trivial
  lattice := fun _ _ => trivial

theorem initial_tower (h : Monotone a) :
    CircleTower 0 (initial h).Space (initial h).action := by
  let : Subsingleton (initial h).Space := ⟨by
    intro x y
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  exact CircleTower.base _

theorem full_tower (h : Monotone a) (hv : ∀ i, a i ≤ V) :
    ∃ M : Level h, CircleTower (tests a V).card M.Space M.action ∧
      ∀ A ∈ M.H, IntegerValued A.mat := by
  have hs : Imposed (initial h) (tests a V) := fun _ =>
    ⟨fun _ _ he hne => False.elim (hne he),fun _ => trivial⟩
  simpa only [zero_add] using finish_tower (initial h) hv _ (Finset.Subset.refl _) hs (initial_tower h)

end NilBohr.PolyGroup
end
end

/-! ## AlweissWeightedCircleTower -/

/-!
# Realizing homogeneous dilations on the polynomial circle tower

At the final level, evaluation at zero followed by the size function
descends to the quotient by all integer-valued polynomial matrices.
The number of circles used is bounded by the number of matrix entries
times one plus the largest dilation exponent.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open PolyGroup SizeFunction PolynomialRounding WeightedMatrices ReverseModels

variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

/-- The observable at the top of the tower, evaluated along the orbit of
the polynomial lift. -/
theorem level_observation (M : Level h) (hM : ∀ A ∈ M.H, IntegerValued A.mat)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : UnitUpper B) :
    ∃ (x : M.Space) (F : M.Space → ℝ), Continuous F ∧
      ∀ d : ℕ, F (M.action^[d] x) = size (dilate a (d : ℝ) B) := by
  let f (A : G h) := size (val A 0)
  have hf : Continuous f := continuous_size_comp _ (continuous_val 0) (fun A => unit_val A 0)
  have hrel : ∀ A C : G h, QuotientGroup.leftRel M.H A C → f A = f C := by
    intro A C hrel
    have hi := hM _ (QuotientGroup.leftRel_apply.mp hrel) 0
    rw [Int.cast_zero] at hi
    let L : Lattice n := ⟨val (A⁻¹ * C) 0, unit_val _ _, hi⟩
    have he : val C 0 = val A 0 * L.val := by
      change val C 0 = val A 0 * val (A⁻¹ * C) 0
      rw [← val_mul, mul_inv_cancel_left]
    unfold f
    rw [he, size_mul_lattice]
  let F (x : M.Space) := Quotient.liftOn' x f hrel
  let P : G h := ⟨polynomialLift a B, lift_unitUpper a B hB, lift_degreeBound a B⟩
  refine ⟨(P : M.Space), F, hf.quotient_liftOn' hrel, ?_⟩
  intro d
  have hs : Function.Semiconj (fun A : G h => (A : M.Space)) shift M.action :=
    fun A => (M.action_mk A).symm
  change F (M.action^[d] ((fun A : G h => (A : M.Space)) P)) = _
  rw [← hs.iterate_right d P]
  change size (val (shift^[d] P) 0) = _
  rw [shift_iterate, add_zero]
  exact congrArg size (lift_eval a B d)

theorem test_card_bound (hn : n ≤ V) (a : Fin n → ℕ) :
    (tests a V).card ≤ V * (V * (V + 1)) := by
  apply (Finset.card_le_univ _).trans
  simp only [Index, Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul hn (Nat.mul_le_mul_right _ hn)

/-- Uniformity holds over all coefficients and all admissible exponent
lists of the indicated dimensions. -/
theorem weighted_circle_tower : TowerModels := by
  intro V
  refine ⟨V * (V * (V + 1)), ?_⟩
  intro n hn a ha hv B hB
  obtain ⟨M, ht, hM⟩ := full_tower ha.monotone hv
  exact ⟨(tests a V).card, M.Space, inferInstance, M.compact, M.hausdorff,
    M.action, test_card_bound hn a, ht, level_observation M hM B hB⟩

end NilBohr.Alweiss
end
end

/-! ## DiagonalSaturation -/

/-!
# The diagonal orbit formulation of the linear characteristic factor input

Theorem A of Glasner, Huang, Shao, Weiss and Ye (arXiv:2006.12385)
uses an almost one-to-one diagram and saturation of the two-sided orbit
closure of generic diagonal points. Here we prove that this formulation
implies the open-set lifting property used in the argument for Theorem 4.3.
The existence of such a diagram with saturated orbits is an external input.

Time in the saturation hypothesis runs in both directions. The witness
in the conclusion is a natural number. The conversion uses syndeticity
of ordinary multiple returns in the compact minimal system.
-/

section
namespace NilBohr

open Function Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The two-sided orbit of a diagonal point under T × T² × ... × Tᵐ. -/
def diagonalOrbit (T : X ≃ₜ X) (m : ℕ) (x : X) : Set (Fin m → X) :=
  range (fun t : ℕ => fun j : Fin m => T^[(j.val + 1) * t] x) ∪
    range (fun t : ℕ => fun j : Fin m => T.symm^[(j.val + 1) * t] x)

/-- For each dimension at least two, a dense set of diagonal points
has saturated two-sided orbit closure. The stronger dense Gδ statement
is unnecessary for this implication. -/
def DiagonalSaturation (T : X ≃ₜ X) (π : X → Y) : Prop :=
  ∀ m : ℕ, 2 ≤ m → Dense {x : X |
    ∀ z ∈ closure (diagonalOrbit T m x), ∀ w : Fin m → X,
      (∀ j, π (w j) = π (z j)) → w ∈ closure (diagonalOrbit T m x)}

namespace DiagonalSaturation

/-- A backwards-time configuration yields a forward-time configuration in
the same family of open sets, without reversing their order. -/
theorem forward_of_backward [CompactSpace X] (T : X ≃ₜ X) (hm : ForwardMinimal T)
    {ι : Type} [Fintype ι] (p : ι → ℕ) (V : ι → Set X) (ho : ∀ i, IsOpen (V i))
    (t : ℕ) (x : X) (hx : ∀ i, T.symm^[p i * t] x ∈ V i) :
    ∃ s : ℕ, ∃ y : X, ∀ i, T^[p i * s] y ∈ V i := by
  let W := ⋂ i, (T.symm : X → X)^[p i * t] ⁻¹' V i
  have hW : IsOpen W :=
    isOpen_iInter_of_finite fun i => (ho i).preimage (T.symm.continuous.iterate _)
  obtain ⟨b, hb⟩ := syndetic_multipleReturns T hm W hW ⟨x, mem_iInter.mpr hx⟩
    (Finset.univ.sup p)
  obtain ⟨j, _, _, y, hy⟩ := hb (t + 1) (Nat.succ_pos t)
  refine ⟨1 + j, y, ?_⟩
  intro i
  have h : T.symm^[p i*t] (T^[p i * (t + 1 + j)] y) ∈ V i :=
    mem_iInter.mp (hy (p i) (Finset.le_sup (f := p) (Finset.mem_univ i))) i
  have hleft : LeftInverse (T.symm : X → X) T := T.symm_apply_apply
  rwa [Nat.add_assoc t 1 j, Nat.mul_add, iterate_add_apply,
    hleft.iterate (p i*t) _] at h

/-- Use a translate of the diagonal slopes to include slope zero. The
fixed coordinates of the ambient product may be left unconstrained. -/
theorem linearLifting [CompactSpace X] (T : X ≃ₜ X) (π : X → Y)
    (hc : Continuous π) (hs : Surjective π) (hm : ForwardMinimal T)
    (h : DiagonalSaturation T π) : LinearLifting T π := by
  classical
  intro ι _ p hp V ho hcommon
  obtain ⟨y, hy⟩ := hcommon
  let m := Finset.univ.sup p + 2
  let iota : ι → Fin m := fun i =>
    ⟨p i, by have hi := Finset.le_sup (f := p) (Finset.mem_univ i); unfold m; omega⟩
  have hiota : Injective iota := fun _ _ hij => hp (congrArg Fin.val hij)
  let W := ⋂ i, π ⁻¹' interior (π '' V i)
  have hW : IsOpen W :=
    isOpen_iInter_of_finite fun _ => isOpen_interior.preimage hc
  obtain ⟨x₀, rfl⟩ := hs y
  obtain ⟨x, hsat, hx⟩ := (h m (by unfold m; omega)).exists_mem_open hW
    ⟨x₀, mem_iInter.mpr hy⟩
  have hlift (i : ι) : ∃ z ∈ V i, π z = π x :=
    interior_subset (show π x ∈ interior (π '' V i) from mem_iInter.mp hx i)
  choose z hz hz' using hlift
  let w : Fin m → X := extend iota z (fun _ => x)
  have hw (i : ι) : w (iota i) = z i := hiota.extend_apply z _ i
  have hsame (j : Fin m) : π (w j) = π x := by
    by_cases hj : ∃ i, iota i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [hw, hz']
    · exact congrArg π (extend_apply' z (fun _ => x) j hj)
  have hdiagonal : (fun _ : Fin m => x) ∈ closure (diagonalOrbit T m x) := by
    apply subset_closure
    exact Or.inl ⟨0, by funext j; simp⟩
  have hcl := hsat _ hdiagonal w hsame
  let C := ⋂ i, (fun v : Fin m → X => v (iota i)) ⁻¹' V i
  have hC : IsOpen C :=
    isOpen_iInter_of_finite fun i => (ho i).preimage (continuous_apply _)
  have hwC : w ∈ C := by
    apply mem_iInter.mpr
    intro i
    change w (iota i) ∈ V i
    rw [hw]
    exact hz i
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff.mp hcl C hC hwC
  rcases hv' with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨t, T^[t] x, ?_⟩
    intro i
    have hh : T^[(p i + 1) * t] x ∈ V i := mem_iInter.mp hv i
    rwa [Nat.succ_mul, iterate_add_apply] at hh
  · apply forward_of_backward T hm p V ho t (T.symm^[t] x)
    intro i
    have hh : T.symm^[(p i + 1) * t] x ∈ V i := mem_iInter.mp hv i
    rwa [Nat.succ_mul, iterate_add_apply] at hh

end DiagonalSaturation

open ProLimits TopologicalSpace

/-- The part of the almost one-to-one diagram needed for linear lifting.
The upper factor is open. The lower horizontal map has singleton fibers
at a dense set of points. No one-to-one property of σ is needed. -/
structure SaturatedDiagram (T : X ≃ₜ X) (π : X → Y) where
  A : Type
  [topA : TopologicalSpace A]
  [compactA : CompactSpace A]
  B : Type
  [topB : TopologicalSpace B]
  TA : A ≃ₜ A
  minimal : ForwardMinimal TA
  σ : A → X
  σCont : Continuous σ
  σOnto : Surjective σ
  σComm : Semiconj σ TA T
  τ : B → Y
  single : Dense {y : Y | ∃ z : B, τ z = y ∧ ∀ z' : B, τ z' = y → z' = z}
  ρ : A → B
  ρCont : Continuous ρ
  ρOnto : Surjective ρ
  ρOpen : IsOpenMap ρ
  comm : ∀ a, τ (ρ a) = π (σ a)
  sat : DiagonalSaturation TA ρ

attribute [instance] SaturatedDiagram.topA SaturatedDiagram.topB SaturatedDiagram.compactA

/-- Pull back the test sets along σ, choose a common singleton fiber,
apply saturation on the open extension, and project the visits back. -/
theorem SaturatedDiagram.linearLifting {T : X ≃ₜ X} {π : X → Y}
    (D : SaturatedDiagram T π) : LinearLifting T π := by
  intro ι _ p hp V ho hcommon
  obtain ⟨y, hy⟩ := hcommon
  let W := ⋂ i, interior (π '' V i)
  have hW : IsOpen W := isOpen_iInter_of_finite fun _ => isOpen_interior
  obtain ⟨y', ⟨z, _, hunique⟩, hy'⟩ :=
    D.single.exists_mem_open hW ⟨y, mem_iInter.mpr hy⟩
  let U (i : ι) := D.σ ⁻¹' V i
  have hU (i : ι) : IsOpen (U i) := (ho i).preimage D.σCont
  have hz (i : ι) : z ∈ interior (D.ρ '' U i) := by
    rw [(D.ρOpen _ (hU i)).interior_eq]
    obtain ⟨x, hx, hxy⟩ := interior_subset (show y' ∈ interior (π '' V i) from
      mem_iInter.mp hy' i)
    obtain ⟨a, rfl⟩ := D.σOnto x
    exact ⟨a, hx, hunique _ ((D.comm a).trans hxy)⟩
  obtain ⟨t, a, ha⟩ := D.sat.linearLifting D.TA D.ρ D.ρCont D.ρOnto D.minimal
    ι p hp U hU ⟨z, hz⟩
  refine ⟨t, D.σ a, fun i => ?_⟩
  rw [← D.σComm.iterate_right (p i * t) a]
  exact ha i

/-- Diagram existence for the maximal pro-factor of a given class.
The use of this condition for nilsystems isolates the outside input of
Glasner, Huang, Shao, Weiss and Ye, Theorem A with its open diagram. -/
def HasSaturatedDiagrams (K : SystemClass) : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y), ForwardMinimal T →
    MaximalProFactor K T R π → Nonempty (SaturatedDiagram T π)

/-- The qualitative factor property used in Theorem 4.3 follows
from the diagonal orbit version of the characteristic factor theorem. -/
theorem HasSaturatedDiagrams.characteristic {K : SystemClass} (h : HasSaturatedDiagrams K) :
    Characteristic K := by
  intro X Y _ _ _ _ _ _ _ T R π hT hπ
  obtain ⟨D⟩ := h X Y T R π hT hπ
  exact D.linearLifting

end NilBohr
end

/-! ## FiberRecurrence -/

/-! # Pairwise recurrence along the fibers of a factor -/

section
namespace NilBohr

variable {X Y : Type} [TopologicalSpace X]

/-- Every visit to a neighborhood of a point in the same fiber, along any
positive power, is a set of topological recurrence of every finite order. -/
def FiberRecurrence (T : X ≃ₜ X) (π : X → Y) : Prop :=
  ∀ x y : X, π x = π y → ∀ U : Set X, IsOpen U → y ∈ U → ∀ q : ℕ, 0 < q →
    ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
      (R : Z ≃ₜ Z), ForwardMinimal R → ∀ V : Set Z, IsOpen V → V.Nonempty →
        ∀ ℓ : ℕ, ∃ n ∈ multipleReturns R V ℓ, T^[q*n] x ∈ U

end NilBohr
end

/-! ## MinimalPoints -/

/-!
# Minimal points in spaces of arithmetic progressions

We prove the special case of the diagonal minimality argument needed for
linear lifting. A minimal idempotent argument takes place in the compact
space of tuples of self-maps, with the topology of pointwise convergence.
No metrizability of this auxiliary semigroup is needed.
-/

section

namespace NilBohr.FiberRecurrence

open Set Function

variable {X ι : Type} [TopologicalSpace X]

theorem zpow_iterate (T : X ≃ₜ X) (n : ℕ) (x : X) :
    (T ^ (n : ℤ)) x = T^[n] x := by
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Homeomorph.mul_apply, ih, iterate_succ_apply']

theorem zpow_zpow_apply (T : X ≃ₜ X) (a b : ℤ) (x : X) :
    (T ^ a) ((T ^ b) x) = (T ^ (a + b)) x := by
  rw [zpow_add, Homeomorph.mul_apply]

/-- The action by independent integer powers of the same transformation. -/
def skew (T : X ≃ₜ X) (k : ι → ℤ) : (ι → X) ≃ₜ (ι → X) :=
  Homeomorph.piCongrRight fun i => T ^ k i

theorem skew_iterate (T : X ≃ₜ X) (k : ι → ℤ) (n : ℕ) (v : ι → X) (i : ι) :
    (skew T k)^[n] v i = (T ^ (k i * (n : ℤ))) (v i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (T ^ k i) ((skew T k)^[n] v i) = _
    rw [ih, zpow_zpow_apply]
    push_cast
    rw [mul_add, mul_one, add_comm]

/-- A closed forward invariant set containing a positive orbit of a minimal
point contains the image of the entire minimal subsystem. -/
theorem minimal_image_subset {Z A : Type} [TopologicalSpace Z] [TopologicalSpace A]
    {R : Z → Z} (hr : ForwardMinimal R) (g : Z → A) (hg : Continuous g)
    (B : Set A) (hb : IsClosed B) (z : Z) (hz : ∀ n : ℕ, g (R^[n] z) ∈ B) :
    ∀ w, g w ∈ B := by
  intro w
  by_contra h
  obtain ⟨n, _, hn⟩ := hr z (g ⁻¹' Bᶜ) (hb.isOpen_compl.preimage hg) ⟨w, h⟩
  exact hn (hz n)

def post (T : X ≃ₜ X) : (X → X) ≃ₜ (X → X) :=
  Homeomorph.piCongrRight fun _ => T

theorem post_iterate (T : X ≃ₜ X) (n : ℕ) (f : X → X) (x : X) :
    (post T)^[n] f x = T^[n] (f x) :=
  (show Semiconj (fun g : X → X => g x) (post T) T from fun _ => rfl).iterate_right n f

variable [CompactSpace X] [T2Space X]

/-- A minimal family of pointwise limits of powers. It is closed under
postcomposition by powers of T in both directions. -/
theorem maps_family (T : X ≃ₜ X) (hm : ForwardMinimal T) (x : X) :
    ∃ L : Set (X → X), IsClosed L ∧
      L ⊆ closure (range fun n : ℕ => (post T)^[n+1] id) ∧
      (∃ u ∈ L, u x = x) ∧
      (∀ k : ℤ, ∀ f ∈ L, (fun y => (T ^ k) (f y)) ∈ L) ∧
      (∀ e ∈ L, (∀ y, e (e y) = e y) → ∀ u ∈ L, ∀ y, u (e y) = u y) := by
  obtain ⟨L, hLE, hc, ⟨f, hf⟩, R, hs, hr⟩ :=
    ClopenCorrespondence.orbit_subsystem (post T) id
  refine ⟨L, hc, hLE, ?_, ?_, ?_⟩
  · have hi : IsClosed ((fun u : X → X => u x) '' L) :=
      (hc.isCompact.image (continuous_apply x)).isClosed
    exact minimal_image_subset hm id continuous_id _ hi (f x)
      (fun n => ⟨_, (R^[n] ⟨f, hf⟩).prop, by
        change (R^[n] ⟨f, hf⟩).val x = T^[n] (f x)
        rw [hs.iterate_right n, post_iterate]⟩) x
  · intro k g hg
    cases k with
    | ofNat n =>
      have h := (R^[n] ⟨g, hg⟩).prop
      rw [hs.iterate_right n] at h
      convert h using 1
      funext y
      exact (zpow_iterate T n _).trans (post_iterate T n _ y).symm
    | negSucc n =>
      let w := R.symm^[n+1] ⟨g, hg⟩
      have hw : R^[n+1] w = ⟨g, hg⟩ :=
        (show LeftInverse R R.symm from R.apply_symm_apply).iterate (n+1) _
      have hw' : (post T)^[n+1] w.val = g := (hs.iterate_right _ w).symm.trans
        (congrArg Subtype.val hw)
      convert w.prop using 1
      funext y
      have hg' : T^[n+1] (w.val y) = g y :=
        (post_iterate T (n+1) w.val y).symm.trans (congrFun hw' y)
      rw [← hg', ← zpow_iterate, zpow_zpow_apply]
      rw [show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega]
      rfl
  · intro e he hi u hu y
    have hc' : IsClosed {g : X → X | g (e y) = g y} :=
      isClosed_eq (continuous_apply _) (continuous_apply _)
    refine minimal_image_subset hr Subtype.val continuous_subtype_val _ hc' ⟨e, he⟩ ?_ ⟨u, hu⟩
    intro n
    rw [hs.iterate_right n]
    change (post T)^[n] e (e y) = (post T)^[n] e y
    rw [post_iterate, post_iterate, hi]

theorem forall_closed {A : Type} {B : Sort*} [TopologicalSpace A] {p : A → B → Prop}
    (hp : ∀ b : B, IsClosed {a | p a b}) : IsClosed {a | ∀ b, p a b} := by
  rw [show {a | ∀ b, p a b} = ⋂ b, {a | p a b} by ext; simp]
  exact isClosed_iInter hp

/-- Every closed set stable under diagonal shifts and the given skew shifts
and meeting the skew orbit closure of a constant contains that constant. -/
theorem recover_diagonal (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (k : ι → ℤ) (x : X) (K : Set (ι → X)) (hc : IsClosed K)
    (hd : ∀ v ∈ K, (fun i => T (v i)) ∈ K)
    (hf : MapsTo (skew T k) K K)
    (hmeet : (K ∩ closure (range fun n : ℕ =>
      (skew T k)^[n + 1] (fun _ => x))).Nonempty) :
    (fun _ => x) ∈ K := by
  obtain ⟨L, hL, hLE, ⟨u, hu, hux⟩, hp, hid⟩ := maps_family T hm x
  let E := ι → X → X
  let act : E → (ι → X) → (ι → X) := fun e v i => e i (v i)
  have hact : ∀ v, Continuous (fun e => act e v) :=
    fun v => continuous_pi fun i => (continuous_apply (v i)).comp (continuous_apply i)
  let C : Set E := {e | (∀ i, e i ∈ L) ∧ ∀ v ∈ K, act e v ∈ K}
  have hC : IsClosed C :=
    (forall_closed (fun i => hL.preimage (continuous_apply i))).inter
      (forall_closed fun v => forall_closed fun _ => hc.preimage (hact v))
  have hpres : ∀ v ∈ K, (fun i => u (v i)) ∈ K := by
    intro v hv
    have h' : Continuous (fun f : X → X => fun i => f (v i)) :=
      continuous_pi fun i => continuous_apply (v i)
    refine closure_minimal (t := (fun f : X → X => fun i => f (v i)) ⁻¹' K)
      ?_ (hc.preimage h') (hLE hu)
    rintro _ ⟨n, rfl⟩
    change (fun i => (post T)^[n+1] id (v i)) ∈ K
    suffices ∀ m : ℕ, (fun i => (post T)^[m] id (v i)) ∈ K from this _
    intro m
    induction m with
    | zero => exact hv
    | succ m ih =>
      rw [iterate_succ_apply']
      exact hd _ ih
  let ev : E → (ι → X) := fun e i => e i x
  have hcEv : Continuous ev := hact (fun _ => x)
  have hmem : ∀ n : ℕ, (skew T k)^[n] (fun _ => x) ∈ ev '' C := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun _ => u, ⟨fun _ => hu, hpres⟩, funext (fun _ => hux)⟩
    | succ n ih =>
      obtain ⟨e, he, heq⟩ := ih
      rw [iterate_succ_apply', ← heq]
      exact ⟨fun i y => (T ^ k i) (e i y),
        ⟨fun i => hp (k i) _ (he.1 i), fun v hv => hf (he.2 v hv)⟩, rfl⟩
  let J := C ∩ ev ⁻¹' K
  have hJ : J.Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hmeet
    have hh : z ∈ ev '' C := closure_minimal (by
      rintro _ ⟨n, rfl⟩
      exact hmem (n+1)) (hC.isCompact.image hcEv).isClosed hz'
    obtain ⟨e, he, rfl⟩ := hh
    exact ⟨e, he, hz⟩
  let : Semigroup E :=
    { mul := fun e f i y => e i (f i y)
      mul_assoc := fun _ _ _ => rfl }
  have hcont : ∀ f : E, Continuous (· * f) := fun f =>
    continuous_pi fun i => continuous_pi fun y =>
      (continuous_apply (f i y)).comp (continuous_apply i)
  have hmul : ∀ e ∈ J, ∀ f ∈ J, e * f ∈ J := by
    intro e he f hff
    refine ⟨⟨?_, fun v hv => he.1.2 _ (hff.1.2 v hv)⟩, he.1.2 _ hff.2⟩
    intro i
    have hh : Continuous (fun p : X → X => fun y => p (f i y)) :=
      continuous_pi fun y => continuous_apply (f i y)
    refine closure_minimal (t := (fun p : X → X => fun y => p (f i y)) ⁻¹' L)
      ?_ (hL.preimage hh) (hLE (he.1.1 i))
    rintro _ ⟨n, rfl⟩
    change (fun y => (post T)^[n+1] id (f i y)) ∈ L
    convert hp ((n+1 : ℕ) : ℤ) (f i) (hff.1.1 i) using 1
    funext y
    rw [post_iterate, zpow_iterate, id_eq]
  obtain ⟨e, he, hi⟩ := exists_idempotent_in_compact_subsemigroup hcont J hJ
    (hC.inter (hc.preimage hcEv)).isCompact hmul
  have hdiag : (fun i => u (ev e i)) = (fun _ => x) := by
    funext i
    exact (hid _ (he.1.1 i) (fun y => congrFun (congrFun hi i) y) _ hu x).trans hux
  exact hdiag ▸ hpres _ he.2

/-- A diagonal point is approximated by minimal skew systems in every
closed set containing it and stable under skew and diagonal shifts. -/
theorem approximate_diagonal (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (k : ι → ℤ) (x : X) (P : Set (ι → X)) (hp : IsClosed P)
    (hx : (fun _ => x) ∈ P) (hd : ∀ v ∈ P, (fun i => T (v i)) ∈ P)
    (hf : MapsTo (skew T k) P P)
    (W : Set (ι → X)) (hw : IsOpen W) (hxw : (fun _ => x) ∈ W) :
    ∃ M : Set (ι → X), IsClosed M ∧ ∃ R : M ≃ₜ M, ForwardMinimal R ∧
      ∃ g : M → ι → X, Continuous g ∧ Semiconj g R (skew T k) ∧
        (∀ z, g z ∈ P) ∧ ∃ z, g z ∈ W := by
  let F := skew T k
  let D : (ι → X) → (ι → X) := fun v i => T (v i)
  have hD : Continuous D := continuous_pi fun i => T.continuous.comp (continuous_apply i)
  have hDP : MapsTo D P P := fun v hv => hd v hv
  have hcomm : Function.Commute F D := by
    intro v
    funext i
    change (T ^ k i) (T (v i)) = T ((T ^ k i) (v i))
    rw [← Homeomorph.mul_apply, ← Homeomorph.mul_apply,
      (Commute.refl T).zpow_left (k i) |>.eq]
  obtain ⟨M, hM, hc, ⟨z, hz⟩, R, hs, hr⟩ :=
    ClopenCorrespondence.orbit_subsystem F (fun _ => x)
  have hMP : M ⊆ P := hM.trans (closure_minimal (by
    rintro _ ⟨n, rfl⟩
    exact hf.iterate _ hx) hp)
  let K := {v : ι → X | ∃ n : ℕ, ∃ w ∈ M, D^[n] w = v}
  have hDK : MapsTo D K K := by
    rintro _ ⟨n, w, hw, rfl⟩
    exact ⟨n+1, w, hw, iterate_succ_apply' D n w⟩
  have hFK : MapsTo F K K := by
    rintro _ ⟨n, w, hw, rfl⟩
    have hFw : F w ∈ M := (show F w = (R ⟨w, hw⟩).val from (hs ⟨w, hw⟩).symm) ▸
      (R ⟨w, hw⟩).prop
    exact ⟨n, F w, hFw, (hcomm.iterate_right n w).symm⟩
  have hx' : (fun _ => x) ∈ closure K := recover_diagonal T hm k x _
    isClosed_closure (fun _ hv => hDK.closure hD hv) (hFK.closure F.continuous)
    ⟨z, subset_closure ⟨0, z, hz, rfl⟩, hM hz⟩
  obtain ⟨_, hv, n, w, hw', rfl⟩ := mem_closure_iff.mp hx' W hw hxw
  refine ⟨M, hc, R, hr, fun y => D^[n] y.val,
    (hD.iterate n).comp continuous_subtype_val, ?_,
    fun y => hDP.iterate n (hMP y.prop), ⟨⟨w, hw'⟩, hv⟩⟩
  intro y
  change D^[n] (R y).val = F (D^[n] y.val)
  rw [hs y]
  exact (hcomm.iterate_right n y.val).symm

end NilBohr.FiberRecurrence
end

/-! ## FiberLifting -/

/-!
# From recurrence of pairs to linear lifting

We adapt the coordinate replacement argument of Glasner, Huang, Shao,
Weiss and Ye (arXiv:2006.12385, §4). The factor need not be open. We
require the common factor point to lie in the interiors of the images.
For the coordinate being changed we subtract its slope from every slope,
so that the action fixes this coordinate. Minimality fixes its value
throughout the auxiliary minimal system. Clearing denominators turns a
multiple return there into an ordinary progression in the original slopes.
-/

section

namespace NilBohr.FiberRecurrence

open Function Set TopologicalSpace

variable {X Y ι : Type} [TopologicalSpace X]

private def shift (T : X ≃ₜ X) (p : ι → ℕ) (n : ℕ) (v : ι → X) : ι → X :=
  fun i => T^[p i * n] (v i)

private theorem shift_continuous (T : X ≃ₜ X) (p : ι → ℕ) (n : ℕ) :
    Continuous (shift T p n) :=
  continuous_pi fun i => (T.continuous.iterate _).comp (continuous_apply i)

private def progressions (T : X ≃ₜ X) (p : ι → ℕ) : Set (ι → X) :=
  {v | ∃ t : ℕ, ∃ x : X, ∀ i, v i = T^[p i * t] x}

private theorem shift_preserves (T : X ≃ₜ X) (p : ι → ℕ) (n : ℕ) :
    MapsTo (shift T p n) (closure (progressions T p)) (closure (progressions T p)) := by
  apply MapsTo.closure _ (shift_continuous T p n)
  rintro v ⟨t, x, hv⟩
  refine ⟨n+t, x, ?_⟩
  intro i
  unfold shift
  rw [hv, ← iterate_add_apply, Nat.mul_add]

private theorem shift_commutes (T : X ≃ₜ X) (p : ι → ℕ) (n : ℕ) (k : ι → ℤ) :
    Function.Commute (shift T p n) (skew T k) := by
  intro v
  funext i
  change T^[p i * n] ((T ^ k i) (v i)) = (T ^ k i) (T^[p i * n] (v i))
  rw [← zpow_iterate, ← zpow_iterate, zpow_zpow_apply, zpow_zpow_apply, add_comm]

private theorem skew_preserves (T : X ≃ₜ X) (p : ι → ℕ) (a : ι) :
    MapsTo (skew T (fun i => (p i : ℤ) - p a)) (closure (progressions T p))
      (closure (progressions T p)) := by
  apply MapsTo.closure _ (skew T _).continuous
  rintro v ⟨t, x, hv⟩
  refine ⟨t + 1, (T ^ (-(p a : ℤ))) x, ?_⟩
  intro i
  change (T ^ ((p i : ℤ) - p a)) (v i) = _
  rw [hv, ← zpow_iterate, ← zpow_iterate, zpow_zpow_apply, zpow_zpow_apply]
  congr 2
  push_cast
  ring

private theorem diagonal_preserves (T : X ≃ₜ X) (p : ι → ℕ) :
    MapsTo (fun v : ι → X => fun i => T (v i)) (closure (progressions T p))
      (closure (progressions T p)) := by
  apply MapsTo.closure _ (continuous_pi fun i => T.continuous.comp (continuous_apply i))
  rintro v ⟨t, x, hv⟩
  refine ⟨t, T x, ?_⟩
  intro i
  change T (v i) = T^[p i*t] (T x)
  rw [hv, ← iterate_succ_apply' T, iterate_succ_apply]

variable [Fintype ι]

/-- Choose times in a multiple return window for all coordinates other
than the frozen one. Negative offsets are accommodated by centering
the window at B. -/
private theorem clear_denominators (p : ι → ℕ) (hp : Injective p) (a : ι) :
    ∃ L : ℕ, 0 < L ∧ ∃ B : ℕ, ∀ i, i ≠ a → ∃ j : ℕ, j ≤ 2*B ∧
      ((p i : ℤ) - p a) * j = p i * (L : ℤ) + ((p i : ℤ) - p a) * B := by
  classical
  let f : ι → ℤ := fun i => if i = a then 1 else (p i : ℤ) - p a
  let L := (∏ i, f i).natAbs
  have hf (i : ι) : f i ≠ 0 := by
    unfold f
    split
    · exact one_ne_zero
    · exact sub_ne_zero.mpr (by exact_mod_cast (hp.ne ‹i ≠ a›))
  have hL : 0 < L := Int.natAbs_pos.mpr
    (Finset.prod_ne_zero_iff.mpr (fun i _ => hf i))
  have hdiv (i : ι) : f i ∣ (p i : ℤ) * L :=
    dvd_mul_of_dvd_right (Int.dvd_natAbs.mpr (Finset.dvd_prod_of_mem f
      (Finset.mem_univ i))) _
  choose b hb using hdiv
  let B := Finset.univ.sup (fun i => (b i).natAbs)
  refine ⟨L, hL, B, ?_⟩
  intro i hi
  have hbi : (b i).natAbs ≤ B := Finset.le_sup (f := fun i => (b i).natAbs)
    (Finset.mem_univ i)
  refine ⟨(b i + B).toNat, by omega, ?_⟩
  have he := hb i
  simp only [f, hi, ↓reduceIte] at he
  rw [Int.toNat_of_nonneg (by omega), mul_add, he]

private def box (V : ι → Set X) : Set (ι → X) :=
  ⋂ i, (fun v : ι → X => v i) ⁻¹' V i

private theorem open_box (V : ι → Set X) (ho : ∀ i, IsOpen (V i)) :
    IsOpen (box V) :=
  isOpen_iInter_of_finite fun i => (ho i).preimage (continuous_apply i)

variable [CompactSpace X] [MetrizableSpace X]

/-- Realize the current finite list of tests on a minimal system in
the progression closure, so that its action fixes coordinate a. -/
private theorem frozen_system (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (p : ι → ℕ) (a : ι) (V : ι → Set X) (ho : ∀ i, IsOpen (V i))
    (t : ℕ) (x : X) (hx : ∀ i, T^[p i*t] x ∈ V i) :
    ∃ M : Set (ι → X), IsClosed M ∧ ∃ R : M ≃ₜ M, ForwardMinimal R ∧
      ∃ g : M → ι → X, Continuous g ∧
        Semiconj g R (skew T (fun i => (p i : ℤ) - p a)) ∧
        (∀ z, g z ∈ closure (progressions T p)) ∧
        ∃ z, g z ∈ box V ∧ ∀ w, g w a = g z a := by
  let k : ι → ℤ := fun i => (p i : ℤ) - p a
  have hdiag : (fun _ : ι => x) ∈ closure (progressions T p) :=
    subset_closure ⟨0, x, by intro i; simp⟩
  obtain ⟨M, hc, R, hr, f, hf, hsemi, hfP, z, hz⟩ := approximate_diagonal T hm k x
    _ isClosed_closure hdiag (fun _ hv => diagonal_preserves T p hv) (skew_preserves T p a)
    (shift T p t ⁻¹' box V) ((open_box V ho).preimage (shift_continuous _ _ _))
    (mem_iInter.mpr hx)
  let g := shift T p t ∘ f
  have hg : Continuous g := (shift_continuous _ _ _).comp hf
  have hs : Semiconj g R (skew T k) :=
    fun u => (congrArg (shift T p t) (hsemi u)).trans (shift_commutes T p t k _)
  refine ⟨M, hc, R, hr, g, hg, hs, fun w => shift_preserves T p t (hfP w), z, hz, ?_⟩
  refine minimal_image_subset hr (fun w => g w a) ((continuous_apply a).comp hg)
    {g z a} isClosed_singleton z ?_
  intro n
  change g (R^[n] z) a = g z a
  rw [hs.iterate_right n, skew_iterate]
  simp [k]

private theorem replace_coordinate {T : X ≃ₜ X} {π : X → Y}
    (h : FiberRecurrence T π) (hm : ForwardMinimal T)
    (p : ι → ℕ) (hp : Injective p) (a : ι) (hpa : 0 < p a)
    (V W : ι → Set X) (hV : ∀ i, IsOpen (V i)) (hW : ∀ i, IsOpen (W i))
    (he : ∀ i, i ≠ a → W i = V i)
    (hl : ∀ x ∈ V a, ∃ y ∈ W a, π x = π y)
    (t : ℕ) (x : X) (hx : ∀ i, T^[p i*t] x ∈ V i) :
    ∃ s : ℕ, ∃ y : X, ∀ i, T^[p i*s] y ∈ W i := by
  obtain ⟨M, hc, R, hr, g, hg, hs, hgP, z, hz, hfix⟩ :=
    frozen_system T hm p a V hV t x hx
  let : CompactSpace M := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨L, hL, B, hB⟩ := clear_denominators p hp a
  obtain ⟨y, hy, heq⟩ := hl (g z a) (mem_iInter.mp hz a)
  obtain ⟨n, ⟨_, w, hw⟩, hn⟩ := h _ y heq _ (hW a) hy (p a * L) (Nat.mul_pos hpa hL)
    M R hr (g ⁻¹' box V) ((open_box _ hV).preimage hg) ⟨z, hz⟩ (2*B)
  let v := g (R^[B*n] w)
  have htarget : shift T p (L*n) v ∈ box W := by
    apply mem_iInter.mpr
    intro i
    change T^[p i*(L*n)] (v i) ∈ W i
    by_cases hi : i = a
    · subst i
      unfold v
      rwa [hfix, ← Nat.mul_assoc]
    obtain ⟨j, hj, heq'⟩ := hB i hi
    have hmatch : T^[p i*(L*n)] (v i) = g (R^[j*n] w) i := by
      unfold v
      rw [hs.iterate_right (B*n), hs.iterate_right (j*n), skew_iterate, skew_iterate,
        ← zpow_iterate, zpow_zpow_apply]
      congr 2
      push_cast
      rw [← mul_assoc _ (j : ℤ), heq', add_mul]
      ring
    rw [hmatch, he i hi]
    exact mem_iInter.mp (show g (R^[j*n] w) ∈ box V from hw j hj) i
  have hcl := shift_preserves T p (L*n) (hgP (R^[B*n] w))
  obtain ⟨u, hu, s, y, hy⟩ := mem_closure_iff.mp hcl (box W) (open_box _ hW) htarget
  exact ⟨s, y, fun i => hy i ▸ (show u i ∈ W i from mem_iInter.mp hu i)⟩

/-- Pairwise recurrence along fibers suffices for simultaneous open-set
lifting of every finite list of distinct linear polynomials. -/
theorem linearLifting [TopologicalSpace Y] {T : X ≃ₜ X} {π : X → Y}
    (h : FiberRecurrence T π) (hm : ForwardMinimal T)
    (hc : Continuous π) (hs : Surjective π) : LinearLifting T π := by
  classical
  intro ι _ p hp V ho hcommon
  obtain ⟨y, hy⟩ := hcommon
  obtain ⟨x₀, rfl⟩ := hs y
  let q := fun i => p i + 1
  have hq : Injective q := fun _ _ he => hp (Nat.add_right_cancel he)
  let W := ⋂ i, π ⁻¹' interior (π '' V i)
  have hW : IsOpen W :=
    isOpen_iInter_of_finite fun _ => isOpen_interior.preimage hc
  let B := fun (s : Finset ι) i => if i ∈ s then V i else W
  have hB (s : Finset ι) (i : ι) : IsOpen (B s i) := by
    unfold B
    split
    · exact ho i
    · exact hW
  have haux (s : Finset ι) : ∃ t : ℕ, ∃ x : X, ∀ i, T^[q i*t] x ∈ B s i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, x₀, ?_⟩
      intro i
      simpa [B] using (show x₀ ∈ W from mem_iInter.mpr hy)
    | @insert a s ha ih =>
      obtain ⟨t, x, hx⟩ := ih
      refine replace_coordinate h hm q hq a (Nat.succ_pos _) _ _ (hB s) (hB (insert a s))
        ?_ ?_ t x hx
      · intro i hi
        simp [B, hi]
      · intro z hz
        simp only [B, ha, ↓reduceIte, Finset.mem_insert_self] at hz ⊢
        obtain ⟨w, hw, he⟩ := interior_subset
          (show π z ∈ interior (π '' V a) from mem_iInter.mp hz a)
        exact ⟨w, hw, he.symm⟩
  obtain ⟨t, x, hx⟩ := haux Finset.univ
  refine ⟨t, T^[t] x, ?_⟩
  intro i
  simpa [B, q, Nat.succ_mul, iterate_add_apply] using hx i

end NilBohr.FiberRecurrence
end

/-! ## CubePairs -/

/-! # Finite sums in the return times of a pair -/

section
namespace NilBohr

def FiniteSumsTo {X : Type} [TopologicalSpace X] (T : X → X) (x y : X) : Prop :=
  ∀ U : Set X, IsOpen U → y ∈ U → ∀ n : ℕ,
    ∃ w : Fin n → ℕ, (∀ i, 0 < w i) ∧
      ∀ s : Finset (Fin n), s.Nonempty → T^[∑ i ∈ s, w i] x ∈ U

end NilBohr
end

/-! ## JointFactor -/

/-! # Separating factors and their joint image

Second countability permits a sequence of factors that separates exactly the
pairs separated by the whole class. Its joint image is compact metrizable.
Arithmetic returns pass to this image without an orbit-closure theorem.
-/

section
noncomputable section

namespace NilBohr
open ProLimits TopologicalSpace Set Function Filter Arithmetic TopologicalReturnTimes
open scoped Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {T : X ≃ₜ X} {R : Y ≃ₜ Y} {Q : Z ≃ₜ Z} {π : X → Y} {f : X → Z}

/-- Descend a factor map constant on the fibers of a compact factor. -/
theorem FactorMap.descend [CompactSpace X] [T2Space Y]
    (h : FactorMap T R π) (h' : FactorMap T Q f)
    (hker : ∀ x y, π x = π y → f x = f y) :
    ∃ g : Y → Z, FactorMap R Q g ∧ f = g ∘ π := by
  let g := f ∘ surjInv h.onto
  have he (x : X) : f x = g (π x) :=
    hker _ _ (rightInverse_surjInv h.onto (π x)).symm
  have e : f = g ∘ π := funext he
  refine ⟨g, ⟨?_, ?_, ?_⟩, e⟩
  · exact (h.cont.isClosedMap.isQuotientMap h.cont h.onto).continuous_iff.mpr (e ▸ h'.cont)
  · intro z
    obtain ⟨x, rfl⟩ := h'.onto z
    exact ⟨_, (he x).symm⟩
  · intro y
    obtain ⟨x, rfl⟩ := h.onto y
    rw [← h.intertwine, ← he, ← he, h'.intertwine]

/-- A single factor in a specified class of systems. -/
structure TestFactor (K : SystemClass) (T : X ≃ₜ X) where
  stage : Stage
  belongs : K stage.X stage.T
  p : X → stage.X
  map : FactorMap T stage.T p

namespace TestFactor
variable {K : SystemClass}

/-- The equivalence relation cut out by all single-stage tests. -/
def Same (K : SystemClass) (T : X ≃ₜ X) (x y : X) : Prop :=
  ∀ A : TestFactor K T, A.p x = A.p y

/-- One countable collection works for all pairs at once. -/
theorem sequence [CompactSpace X] [MetrizableSpace X] (D : TestFactor K T) :
    ∃ A : ℕ → TestFactor K T, ∀ x y, (∀ n, (A n).p x = (A n).p y) → Same K T x y := by
  let O (B : TestFactor K T) : Set (X × X) := {z | B.p z.1 ≠ B.p z.2}
  have ho (B) : IsOpen (O B) :=
    (isClosed_eq (B.map.cont.comp continuous_fst) (B.map.cont.comp continuous_snd)).isOpen_compl
  obtain ⟨s, hs, hu⟩ := isOpen_iUnion_countable O ho
  obtain ⟨A, hA⟩ := (hs.insert D).exists_eq_range (insert_nonempty _ _)
  refine ⟨A, fun x y h B => ?_⟩
  by_contra hn
  have hz : (x,y) ∈ ⋃ i ∈ s, O i := hu.symm ▸ mem_iUnion.mpr ⟨B, hn⟩
  obtain ⟨C, hc, hz'⟩ := mem_iUnion₂.mp hz
  obtain ⟨i, rfl⟩ := (show C ∈ range A by rw [← hA]; exact mem_insert_of_mem _ hc)
  exact hz' (h i)

variable (A : ℕ → TestFactor K T)

def coords (x : X) (i : ℕ) : (A i).stage.X := (A i).p x

theorem coordCont : Continuous (coords A) := continuous_pi fun i => (A i).map.cont

abbrev Image := range (coords A)

instance imageCompact [CompactSpace X] : CompactSpace (Image A) :=
  isCompact_iff_compactSpace.mp (isCompact_range (coordCont A))

def project : X → Image A := rangeFactorization (coords A)

def prodAction : (∀ i, (A i).stage.X) ≃ₜ (∀ i, (A i).stage.X) :=
  Homeomorph.piCongrRight fun i => (A i).stage.T

theorem coordComm : Semiconj (coords A) T (prodAction A) :=
  fun x => funext fun i => (A i).map.intertwine x

def action : Image A ≃ₜ Image A :=
  (prodAction A).subtype (by
    intro z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨T x, coordComm A x⟩
    · rintro ⟨x,hx⟩
      exact ⟨T.symm x, (prodAction A).injective (by
        rw [← coordComm, T.apply_symm_apply, hx])⟩)

theorem projectMap : FactorMap T (action A) (project A) :=
  ⟨(coordCont A).subtype_mk _, rangeFactorization_surjective,
    fun x => Subtype.ext (coordComm A x)⟩

/-- Arithmetic returns pass to the joint image by product convergence. -/
theorem returns (hm : ForwardMinimal T) (h41 : NilSystems.Theorem41 K)
    (z : Image A) : HasSpecialReturnNeighborhoods (action A) z := by
  obtain ⟨x,rfl⟩ := (projectMap A).onto z
  apply hasSpecialReturnNeighborhoods_of_tendsto
  rw [tendsto_subtype_rng]
  apply tendsto_pi_nhds.mpr
  intro i
  have : Nonempty (A i).stage.X := ⟨(A i).p x⟩
  have hr := h41 _ _ (A i).belongs ((A i).map.minimal hm) ((A i).p x)
  rw [tendsto_def]
  intro U hu
  obtain ⟨V,hV,hvo,hx⟩ := mem_nhds_iff.mp hu
  apply mem_of_superset (mem_arithmeticFilter.mpr (hr V hvo hx))
  intro d hd
  rw [mem_preimage, ← (projectMap A).intertwine.iterate_right]
  apply hV
  change (A i).p (T^[d] x) ∈ V
  rw [(A i).map.intertwine.iterate_right]
  exact hd.2

end TestFactor
end NilBohr
end
end

/-! ## MaximalFactor -/

/-! # Maximal inverse limits from common refinements -/

section
namespace NilBohr.TestFactor
open ProLimits TopologicalSpace Set Function

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  {K : SystemClass} {T : X ≃ₜ X}

def Refines (C A : TestFactor K T) : Prop :=
  ∀ x y, C.p x = C.p y → A.p x = A.p y

theorem chain (D : TestFactor K T)
    (join : ∀ A B : TestFactor K T, ∃ C, Refines C A ∧ Refines C B) :
    ∃ A : ℕ → TestFactor K T, (∀ i, Refines (A (i+1)) (A i)) ∧
      ∀ x y, (∀ n, (A n).p x = (A n).p y) → Same K T x y := by
  obtain ⟨B,hB⟩ := sequence D
  choose j hj using join
  let A : ℕ → TestFactor K T := Nat.rec (B 0) (fun i a => j a (B (i+1)))
  refine ⟨A, fun i => (hj (A i) _).1, fun x y h => hB x y (fun i => ?_)⟩
  cases i with
  | zero => exact h 0
  | succ n => exact (hj (A n) _).2 x y (h (n+1))

omit [MetrizableSpace X] in
theorem tower (A : ℕ → TestFactor K T) (hA : ∀ i, Refines (A (i+1)) (A i)) :
    IsPro K (Image A) (action A) := by
  choose b hb using fun i => (A (i+1)).map.descend (A i).map (hA i)
  have hc (i : ℕ) (x : X) : b i ((A (i+1)).p x) = (A i).p x :=
    (congrFun (hb i).2 x).symm
  refine ⟨{
    stage := fun i => (A i).stage
    belongs := fun i => (A i).belongs
    bond := b
    bondCont := fun i => (hb i).1.cont
    bondOnto := fun i => (hb i).1.onto
    bondComm := fun i => (hb i).1.intertwine
    p := fun i z => z.val i
    cont := fun i => (continuous_apply i).comp continuous_subtype_val
    comm := fun _ _ => rfl
    compat := ?_
    separate := fun _ _ h => Subtype.ext (funext h)
    realize := ?_
  }⟩
  · intro i z
    obtain ⟨x,rfl⟩ := (projectMap A).onto z
    exact hc i x
  · intro z hz
    let F (i : ℕ) := {x : X | (A i).p x = z i}
    have cl (i) : IsClosed (F i) := isClosed_eq (A i).map.cont continuous_const
    have down (i) : F (i+1) ⊆ F i := by
      intro x hx
      exact (hc i x).symm.trans ((congrArg (b i) hx).trans (hz i))
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F down (fun i => (A i).map.onto (z i)) (cl 0).isCompact cl
    exact ⟨project A x, mem_iInter.mp hx⟩

omit [MetrizableSpace X] in
theorem universal (A : ℕ → TestFactor K T)
    (hA : ∀ x y, (∀ n, (A n).p x = (A n).p y) → Same K T x y)
    (hpro : IsPro K (Image A) (action A)) :
    MaximalProFactor K T (action A) (project A) := by
  refine ⟨projectMap A, hpro, ?_⟩
  intro Z _ _ _ Q f hf hZ
  obtain ⟨P⟩ := hZ
  apply (projectMap A).descend hf
  intro x y hxy
  have hs : Same K T x y := hA x y (fun i => congrFun (congrArg Subtype.val hxy) i)
  apply P.separate
  intro i
  exact hs {
    stage := P.stage i
    belongs := P.belongs i
    p := P.p i ∘ f
    map := ⟨(P.cont i).comp hf.cont, (P.onto i).comp hf.onto,
      fun x => (congrArg (P.p i) (hf.intertwine x)).trans (P.comm i (f x))⟩ }

/-- Only a single stage and pairwise common refinements are needed.
No closure under infinite products is assumed. -/
theorem maximal_of_refinements
    (h : ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
      [Nonempty Y] (R : Y ≃ₜ Y), ForwardMinimal R →
      Nonempty (TestFactor K R) ∧
      ∀ A B : TestFactor K R, ∃ C, Refines C A ∧ Refines C B) :
    HasMaximalFactors K := by
  intro Y _ _ _ _ R hm
  obtain ⟨⟨D⟩,hj⟩ := h Y R hm
  obtain ⟨A,hA,hs⟩ := chain D hj
  exact ⟨Image A, inferInstance, inferInstance, inferInstance, action A, project A,
    universal A hs (tower A hA)⟩

end NilBohr.TestFactor
end

/-! ## Routes -/

/-! # Two routes to the piecewise syndetic implication

One route uses finite-stage refinements and diagonal saturation. The other
asks for linear lifting on the joint image of all arithmetic factors.
-/

section
namespace NilBohr
open ProLimits NilSystems TopologicalSpace TopologicalReturnTimes TestFactor

/-- A system all of whose point returns contain arithmetic neighborhoods. -/
def ArithmeticSystem : SystemClass := fun _ _ T => ∀ x, HasSpecialReturnNeighborhoods T x

theorem arithmetic_system_returns : Theorem41 ArithmeticSystem :=
  by intro X _ _ _ _ T h _; exact h

theorem arithmetic_trivial_factor {X : Type} [TopologicalSpace X] [Nonempty X]
    (T : X ≃ₜ X) : Nonempty (TestFactor ArithmeticSystem T) := by
  refine ⟨{
    stage := { X := Unit, T := Homeomorph.refl Unit }
    p := fun _ => ()
    belongs := ?_
    map := ⟨continuous_const, fun u => ⟨Classical.ofNonempty, Subsingleton.elim _ u⟩,
      fun _ => rfl⟩
  }⟩
  intro x U _ hx
  refine ⟨1, one_pos, fun _ => .atom 0 1 one_pos, 1, one_pos, fun d hd => ⟨hd.1, ?_⟩⟩
  exact (Subsingleton.elim x _ : x = (Homeomorph.refl Unit)^[d] x) ▸ hx

/-- Qualitative lifting solely in terms of arithmetic factors. -/
def ArithmeticLifting : Prop :=
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y), ForwardMinimal T →
    FactorMap T R π → (∀ x y, π x = π y ↔ Same ArithmeticSystem T x y) →
    LinearLifting T π

/-- The joint factor is constructed here. No general Lie theory is required
to deduce Theorem 1.7(ii) from this lifting hypothesis. -/
theorem piecewise_of_arithmetic_lifting (h : ArithmeticLifting)
    {S : Set ℕ} (hs : PiecewiseSyndetic S) (hr : NilBohrRecurrent S) : TwoLarge S := by
  apply (twoLarge_iff_clopenRecurrence S).mpr
  intro X _ _ _ _ T hm
  obtain ⟨D⟩ := arithmetic_trivial_factor T
  obtain ⟨A,hA⟩ := sequence D
  let : Nonempty (Image A) := ⟨project A (Classical.ofNonempty : X)⟩
  have hp := projectMap A
  have hl := h X _ T _ _ hm hp (fun x y =>
    ⟨fun he => hA x y (congrFun (congrArg Subtype.val he)),
      fun he => Subtype.ext (funext (fun i => he (A i)))⟩)
  exact two_cells hs hm hp hl (multiple_of_theorem41 arithmetic_system_returns hr
    _ _ (returns A hm arithmetic_system_returns) (hp.minimal hm))

def CommonRefinements (K : SystemClass) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    [Nonempty Y] (R : Y ≃ₜ Y), ForwardMinimal R →
    Nonempty (TestFactor K R) ∧
    ∀ A B : TestFactor K R, ∃ C, Refines C A ∧ Refines C B

theorem Theorems.corollary45_of_diagrams
    (coord : CoordinateInput) (join : CommonRefinements IsNil)
    (sat : HasSaturatedDiagrams IsNil) (hit : Alweiss.PointwiseInput) :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 :=
  Theorems.corollary45 (theorem41_of_coordinates coord) (maximal_of_refinements join)
    sat.characteristic (Alweiss.fromPrefix (Alweiss.fromPointwise hit))

theorem Theorems.corollary45_of_lifting
    (lift : ArithmeticLifting) (hit : Alweiss.PointwiseInput) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E ∧
      TwoLarge (offThree ∪ E) ∧ ¬ RLarge (offThree ∪ E) 3 ∧
      ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
      Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
      ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) := by
  obtain ⟨E,hr,he⟩ := Alweiss.seed (Alweiss.fromPrefix (Alweiss.fromPointwise hit))
  have ht := not_three_large_union he
  exact ⟨E,hr,he,piecewise_of_arithmetic_lifting lift
    (offThree_syndetic.piecewise.mono Set.subset_union_left)
    (hr.mono Set.subset_union_right), ht, fun h => ht (h 3 (by decide)), split_offThree E he⟩

end NilBohr
end

/-! ## PairCriterion -/

/-! # Finite sums, characteristic factors and piecewise syndeticity

A finite Hales-Jewett argument applied to colors recording a residue and
an orbit visit handles all positive powers in the pair criterion.
-/

section
namespace NilBohr
open Function Set TopologicalSpace SyndeticReturns ProLimits TestFactor NilSystems

variable {X Y : Type} [TopologicalSpace X] {T : X ≃ₜ X}

theorem FiniteSumsTo.colored {x y : X} (h : FiniteSumsTo T x y)
    (U : Set X) (ho : IsOpen U) (hy : y ∈ U) {κ : Type} [Finite κ]
    (c : ℕ → κ) (ℓ : ℕ) :
    ∃ d : ℕ, 0 < d ∧ T^[d] x ∈ U ∧ ∃ a : ℕ, ∀ j : ℕ, j ≤ ℓ → c (a + j*d) = c a := by
  classical
  obtain ⟨ι, inst, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin (ℓ + 1)) κ
  let _ : Fintype ι := inst
  let e := Fintype.equivFin ι
  obtain ⟨v, hv, hsum⟩ := h U ho hy (Fintype.card ι)
  let w : ι → ℕ := fun i => v (e i)
  obtain ⟨L, color, hL⟩ := hι (fun u => c (∑ i, (u i).val * w i))
  let I := Finset.univ.filter (fun i => L.idxFun i = none)
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ := L.proper
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let d := ∑ i ∈ I, w i
  let a := ∑ i, ((L.idxFun i).map Fin.val).getD 0 * w i
  have hmono (j : ℕ) (hj : j ≤ ℓ) : c (a + j * d) = color := by
    rw [show a + j*d = ∑ i, (L ⟨j, Nat.lt_succ_of_le hj⟩ i).val * w i from
      (weighted_sum L w ⟨j, Nat.lt_succ_of_le hj⟩).symm]
    exact hL _
  have hd : 0 < d := Finset.sum_pos (fun i _ => hv (e i)) hI
  have hbase : c a = color := by simpa using hmono 0 (Nat.zero_le _)
  refine ⟨d, hd, ?_, a, fun j hj => (hmono j hj).trans hbase.symm⟩
  simpa only [Finset.sum_map, e.coe_toEmbedding, d, w] using
    hsum (I.map e.toEmbedding) hI.map

theorem FiniteSumsTo.colored_power {x y : X} (h : FiniteSumsTo T x y)
    (U : Set X) (ho : IsOpen U) (hy : y ∈ U) (q : ℕ) (hq : 0 < q)
    {κ : Type} [Finite κ] (c : ℕ → κ) (ℓ : ℕ) :
    ∃ d : ℕ, 0 < d ∧ T^[q*d] x ∈ U ∧ ∃ a : ℕ, ∀ j : ℕ, j ≤ ℓ → c (a + j*d) = c a := by
  let c' : ℕ → Fin q × κ := fun n => (⟨n % q, Nat.mod_lt _ hq⟩, c (n/q))
  obtain ⟨b, hb, hx, a, hc⟩ := h.colored U ho hy c' (ℓ+1)
  have he : (a + b) % q = a % q := by
    simpa only [one_mul] using congrArg (fun p => p.1.val) (hc 1 (by omega))
  have hd : q ∣ b := by
    rw [← Nat.modEq_zero_iff_dvd]
    exact Nat.ModEq.add_left_cancel' a (by rw [Nat.add_zero]; exact he)
  obtain ⟨d,rfl⟩ := hd
  refine ⟨d, Nat.pos_of_mul_pos_left hb, hx, a/q, fun j hj => ?_⟩
  have he' := congrArg Prod.snd (hc j (by omega))
  change c ((a + j * (q*d)) / q) = c (a/q) at he'
  rwa [← Nat.mul_assoc, Nat.mul_comm j q, Nat.mul_assoc, Nat.add_mul_div_left _ _ hq] at he'

theorem fiber_of_sums {π : X → Y} (h : ∀ x y, π x = π y → FiniteSumsTo T x y) :
    FiberRecurrence T π := by
  classical
  intro x y hxy U ho hy q hq Z _ _ _ R hm V hv hn ℓ
  let W (n : ℕ) := ((R : Z → Z)^[n]) ⁻¹' V
  have hW : (univ : Set Z) ⊆ ⋃ n, W n := by
    intro z _
    obtain ⟨n, _, hh⟩ := hm z V hv hn
    exact mem_iUnion.mpr ⟨n, hh⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover W
    (fun n => hv.preimage (R.continuous.iterate _)) hW
  obtain ⟨z, _⟩ := hn
  have hchoice : ∀ n : ℕ, ∃ i : ↥F, R^[n] z ∈ W i.val := by
    intro n
    obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp (hF (mem_univ (R^[n] z)))
    exact ⟨⟨i, hi⟩, hi'⟩
  choose c hc using hchoice
  obtain ⟨d,hd,hx,a,hmono⟩ := (h x y hxy).colored_power U ho hy q hq c ℓ
  refine ⟨d, ⟨hd, R^[(c a).val + a] z, fun j hj => ?_⟩, hx⟩
  have ht := hc (a + j*d)
  rw [hmono j hj] at ht
  change R^[(c a).val] (R^[a + j*d] z) ∈ V at ht
  rw [← iterate_add_apply] at ht ⊢
  rwa [show j*d + ((c a).val + a) = (c a).val + (a + j*d) by omega]

/-- A purely pairwise separation property. No return set downstairs occurs
in the statement. -/
def CubeSeparation (K : SystemClass) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
    [Nonempty Z] (R : Z ≃ₜ Z), ForwardMinimal R →
      ∀ x y, Same K R x y → FiniteSumsTo R x y

theorem CubeSeparation.lift (h : CubeSeparation ArithmeticSystem) : ArithmeticLifting := by
  intro Z W _ _ _ _ _ _ _ R Q π hm hf he
  exact (fiber_of_sums (fun x y e => h Z R hm x y ((he x y).mp e))).linearLifting
    hm hf.cont hf.onto

theorem CubeSeparation.characteristic {K : SystemClass} (h : CubeSeparation K) :
    Characteristic K := by
  intro Z W _ _ _ _ _ _ _ R Q π hm hf
  refine (fiber_of_sums (T := R) (π := π) ?_).linearLifting hm hf.cont hf.onto
  intro x y he
  apply h Z R hm
  intro A
  obtain ⟨g, _, hg⟩ := hf.maximal _ A.stage.T A.p A.map (isPro_of_mem A.belongs)
  exact (congrFun hg x).trans ((congrArg g he).trans (congrFun hg y).symm)

end NilBohr
end

/-! ## PolynomialModels -/

/-!
# Reduction of the reverse implications to a geometric orbit theorem

The weighted polynomial group, integer-valued subgroup, compact quotient,
shift action, and minimal subsystem through each point are constructed in
Lean. The remaining input says that such minimal subsystems are conjugate to
translations on compact nilmanifolds. It involves no arithmetic recurrence
or approximation statements. The point and multiple return tests follow
from the scalar observable and the quantitative matrix decoder.
-/

section
noncomputable section

namespace NilBohr.PolyGroup

open PolynomialRounding TopologicalSpace ProLimits NilSystems ReverseModels Alweiss
open scoped Manifold ContDiff

/-- Geometric identification of minimal subsystems of the weighted polynomial
shift modulo integer-valued matrices. The implication about integer values,
together with `Level.lattice`, gives equality of the subgroup with the
integer-valued subgroup. -/
def MinimalShiftInput : Prop :=
  ∀ {n : ℕ} {a : Fin n → ℕ} (ha : StrictMono a) (M : Level ha.monotone),
    (∀ A ∈ M.H, IntegerValued A.mat) →
    ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [Nonempty Z]
      (R : Z ≃ₜ Z) (g : Z → M.Space), Submodel R M.action g → IsNil Z R

/-- Compact Hausdorff models of nilrotations are metrizable. -/
theorem metrizable_of_nil {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {R : Z ≃ₜ Z} (h : IsNil Z R) : MetrizableSpace Z := by
  obtain ⟨M, e, _⟩ := h
  let : IsTopologicalGroup M.G := topologicalGroup_of_lieGroup 𝓘(ℝ, M.E) ∞
  let : SecondCountableTopology (M.G ⧸ M.Γ) := inferInstance
  let : SecondCountableTopology Z := e.isEmbedding.secondCountableTopology
  infer_instance

/-- The geometric identification alone implies the model used by the decoder. -/
theorem orbit_of_minimal_shift (hs : MinimalShiftInput) : OrbitInput IsNil := by
  intro n a ha B hB
  let V := Finset.univ.sup a
  have hv (i : Fin n) : a i ≤ V := Finset.le_sup (f := a) (Finset.mem_univ _)
  obtain ⟨M,ht,hM⟩ := full_tower ha.monotone hv
  let : CompactSpace M.Space := M.compact
  let : T2Space M.Space := M.hausdorff
  obtain ⟨x,F,hF,hseq⟩ := level_observation M hM B hB
  obtain ⟨Z,t,c,b,R,g,hg,z,hz⟩ := ht.minimal_model x
  let : Nonempty Z := ⟨z⟩
  have hnil := hs ha M hM Z R g hg
  refine ⟨Z,t,c,metrizable_of_nil hnil,⟨z⟩,R,hnil,hg.minimal,z,F ∘ g,hF.comp hg.cont,?_⟩
  intro d
  rw [Function.comp_apply, hg.intertwines.iterate_right d z, hz, hseq]

/-- Proposition 4.2 reduced to two geometric assertions about coordinates
and the structure of the minimal polynomial subsystems. -/
theorem proposition_4_2_of_geometry (hc : CoordinateInput) (hs : MinimalShiftInput)
    (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  proposition_4_2_of_coordinates hc (orbit_of_minimal_shift hs) S

end NilBohr.PolyGroup
end
end

/-! ## FacePairs -/

/-!
# Integer and positive face parameters

An open test on finitely many vertices of a cube based at x can be
preserved while increasing any one parameter by an arbitrarily large
return time of x. This avoids any assumption about the direction of time
in results stated for the face group of an invertible minimal system.
-/

section

namespace NilBohr

open Set Function FiberRecurrence

variable {X : Type} [TopologicalSpace X]

/-- The nonempty vertices of a dynamical cube with integer face times. -/
def faceOrbit (T : X ≃ₜ X) (x : X) (n : ℕ) :
    Set ({s : Finset (Fin n) // s.Nonempty} → X) :=
  range fun w : Fin n → ℤ => fun s => (T ^ (∑ i ∈ s.val, w i)) x

/-- In each dimension the punctured constant cube at y is in the closure
of the face orbit of the constant cube at x. -/
def FacePair (T : X ≃ₜ X) (x y : X) : Prop :=
  ∀ n : ℕ, (fun _ => y) ∈ closure (faceOrbit T x n)

/-- Increase the parameters at all positions in a given finite set,
keeping a prescribed open condition on every nonempty vertex. -/
theorem positive_face_times (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (x : X) (U : Set X) (ho : IsOpen U) {n : ℕ}
    (w : Fin n → ℤ) (hw : ∀ s : Finset (Fin n), s.Nonempty → (T ^ (∑ i ∈ s, w i)) x ∈ U)
    (A : Finset (Fin n)) :
    ∃ v : Fin n → ℤ, (∀ i ∈ A, 0 < v i) ∧
      ∀ s : Finset (Fin n), s.Nonempty → (T ^ (∑ i ∈ s, v i)) x ∈ U := by
  induction A using Finset.induction_on with
  | empty => exact ⟨w, by simp, hw⟩
  | @insert a A ha ih =>
    obtain ⟨v, hv, hv'⟩ := ih
    let V := ⋂ s : {s : Finset (Fin n) // s.Nonempty},
      (T ^ (∑ i ∈ s.val, v i)) ⁻¹' U
    have hV : IsOpen V :=
      isOpen_iInter_of_finite fun s => ho.preimage (T ^ (∑ i ∈ s.val, v i)).continuous
    have hx : x ∈ V := mem_iInter.mpr fun s => hv' s.val s.prop
    obtain ⟨m, hm', hmV⟩ := hm (T^[(v a).natAbs] x) V hV ⟨x, hx⟩
    rw [← iterate_add_apply] at hmV
    let r := m + (v a).natAbs
    let z : Fin n → ℤ := fun i => v i + if a = i then (r : ℤ) else 0
    refine ⟨z, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [z, r, ↓reduceIte]
        omega
      · have hne : a ≠ i := fun h => ha (h.symm ▸ hi)
        simpa [z, hne] using hv i hi
    · intro s hs
      simp only [z, Finset.sum_add_distrib, Finset.sum_ite_eq]
      by_cases ha' : a ∈ s
      · simp only [ha', ↓reduceIte]
        rw [← zpow_zpow_apply, FiberRecurrence.zpow_iterate]
        exact mem_iInter.mp hmV ⟨s, hs⟩
      · simpa [ha'] using hv' s hs

/-- Integer face-orbit closure suffices for positive finite sums. -/
theorem FacePair.finiteSumsTo {T : X ≃ₜ X} {x y : X}
    (h : FacePair T x y) (hm : ForwardMinimal T) : FiniteSumsTo T x y := by
  intro U ho hy n
  let W := ⋂ s : {s : Finset (Fin n) // s.Nonempty},
    (fun f : {s : Finset (Fin n) // s.Nonempty} → X => f s) ⁻¹' U
  have hW : IsOpen W := isOpen_iInter_of_finite fun s => ho.preimage (continuous_apply s)
  obtain ⟨_, hv, w, rfl⟩ := mem_closure_iff.mp (h n) W hW (mem_iInter.mpr fun _ => hy)
  obtain ⟨v, hv, hv'⟩ := positive_face_times T hm x _ ho w
    (fun s hs => mem_iInter.mp hv ⟨s, hs⟩) Finset.univ
  have hp (i) : 0 < v i := hv i (Finset.mem_univ _)
  refine ⟨fun i => (v i).toNat, fun i => by change 0 < (v i).toNat; have := hp i; omega, ?_⟩
  intro s hs
  rw [← FiberRecurrence.zpow_iterate, Nat.cast_sum]
  simpa only [Int.toNat_of_nonneg (hp _).le] using hv' s hs

end NilBohr
end

/-! ## FaceIdeal -/

/-!
# A compact semigroup lemma for the face action

The gluing argument uses a generalized inverse in the pointwise closure
of a family of continuous actions. We use the action on the two layers of
a cube separately, so only the first projection needs to be idempotent.
See Shao and Ye, arXiv:1007.0189, Lemma 5.1.
-/

section

namespace NilBohr.Face

open Function Set FiberRecurrence

variable {Z : Type} [TopologicalSpace Z]

abbrev Maps (Z : Type) := (Z → Z) × (Z → Z)

def mul (p q : Maps Z) : Maps Z := (p.1 ∘ q.1, p.2 ∘ q.2)

omit [TopologicalSpace Z] in
theorem mul_assoc' (p q r : Maps Z) : mul (mul p q) r = mul p (mul q r) := rfl

theorem mul_cont (q : Maps Z) : Continuous (fun p => mul p q) :=
  Continuous.prodMk
    (continuous_pi fun z => (continuous_apply (q.1 z)).comp continuous_fst)
    (continuous_pi fun z => (continuous_apply (q.2 z)).comp continuous_snd)

variable [CompactSpace Z] [T2Space Z]

theorem ideal (G : Set (Maps Z)) (hne : G.Nonempty)
    (hc : ∀ p ∈ G, Continuous p.1 ∧ Continuous p.2)
    (hm : ∀ p ∈ G, ∀ q ∈ G, mul p q ∈ G) :
    ∃ L : Set (Maps Z), L.Nonempty ∧ IsClosed L ∧ L ⊆ closure G ∧
      (∀ p ∈ closure G, ∀ q ∈ L, mul p q ∈ L) ∧
      ∀ p ∈ L, ∃ q ∈ L, mul (mul q p) p = p ∧ ∀ r ∈ L, mul (mul r p) q = r := by
  let E := closure G
  have hE : ∀ p ∈ E, ∀ q ∈ E, mul p q ∈ E := by
    intro p hp q hq
    refine closure_minimal (t := (fun g => mul g q) ⁻¹' E) ?_
      (isClosed_closure.preimage (mul_cont q)) hp
    intro g hg
    have hh : Continuous (fun a => mul g a) :=
      Continuous.prodMk
        (continuous_pi fun z => (hc g hg).1.comp ((continuous_apply z).comp continuous_fst))
        (continuous_pi fun z => (hc g hg).2.comp ((continuous_apply z).comp continuous_snd))
    exact MapsTo.closure (show MapsTo (mul g) G G from fun _ ha => hm g hg _ ha) hh hq
  let S := {I : Set (Maps Z) | IsClosed I ∧ I.Nonempty ∧ ∀ p ∈ E, ∀ q ∈ I, mul p q ∈ I}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ I ∈ S, ∀ B ∈ c, I ⊆ B := by
    intro c hsub hchain hne'
    let : Nonempty c := hne'.coe_sort
    refine ⟨⋂₀ c, ⟨isClosed_sInter (fun _ ht => (hsub ht).1), ?_, ?_⟩,
      fun _ ht => sInter_subset_of_mem ht⟩
    · have hdir : DirectedOn (· ⊇ ·) c := by
        intro A hA B hB
        by_cases h : A = B
        · subst B
          exact ⟨A, hA, Subset.rfl, Subset.rfl⟩
        rcases hchain hA hB h with h | h
        · exact ⟨A, hA, Subset.rfl, h⟩
        · exact ⟨B, hB, h, Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hdir (fun _ ht => (hsub ht).2.1)
        (fun _ ht => (hsub ht).1.isCompact) (fun _ ht => (hsub ht).1)
    · intro p hp q hq
      exact mem_sInter.mpr fun L hL => (hsub hL).2.2 p hp q (mem_sInter.mp hq L hL)
  obtain ⟨L, hLE, hL⟩ := zorn_superset_nonempty S hchain E ⟨isClosed_closure, hne.closure, hE⟩
  obtain ⟨hLc, hLn, hLm⟩ := hL.prop
  refine ⟨L, hLn, hLc, hLE, hLm, ?_⟩
  intro p hp
  have hLx (x) (hx : x ∈ L) : (fun a => mul a x) '' L = L := by
    refine hL.eq_of_subset ⟨(hLc.isCompact.image (mul_cont x)).isClosed, hLn.image _, ?_⟩ ?_
    · rintro g hg _ ⟨a, ha, rfl⟩
      exact ⟨_, hLm g hg a ha, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact hLm a (hLE ha) x hx
  have hLp := hLx p hp
  have hLpp : p ∈ (fun a => mul a p) '' L := hLp.symm ▸ hp
  obtain ⟨a, ha, hap⟩ := hLpp
  -- The left ideal L p equals L. Every element of L fixing p on the
  -- left fixes the whole L-orbit on the right after taking an idempotent.
  let F := {u ∈ L | mul u p = p}
  have hFc : IsClosed F := hLc.inter (isClosed_eq (mul_cont p) continuous_const)
  let : Semigroup (Maps Z) := { mul := mul, mul_assoc := mul_assoc' }
  obtain ⟨u, hu, huid⟩ := exists_idempotent_in_compact_subsemigroup mul_cont F ⟨a, ha, hap⟩
    hFc.isCompact (by
      intro u hu v hv
      refine ⟨hLm u (hLE hu.1) v hv.1, ?_⟩
      change mul (mul u v) p = p
      rw [mul_assoc', hv.2, hu.2])
  have habs (e) (he : e ∈ L) (heid : mul e e = e) (r) (hr : r ∈ L) : mul r e = r := by
    obtain ⟨c, _, hce⟩ := (show r ∈ (fun b => mul b e) '' L from (hLx e he).symm ▸ hr)
    rw [← hce, mul_assoc', heid]
  obtain ⟨q, hq, he⟩ := (show u ∈ (fun b => mul b p) '' L from hLp.symm ▸ hu.1)
  change mul q p = u at he
  refine ⟨q, hq, by rw [he, hu.2], fun r hr => ?_⟩
  rw [mul_assoc']
  refine habs _ (hLm p (hLE hp) q hq) ?_ r hr
  rw [← mul_assoc', mul_assoc' p q p, he, habs u hu.1 huid p hp]

/-- Move a point over a constant lower layer into the orbit closure of
the double constant, keeping it inside an arbitrary closed invariant set.
The projection of the layer action on the upper layer is assumed minimal
on its orbit closure. -/
theorem glue (G : Set (Maps Z)) (hne : G.Nonempty)
    (hc : ∀ p ∈ G, Continuous p.1 ∧ Continuous p.2)
    (hm : ∀ p ∈ G, ∀ q ∈ G, mul p q ∈ G)
    (D : ℤ → Z → Z) (hd : ∀ n, (id, D n) ∈ G)
    (x : Z) (B : Set Z)
    (hproj : ∀ A : Set Z, A.Nonempty → IsClosed A → A ⊆ B →
      (∀ p ∈ G, MapsTo p.2 A A) → B ⊆ A)
    (hbx : ∀ p ∈ G, p.2 x ∈ B) (hbc : IsClosed B)
    (P K : Set (Z × Z)) (hp : IsClosed P) (hk : IsClosed K)
    (hp' : ∀ p ∈ G, ∀ a b, (a,b) ∈ P → (p.1 a,p.2 b) ∈ P)
    (hk' : ∀ p ∈ G, ∀ a b, (a,b) ∈ K → (p.1 a,p.2 b) ∈ K)
    (hx : (x,x) ∈ P) (w : Z) (hw : (x,w) ∈ K)
    (hw' : (x,w) ∈ closure {z : Z × Z | z.1 ∈ B ∧ ∃ n, z.2 = D n z.1}) :
    (P ∩ K).Nonempty := by
  obtain ⟨L, hLn, hLc, hLE, hLm, hLi⟩ := ideal G hne hc hm
  have hpL (p) (h : p ∈ L) (a b : Z) (hab : (a,b) ∈ P) : (p.1 a, p.2 b) ∈ P :=
    closure_minimal (t := (fun q : Maps Z => (q.1 a,q.2 b)) ⁻¹' P)
      (fun q hq => hp' q hq _ _ hab)
      (hp.preimage (((continuous_apply a).comp continuous_fst).prodMk
        ((continuous_apply b).comp continuous_snd))) (hLE h)
  let pr := fun p : Maps Z => p.2 x
  have hpr : Continuous pr := (continuous_apply x).comp continuous_snd
  have hcover : B ⊆ pr '' L := by
    refine hproj _ (hLn.image _) (hLc.isCompact.image hpr).isClosed ?_ ?_
    · rintro _ ⟨p, h, rfl⟩
      exact closure_minimal (t := pr ⁻¹' B) (fun g hg => hbx g hg)
        (hbc.preimage hpr) (hLE h)
    · rintro p hp _ ⟨q, hq, rfl⟩
      exact ⟨_, hLm p (subset_closure hp) q hq, rfl⟩
  let A : Set (Maps Z × Z) := {z | z.1 ∈ L ∧ ∃ n, z.2 = D n (pr z.1)}
  let probe : Maps Z × Z → Z × Z := fun z => (pr z.1, z.2)
  have hprobe : Continuous probe := (hpr.comp continuous_fst).prodMk continuous_snd
  have hmem : (x,w) ∈ probe '' closure A := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image hprobe).isClosed hw'
    rintro ⟨z,v⟩ ⟨hz, n, hv⟩
    obtain ⟨q, hq, he⟩ := hcover hz
    change pr q = z at he
    subst z
    exact ⟨(q,v), subset_closure ⟨hq,n,hv⟩, rfl⟩
  obtain ⟨⟨p,b⟩, hab, he⟩ := hmem
  obtain ⟨hx', hb⟩ := Prod.mk.inj he
  change b = w at hb
  subst b
  change p.2 x = x at hx'
  have hpl : p ∈ L := closure_minimal (s := A) (t := Prod.fst ⁻¹' L)
    (fun _ hz => hz.1) (hLc.preimage continuous_fst) hab
  obtain ⟨q, hq, hqp, hright⟩ := hLi _ hpl
  have hqx : q.2 x = x := by
    have heq := congrFun (congrArg Prod.snd hqp) x
    change q.2 (p.2 (p.2 x)) = p.2 x at heq
    simpa only [hx'] using heq
  have hmid : (p.1 (q.1 x),w) ∈ P := by
    let f : Maps Z × Z → Z × Z := fun z => (z.1.1 (q.1 x),z.2)
    have hf : Continuous f :=
      ((continuous_apply _).comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd
    refine closure_minimal (t := f ⁻¹' P) ?_ (hp.preimage hf) hab
    rintro ⟨r,v⟩ ⟨hr,n,hv⟩
    have ha := hpL q hq x x hx
    rw [hqx] at ha
    have hb := hpL r hr _ _ ha
    change v = D n (r.2 x) at hv
    subst v
    exact hp' _ (hd n) _ _ hb
  refine ⟨(p.1 x, p.2 w), ?_, ?_⟩
  · have hh := hpL p hpl _ _ hmid
    have heq : p.1 (p.1 (q.1 x)) = p.1 x := congrFun (congrArg Prod.fst (hright p hpl)) x
    rwa [heq] at hh
  · exact closure_minimal (t := (fun q : Maps Z => (q.1 x,q.2 w)) ⁻¹' K)
      (fun q hq => hk' q hq _ _ hw)
      (hk.preimage (((continuous_apply x).comp continuous_fst).prodMk
        ((continuous_apply w).comp continuous_snd))) (hLE hpl)

end NilBohr.Face
end

/-! ## FaceActions -/

/-!
# Minimality for the face and cube groups

Following the enveloping semigroup argument of Glasner and the proof of
Shao and Ye (arXiv:1007.0189), we work directly with compact families
of maps. The empty vertex is fixed by the face group.
-/

section

namespace NilBohr.Face

open Set Function FiberRecurrence

variable {X ι W : Type} [TopologicalSpace X]

def mapAt (S : Set ι) [DecidablePred (· ∈ S)] (e : ι → X → X) (v : ι → X) : ι → X :=
  fun i => if i ∈ S then e i (v i) else v i

theorem mapAt_cont (S : Set ι) [DecidablePred (· ∈ S)] (v : ι → X) :
    Continuous (fun e => mapAt S e v) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simpa [mapAt, hi] using
      (show Continuous (fun e : ι → X → X => e i (v i)) from
        (continuous_apply _).comp (continuous_apply _))
  · simp [mapAt, hi]
    exact continuous_const

variable [CompactSpace X] [T2Space X]

theorem recover (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (S : Set ι) [DecidablePred (· ∈ S)] (k : W → ι → ℤ) (x : X)
    (k0 : ∀ w i, i ∉ S → k w i = 0)
    (K : Set (ι → X)) (hc : IsClosed K)
    (hd : ∀ u ∈ closure (range fun n : ℕ => (post T)^[n+1] id),
      u x = x → (∀ y, u (u y) = u y) → ∀ v ∈ K, mapAt S (fun _ => u) v ∈ K)
    (hf : ∀ w, MapsTo (skew T (k w)) K K)
    (hmeet : (K ∩ closure (range fun w => skew T (k w) (fun _ => x))).Nonempty) :
    (fun _ => x) ∈ K := by
  obtain ⟨L, hL, hLE, ⟨u₀, hu₀, hux₀⟩, hp, hid⟩ := maps_family T hm x
  have compL (g) (hg : g ∈ L) (f) (hf : f ∈ L) : (fun y => g (f y)) ∈ L := by
    have hh : Continuous (fun p : X → X => fun y => p (f y)) :=
      continuous_pi fun y => continuous_apply (f y)
    refine closure_minimal (t := (fun p : X → X => fun y => p (f y)) ⁻¹' L)
      ?_ (hL.preimage hh) (hLE hg)
    rintro _ ⟨n, rfl⟩
    change (fun y => (post T)^[n+1] id (f y)) ∈ L
    convert hp ((n+1 : ℕ) : ℤ) f hf using 1
    funext y
    rw [post_iterate, FiberRecurrence.zpow_iterate, id_eq]
  have hU : ∃ u ∈ L, u x = x ∧ ∀ y, u (u y) = u y := by
    let : Semigroup (X → X) :=
      { mul := fun f g => f ∘ g
        mul_assoc := fun _ _ _ => rfl }
    have hcont : ∀ f : X → X, Continuous (· * f) :=
      fun f => continuous_pi fun y => continuous_apply (f y)
    let A := {e ∈ L | e x = x}
    have hA : IsClosed A := hL.inter (isClosed_eq (continuous_apply _) continuous_const)
    obtain ⟨e, he, hi⟩ := exists_idempotent_in_compact_subsemigroup hcont A
      ⟨u₀, hu₀, hux₀⟩ hA.isCompact (by
        intro e he f hff
        exact ⟨compL _ he.1 _ hff.1, show e (f x) = x by rw [hff.2, he.2]⟩)
    exact ⟨e, he.1, he.2, fun y => congrFun hi y⟩
  obtain ⟨u, hu, hux, hu'⟩ := hU
  have hpres := hd u (hLE hu) hux hu'
  let E := ι → X → X
  let act : E → (ι → X) → (ι → X) := mapAt S
  have hact : ∀ v, Continuous (fun e => act e v) := mapAt_cont S
  let C : Set E := {e | (∀ i, e i ∈ L) ∧ ∀ v ∈ K, act e v ∈ K}
  have hC : IsClosed C :=
    (forall_closed (fun i => hL.preimage (continuous_apply i))).inter
      (forall_closed fun v => forall_closed fun _ => hc.preimage (hact v))
  let ev : E → (ι → X) := fun e => act e (fun _ => x)
  have hcEv : Continuous ev := hact (fun _ => x)
  have hmem : ∀ w, skew T (k w) (fun _ => x) ∈ ev '' C := by
    intro w
    let e := fun i y => (T ^ k w i) (u y)
    have he (v : ι → X) : act e v = skew T (k w) (mapAt S (fun _ => u) v) := by
      funext i
      change (if i ∈ S then e i (v i) else v i) =
        (T ^ k w i) (if i ∈ S then u (v i) else v i)
      split
      · rfl
      · rw [k0 w i ‹_›]
        rfl
    refine ⟨e, ⟨fun i => hp _ _ hu, fun v hv => (he v).symm ▸ hf w (hpres v hv)⟩, ?_⟩
    unfold ev
    rw [he]
    congr 1
    funext i
    simp [mapAt, hux]
  let J := C ∩ ev ⁻¹' K
  have hJ : J.Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hmeet
    have hh : z ∈ ev '' C := closure_minimal (by
      rintro _ ⟨w, rfl⟩
      exact hmem w) (hC.isCompact.image hcEv).isClosed hz'
    obtain ⟨e, he, rfl⟩ := hh
    exact ⟨e, he, hz⟩
  let : Semigroup E :=
    { mul := fun e f i y => e i (f i y)
      mul_assoc := fun _ _ _ => rfl }
  have hcont : ∀ f : E, Continuous (· * f) := fun f =>
    continuous_pi fun i => continuous_pi fun y =>
      (continuous_apply (f i y)).comp (continuous_apply i)
  have hmul : ∀ e ∈ J, ∀ f ∈ J, e * f ∈ J := by
    intro e he f hff
    have hact' (v) : act (e*f) v = act e (act f v) := by
      funext i
      simp only [act, mapAt]
      split <;> rfl
    refine ⟨⟨fun i => compL _ (he.1.1 i) _ (hff.1.1 i), ?_⟩, ?_⟩
    · intro v hv
      rw [hact']
      exact he.1.2 _ (hff.1.2 v hv)
    · change act (e*f) _ ∈ K
      rw [hact']
      exact he.1.2 _ hff.2
  obtain ⟨e, he, hi⟩ := exists_idempotent_in_compact_subsemigroup hcont J hJ
    (hC.inter (hc.preimage hcEv)).isCompact hmul
  have hdiag : mapAt S (fun _ => u) (ev e) = (fun _ => x) := by
    funext i
    simp only [mapAt, ev, act]
    split
    · exact (hid _ (he.1.1 i) (fun y => congrFun (congrFun hi i) y) _ hu x).trans hux
    · rfl
  exact hdiag ▸ hpres _ he.2

abbrev Cube (ι X : Type) := Finset ι → X

def face (T : X ≃ₜ X) (w : ι → ℤ) : Cube ι X ≃ₜ Cube ι X :=
  skew T (fun s => ∑ i ∈ s, w i)

def diag (T : X ≃ₜ X) (n : ℤ) : Cube ι X ≃ₜ Cube ι X :=
  skew T (fun _ => n)

def P (T : X ≃ₜ X) (ι : Type) (x : X) : Set (Cube ι X) :=
  closure (range fun w => face T w (fun _ => x))

def Q (T : X ≃ₜ X) (ι : Type) : Set (Cube ι X) :=
  closure {z | ∃ w : ι → ℤ, ∃ x : X, z = face T w (fun _ => x)}

omit [CompactSpace X] [T2Space X] in
theorem shift_add (T : X ≃ₜ X) (w v : ι → ℤ) (a : Cube ι X) :
    face T w (face T v a) = face T (w+v) a := by
  funext s
  change (T ^ (∑ i ∈ s, w i)) ((T ^ (∑ i ∈ s, v i)) (a s)) = (T ^ (∑ i ∈ s, (w+v) i)) (a s)
  simp only [zpow_zpow_apply, Pi.add_apply, Finset.sum_add_distrib]

omit [CompactSpace X] [T2Space X] in
theorem diag_comm (T : X ≃ₜ X) (w : ι → ℤ) (n : ℤ) (a : Cube ι X) :
    diag T n (face T w a) = face T w (diag T n a) := by
  funext s
  change (T ^ n) ((T ^ (∑ i ∈ s, w i)) (a s)) = (T ^ (∑ i ∈ s, w i)) ((T ^ n) (a s))
  rw [zpow_zpow_apply, zpow_zpow_apply, add_comm]

omit [CompactSpace X] [T2Space X] in
theorem face_preserves (T : X ≃ₜ X) (w : ι → ℤ) (x : X) :
    MapsTo (face T w) (P T ι x) (P T ι x) := by
  apply MapsTo.closure _ (face T w).continuous
  rintro _ ⟨v, rfl⟩
  exact ⟨w+v, (shift_add T w v _).symm⟩

omit [CompactSpace X] [T2Space X] in
theorem face_Q (T : X ≃ₜ X) (w : ι → ℤ) :
    MapsTo (face T w) (Q T ι) (Q T ι) := by
  apply MapsTo.closure _ (face T w).continuous
  rintro _ ⟨v, x, rfl⟩
  exact ⟨w+v, x, shift_add T w v _⟩

omit [CompactSpace X] [T2Space X] in
theorem diag_Q (T : X ≃ₜ X) (n : ℤ) :
    MapsTo (diag T n) (Q T ι) (Q T ι) := by
  apply MapsTo.closure _ (diag T n).continuous
  rintro _ ⟨v, x, rfl⟩
  exact ⟨v, (T ^ n) x, diag_comm T v n _⟩

omit [CompactSpace X] [T2Space X] in
theorem face_zero (T : X ≃ₜ X) (v : Cube ι X) : face T 0 v = v := by
  funext s
  change (T ^ (∑ i ∈ s, (0 : ι → ℤ) i)) (v s) = _
  simp

omit [CompactSpace X] [T2Space X] in
theorem constant_P (T : X ≃ₜ X) (x : X) : (fun _ => x) ∈ P T ι x :=
  subset_closure ⟨0, face_zero _ _⟩

omit [CompactSpace X] [T2Space X] in
theorem constant_Q (T : X ≃ₜ X) (x : X) : (fun _ => x) ∈ Q T ι :=
  subset_closure ⟨0, x, (face_zero _ _).symm⟩

set_option maxHeartbeats 600000 in
theorem face_minimal [Fintype ι] (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (x : X) (K : Set (Cube ι X)) (hc : IsClosed K)
    (hf : ∀ w : ι → ℤ, MapsTo (face T w) K K) (hmeet : (K ∩ P T ι x).Nonempty) :
    (fun _ => x) ∈ K := by
  classical
  refine recover T hm {s : Finset ι | s.Nonempty} (fun (w : ι → ℤ) s => ∑ i ∈ s, w i) x ?_
    K hc ?_ hf hmeet
  · intro w i hi
    change ¬ i.Nonempty at hi
    simp [Finset.not_nonempty_iff_eq_empty.mp hi]
  intro u hu _ hdup v hv
  let applyAt (b : Finset ι) : Cube ι X :=
    fun s => if ∃ i ∈ b, i ∈ s then u (v s) else v s
  have ha : ∀ b, applyAt b ∈ K := by
    intro b
    induction b using Finset.induction_on with
    | empty => simpa [applyAt] using hv
    | @insert a b _ ih =>
      let g := fun f : X → X => fun s : Finset ι =>
        if a ∈ s then f (applyAt b s) else applyAt b s
      have hg : Continuous g := by
        apply continuous_pi
        intro s
        by_cases hs : a ∈ s
        · simpa [g, hs] using (show Continuous (fun p : X → X => p (applyAt b s)) from continuous_apply _)
        · simp only [g, hs, ↓reduceIte]
          exact continuous_const
      have hgu : g u ∈ K := by
        refine closure_minimal (t := g ⁻¹' K) ?_ (hc.preimage hg) hu
        rintro _ ⟨n, rfl⟩
        change g _ ∈ K
        have he : g ((post T)^[n+1] id) =
            face T (fun i => if a = i then ((n+1 : ℕ) : ℤ) else 0) (applyAt b) := by
          funext s
          change (if a ∈ s then _ else _) =
            (T ^ (∑ i ∈ s, if a = i then ((n+1 : ℕ) : ℤ) else 0)) (applyAt b s)
          by_cases hs : a ∈ s <;>
            simp only [hs, Finset.sum_ite_eq, ↓reduceIte, post_iterate,
              FiberRecurrence.zpow_iterate, id_eq, zpow_zero, Homeomorph.one_apply]
        rw [he]
        exact hf _ ih
      have he : g u = applyAt (insert a b) := by
        funext s
        by_cases hs : a ∈ s
        · by_cases h : ∃ i ∈ b, i ∈ s <;> simp [g, applyAt, hs, h, hdup]
        · simp [g, applyAt, hs]
      exact he ▸ hgu
  have he : applyAt Finset.univ = mapAt {s : Finset ι | s.Nonempty} (fun _ => u) v := by
    funext s
    simp [applyAt, mapAt, Finset.Nonempty]
    split <;> simp_all only [↓reduceIte]
  exact he ▸ ha _

theorem cube_minimal (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (K : Set (Cube ι X)) (hc : IsClosed K)
    (hf : ∀ w : ι → ℤ, MapsTo (face T w) K K)
    (hd : ∀ n : ℤ, MapsTo (diag T n) K K)
    (hkn : K.Nonempty) (hk : K ⊆ Q T ι) : Q T ι ⊆ K := by
  obtain ⟨z, hz⟩ := hkn
  let x := z ∅
  let k := fun (a : (ι → ℤ) × ℤ) (s : Finset ι) => (∑ i ∈ s, a.1 i) + a.2
  have he (a : (ι → ℤ) × ℤ) (v : Cube ι X) :
      skew T (k a) v = face T a.1 (diag T a.2 v) := by
    funext s
    exact (zpow_zpow_apply T _ _ _).symm
  have hD (y : X) (B : Set (Cube ι X)) (hb : IsClosed B)
      (hbx : ∀ n : ℕ, (fun _ => T^[n] x) ∈ B) : (fun _ => y) ∈ B :=
    minimal_image_subset hm (fun a => fun _ => a) (continuous_pi fun _ => continuous_id)
      _ hb x hbx y
  have hmeet : z ∈ closure (range fun w => skew T (k w) (fun _ => x)) := by
    refine closure_minimal ?_ isClosed_closure (hk hz)
    rintro _ ⟨w, y, rfl⟩
    refine hD y ((face T w) ⁻¹' _) (isClosed_closure.preimage (face T w).continuous) ?_
    intro n
    change face T w (fun _ => T^[n] x) ∈ closure (range fun w => skew T (k w) (fun _ => x))
    refine subset_closure ⟨(w,n), ?_⟩
    refine (he (w,n) _).trans ?_
    exact congrArg (face T w) (funext fun _ => FiberRecurrence.zpow_iterate T n x)
  have hx : (fun _ => x) ∈ K := by
    refine recover T hm univ k x (by simp) K hc ?_ ?_ ⟨z,hz,hmeet⟩
    · intro u hu _ _ v hv
      have h' : Continuous (fun f : X → X => fun i => f (v i)) :=
        continuous_pi fun i => continuous_apply (v i)
      change mapAt univ (fun _ => u) v ∈ K
      rw [show mapAt univ (fun _ => u) v = (fun i => u (v i)) by
        funext i; simp [mapAt]]
      refine closure_minimal (t := (fun f : X → X => fun i => f (v i)) ⁻¹' K)
        ?_ (hc.preimage h') hu
      rintro _ ⟨n, rfl⟩
      change (fun i => (post T)^[n+1] id (v i)) ∈ K
      convert hd ((n+1 : ℕ) : ℤ) hv using 1
      funext i
      exact (post_iterate T _ _ _).trans (FiberRecurrence.zpow_iterate T _ _).symm
    · intro w v hv
      rw [he]
      exact hf _ (hd _ hv)
  apply closure_minimal _ hc
  rintro _ ⟨w, y, rfl⟩
  apply hf
  refine hD y K hc ?_
  intro n
  convert hd n hx using 1
  exact funext fun _ => (FiberRecurrence.zpow_iterate T n x).symm

end NilBohr.Face
end

/-! ## FaceLayers -/

/-!
# The unique minimal subset of a cube fiber

The two layers indexed by absence and presence of the first generator
carry the lower face action and the full cube action respectively. We
apply the compact semigroup lemma to a closed invariant set after the
lower layer has been made constant by induction.
-/

section

namespace NilBohr.Face

open Function Set FiberRecurrence

variable {n : ℕ} {X : Type}

abbrev V (n : ℕ) (X : Type) := Cube (Fin n) X

def lo (v : V (n+1) X) : V n X := fun s => v (s.map (Fin.succEmb n))

def hi (v : V (n+1) X) : V n X := fun s => v (insert 0 (s.map (Fin.succEmb n)))

def layers (v : V (n+1) X) := (lo v, hi v)

theorem layers_injective : Injective (layers (n := n) (X := X)) := by
  intro v w h
  obtain ⟨hl, hh⟩ := Prod.mk.inj h
  funext s
  let b := Finset.univ.filter (fun i : Fin n => i.succ ∈ s)
  by_cases hs : 0 ∈ s
  · have ht : s = insert 0 (b.map (Fin.succEmb n)) := by
      ext i
      cases i using Fin.cases <;> simp [b, hs]
    rw [ht]
    exact congrFun hh b
  · have ht : s = b.map (Fin.succEmb n) := by
      ext i
      cases i using Fin.cases <;> simp [b, hs]
    rw [ht]
    exact congrFun hl b

variable [TopologicalSpace X]

theorem layers_cont : Continuous (layers (n := n) (X := X)) :=
  (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)

theorem lo_face (T : X ≃ₜ X) (v : V (n+1) X) (w : Fin (n+1) → ℤ) :
    lo (face T w v) = face T (fun i => w i.succ) (lo v) := by
  funext s
  change (T ^ (∑ i ∈ s.map (Fin.succEmb n), w i)) (lo v s) =
    (T ^ (∑ i ∈ s, w i.succ)) (lo v s)
  rw [Finset.sum_map]
  rfl

theorem hi_face (T : X ≃ₜ X) (v : V (n+1) X) (w : Fin (n+1) → ℤ) :
    hi (face T w v) = diag T (w 0) (face T (fun i => w i.succ) (hi v)) := by
  funext s
  change (T ^ (∑ i ∈ insert 0 (s.map (Fin.succEmb n)), w i)) (hi v s) =
    (T ^ w 0) ((T ^ (∑ i ∈ s, w i.succ)) (hi v s))
  rw [Finset.sum_insert (by simp), Finset.sum_map, zpow_zpow_apply]
  rfl

def paired (T : X ≃ₜ X) (n : ℕ) : Set (Maps (V n X)) :=
  {p | ∃ w : Fin n → ℤ, ∃ a : ℤ, p.1 = face T w ∧ p.2 = diag T a ∘ face T w}

theorem paired_maps (T : X ≃ₜ X) (K : Set (V (n+1) X))
    (hf : ∀ w, MapsTo (face T w) K K)
    (p) (hp : p ∈ paired T n) (v w) (hv : (v,w) ∈ layers '' K) :
    (p.1 v, p.2 w) ∈ layers '' K := by
  obtain ⟨u,hu,he⟩ := hv
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨q,a,hp₁,hp₂⟩ := hp
  refine ⟨_, hf (Fin.cons a q) hu, ?_⟩
  simp [layers, lo_face, hi_face, hp₁, hp₂]

theorem paired_mul (T : X ≃ₜ X) (p) (hp : p ∈ paired T n) (q) (hq : q ∈ paired T n) :
    mul p q ∈ paired T n := by
  obtain ⟨v,a,hp₁,hp₂⟩ := hp
  obtain ⟨w,b,hq₁,hq₂⟩ := hq
  refine ⟨v+w,a+b,?_,?_⟩
  · funext z
    simp [mul, hp₁, hq₁, shift_add]
  · funext z
    simp only [mul, hp₂, hq₂, comp_apply]
    rw [← diag_comm, shift_add]
    exact funext fun _ => zpow_zpow_apply T a b _

theorem paired_diag (T : X ≃ₜ X) (a : ℤ) : (id, ⇑(diag T a)) ∈ paired T n := by
  refine ⟨0,a,funext fun z => (face_zero T z).symm,?_⟩
  funext z
  simp [face_zero]

theorem lower_Q (T : X ≃ₜ X) : MapsTo lo (Q T (Fin (n+1))) (Q T (Fin n)) := by
  apply MapsTo.closure _ (continuous_fst.comp layers_cont)
  rintro _ ⟨w,x,rfl⟩
  exact ⟨_,x,lo_face T _ _⟩

theorem layers_Q (T : X ≃ₜ X) (v : V (n+1) X) (hv : v ∈ Q T (Fin (n+1))) :
    layers v ∈ closure {z : V n X × V n X | z.1 ∈ Q T (Fin n) ∧
      ∃ m : ℤ, z.2 = diag T m z.1} := by
  refine MapsTo.closure ?_ layers_cont hv
  rintro _ ⟨w,x,rfl⟩
  change lo (face T w (fun _ => x)) ∈ Q T (Fin n) ∧ ∃ m : ℤ,
    hi (face T w (fun _ => x)) = diag T m (lo (face T w (fun _ => x)))
  rw [lo_face, hi_face]
  exact ⟨face_Q T _ (constant_Q T x), _, rfl⟩

variable [CompactSpace X] [T2Space X]

theorem layers_meet (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (x : X) (K : Set (V (n+1) X)) (hc : IsClosed K)
    (hf : ∀ w, MapsTo (face T w) K K)
    (v : V (n+1) X) (hv : v ∈ K) (hvQ : v ∈ Q T (Fin (n+1)))
    (hl : lo v = fun _ => x) : (K ∩ P T (Fin (n+1)) x).Nonempty := by
  have hglue := glue (paired T n) ⟨_, paired_diag T 0⟩
    (by
      rintro p ⟨w, a, h₁, h₂⟩
      rw [h₁,h₂]
      exact ⟨(face T w).continuous, (diag T a).continuous.comp (face T w).continuous⟩)
    (paired_mul T) (fun a => diag T a) (paired_diag T)
    (fun _ => x) (Q T (Fin n)) (by
      intro A hA hcA hAQ hstable
      refine cube_minimal T hm A hcA ?_ ?_ hA hAQ
      · intro w
        have he : (diag T 0 : V n X → V n X) = id := rfl
        exact hstable (face T w, face T w) ⟨w,0,rfl,by rw [he]; rfl⟩
      · intro m
        exact hstable _ (paired_diag T m))
    (by
      rintro p ⟨w, a, _, h₂⟩
      rw [h₂]
      exact diag_Q T a (face_Q T w (constant_Q T x)))
    isClosed_closure (layers '' P T (Fin (n+1)) x) (layers '' K)
    (isClosed_closure.isCompact.image layers_cont).isClosed
    (hc.isCompact.image layers_cont).isClosed
    (paired_maps T _ (fun w => face_preserves T w x)) (paired_maps T _ hf)
    ⟨_, constant_P T x, rfl⟩ (hi v)
    ⟨v,hv,Prod.ext hl rfl⟩ (by rw [← hl]; exact layers_Q T v hvQ)
  obtain ⟨_, ⟨u,hu,rfl⟩, w, hw, he⟩ := hglue
  exact ⟨u, layers_injective he ▸ hw, hu⟩

/-- Shao–Ye Proposition 5.2, in the form that every closed face-invariant
family of genuine cubes contains the constant cube based at the empty
coordinate of each of its elements. -/
theorem recover_constant (T : X ≃ₜ X) (hm : ForwardMinimal T) (x : X)
    (K : Set (V n X)) (hc : IsClosed K)
    (hf : ∀ w, MapsTo (face T w) K K)
    (hQ : K ⊆ Q T (Fin n)) (v : V n X) (hv : v ∈ K) (hx : v ∅ = x) :
    (fun _ => x) ∈ K := by
  induction n with
  | zero =>
    have he : v = fun _ => x := by
      funext s
      rw [show s = ∅ from Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i]
      exact hx
    exact he ▸ hv
  | succ n ih =>
    have hl : (fun _ => x) ∈ lo '' K := by
      refine ih _ (hc.isCompact.image (continuous_fst.comp layers_cont)).isClosed ?_
        ?_ (lo v) ⟨_, hv, rfl⟩ ?_
      · rintro w _ ⟨u, hu, rfl⟩
        refine ⟨_,hf (Fin.cons 0 w) hu,?_⟩
        simp [lo_face]
      · rintro _ ⟨u,hu,rfl⟩
        exact lower_Q T (hQ hu)
      · simpa [lo] using hx
    obtain ⟨w,hw,hl⟩ := hl
    exact face_minimal T hm x K hc hf (layers_meet T hm x K hc hf w hw (hQ hw) hl)

theorem corner (T : X ≃ₜ X) (hm : ForwardMinimal T) (x y : X)
    (v : V n X) (hv : v ∈ Q T (Fin n)) (hx : v ∅ = x)
    (hy : ∀ s : Finset (Fin n), s.Nonempty → v s = y) : v ∈ P T (Fin n) x := by
  let K := closure (range fun w => face T w v)
  have hK : ∀ w, MapsTo (face T w) K K := by
    intro w
    apply MapsTo.closure _ (face T w).continuous
    rintro _ ⟨u,rfl⟩
    exact ⟨w+u,(shift_add T w u _).symm⟩
  have hQ : K ⊆ Q T (Fin n) := by
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨w,rfl⟩
    exact face_Q T w hv
  have hk : (fun _ => x) ∈ K := recover_constant T hm x K isClosed_closure hK hQ v
    (subset_closure ⟨0,face_zero T v⟩) hx
  let f := fun u : V n X => fun s : Finset (Fin n) => if s = ∅ then x else u s
  have hf : Continuous f := by
    apply continuous_pi
    intro s
    by_cases hs : s = ∅
    · simp only [f, hs, ↓reduceIte]
      exact continuous_const
    · simp only [f, hs, ↓reduceIte]
      exact continuous_apply _
  have hf' (w : Fin n → ℤ) (u : V n X) : f (face T w u) = face T w (f u) := by
    funext s
    change (if s = ∅ then x else (T ^ (∑ i ∈ s, w i)) (u s)) =
      (T ^ (∑ i ∈ s, w i)) (if s = ∅ then x else u s)
    split
    · subst s
      simp
    · rfl
  have he : f (fun _ => y) = v := by
    funext s
    by_cases hs : s = ∅
    · simp [f, hs, hx]
    · simp [f, hs, hy s (Finset.nonempty_iff_ne_empty.mpr hs)]
  have hx' : (fun _ => x) ∈ f '' P T (Fin n) y := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image hf).isClosed hk
    rintro _ ⟨w,rfl⟩
    refine ⟨_,face_preserves T w y (constant_P T y),?_⟩
    rw [hf', he]
  obtain ⟨z,hz,hz'⟩ := hx'
  have hh : (fun _ => y) ∈ f ⁻¹' P T (Fin n) x := by
    refine face_minimal T hm y _ (isClosed_closure.preimage hf) ?_
      ⟨z,show f z ∈ P T (Fin n) x from hz'.symm ▸ constant_P T x,hz⟩
    intro w u hu
    change f (face T w u) ∈ P T (Fin n) x
    rw [hf']
    exact face_preserves T w x hu
  change f (fun _ => y) ∈ P T (Fin n) x at hh
  rwa [he] at hh

end NilBohr.Face
end

/-! ## RegionalPairs -/

/-!
# From higher regional proximality to positive finite sums

The regional proximality condition is first written with simultaneous
limits. The two base points vary, the same face parameters act on both,
and every nonempty vertex has the same limit in the two cubes. In a
compact metric space this is the usual arbitrarily-small-distance test.
-/

section

namespace NilBohr

open Function Set FiberRecurrence Face

variable {X : Type} [TopologicalSpace X]

/-- For every dimension perturb the two initial points and use the same
face times until their corresponding nonempty vertices coalesce in the
limit. The base points tend to x and y, respectively. -/
def RegionallyProximalAllOrders (T : X ≃ₜ X) (x y : X) : Prop :=
  ∀ n : ℕ, ∃ a b : V n X, a ∅ = x ∧ b ∅ = y ∧
    (∀ s : Finset (Fin n), s.Nonempty → a s = b s) ∧
    (a,b) ∈ closure {z : V n X × V n X | ∃ u v : X, ∃ w : Fin n → ℤ,
      z = (face T w (fun _ => u), face T w (fun _ => v))}

namespace Face

variable {n : ℕ} [CompactSpace X] [T2Space X]

/-- The two simultaneously approximated cubes are the lower and upper
layers of one dynamical cube. -/
theorem paired_cubes (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (a b : V n X)
    (hab : (a,b) ∈ closure {z : V n X × V n X | ∃ u v : X, ∃ w : Fin n → ℤ,
      z = (face T w (fun _ => u), face T w (fun _ => v))}) :
    (a,b) ∈ layers '' Q T (Fin (n+1)) := by
  refine closure_minimal ?_ (isClosed_closure.isCompact.image layers_cont).isClosed hab
  rintro _ ⟨u,v,w,rfl⟩
  let f := fun y => (face T w (fun _ => u), face T w (fun _ => y))
  have hf : Continuous f :=
    continuous_const.prodMk ((face T w).continuous.comp (continuous_pi fun _ => continuous_id))
  refine minimal_image_subset hm f hf (layers '' Q T (Fin (n+1)))
    (isClosed_closure.isCompact.image layers_cont).isClosed u ?_ v
  intro m
  refine ⟨_,face_Q T (Fin.cons (m : ℤ) w) (constant_Q T u),?_⟩
  apply Prod.ext
  · simp only [layers, f, lo_face, Fin.cons_succ]
    rfl
  · simp only [layers, f]
    rw [hi_face, diag_comm]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact congrArg (face T w) (funext fun _ => FiberRecurrence.zpow_iterate T m u)

/-- A cube with matching nonempty vertices on both layers can be moved
to one with every nonempty vertex equal to the upper base point. -/
theorem coalesce (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (z : V (n+1) X) (hz : z ∈ Q T (Fin (n+1)))
    (x y : X) (hx : lo z ∅ = x) (hy : hi z ∅ = y)
    (he : ∀ s : Finset (Fin n), s.Nonempty → lo z s = hi z s) :
    ∃ v ∈ Q T (Fin (n+1)), v ∅ = x ∧
      ∀ s : Finset (Fin (n+1)), s.Nonempty → v s = y := by
  let K : Set (V (n+1) X) := {v | v ∈ Q T (Fin (n+1)) ∧ lo v ∅ = x ∧
    ∀ s : Finset (Fin n), s.Nonempty → lo v s = hi v s}
  have hK : IsClosed K := isClosed_closure.inter
    ((isClosed_eq ((continuous_apply _).comp (continuous_fst.comp layers_cont))
      continuous_const).inter (forall_closed fun s => forall_closed fun _ =>
        isClosed_eq ((continuous_apply s).comp (continuous_fst.comp layers_cont))
          ((continuous_apply s).comp (continuous_snd.comp layers_cont))))
  have hL : hi '' K ⊆ Q T (Fin n) := by
    rintro _ ⟨v, hv, rfl⟩
    refine MapsTo.closure ?_ (continuous_snd.comp layers_cont) hv.1
    rintro _ ⟨w,u,rfl⟩
    change hi (face T w (fun _ => u)) ∈ {z | ∃ w : Fin n → ℤ, ∃ x : X, z = face T w (fun _ => x)}
    rw [hi_face, diag_comm]
    exact ⟨_, (T ^ w 0) u, rfl⟩
  have hI : ∀ w, MapsTo (face T w) (hi '' K) (hi '' K) := by
    rintro w _ ⟨v, hv, rfl⟩
    let w' : Fin (n+1) → ℤ := Fin.cons 0 w
    have hl : lo (face T w' v) = face T w (lo v) := by simp [lo_face, w']
    have hh : hi (face T w' v) = face T w (hi v) := by
      simp only [hi_face, w', Fin.cons_zero, Fin.cons_succ]
      rfl
    refine ⟨_, ⟨face_Q T _ hv.1, ?_, ?_⟩, hh⟩
    · rw [hl]
      change (T ^ (∑ i ∈ (∅ : Finset (Fin n)), w i)) (lo v ∅) = x
      simp [hv.2.1]
    · intro s hs
      rw [hl,hh]
      exact congrArg (T ^ (∑ i ∈ s, w i)) (hv.2.2 s hs)
  obtain ⟨v,hv,hh⟩ := recover_constant T hm y (hi '' K)
    (hK.isCompact.image (continuous_snd.comp layers_cont)).isClosed hI hL
    (hi z) ⟨z,⟨hz,hx,he⟩,rfl⟩ hy
  refine ⟨v, hv.1, by simpa [lo] using hv.2.1, ?_⟩
  intro s hs
  let b := Finset.univ.filter (fun i : Fin n => i.succ ∈ s)
  by_cases h0 : 0 ∈ s
  · have ht : s = insert 0 (b.map (Fin.succEmb n)) := by
      ext i
      cases i using Fin.cases <;> simp [b, h0]
    rw [ht]
    exact congrFun hh b
  · have ht : s = b.map (Fin.succEmb n) := by
      ext i
      cases i using Fin.cases <;> simp [b, h0]
    have hb : b.Nonempty := by
      rw [ht] at hs
      exact Finset.map_nonempty.mp hs
    rw [ht]
    exact (hv.2.2 _ hb).trans (congrFun hh b)

end Face

theorem RegionallyProximalAllOrders.facePair [CompactSpace X] [T2Space X]
    {T : X ≃ₜ X} {x y : X} (h : RegionallyProximalAllOrders T x y)
    (hm : ForwardMinimal T) : FacePair T x y := by
  intro m
  cases m with
  | zero =>
    refine subset_closure ⟨0, ?_⟩
    funext s
    obtain ⟨i, _⟩ := s.prop
    exact Fin.elim0 i
  | succ n =>
    obtain ⟨a,b,hx,hy,he,hab⟩ := h n
    obtain ⟨z,hz,heq⟩ := paired_cubes T hm a b hab
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
    obtain ⟨v,hv,hv₀,hv'⟩ := coalesce T hm z hz x y hx hy he
    let f := fun u : V (n+1) X => fun s : {s : Finset (Fin (n+1)) // s.Nonempty} => u s.val
    have hf : Continuous f := continuous_pi fun _ => continuous_apply _
    have hf' : f v = fun _ => y := funext fun s => hv' _ s.prop
    rw [← hf']
    exact MapsTo.closure (by rintro _ ⟨w,rfl⟩; exact ⟨w,rfl⟩) hf (corner T hm x y v hv hv₀ hv')

end NilBohr
end

/-! ## PaperMatrix -/

/-! # Direct formulations of Lemmas 3.1, 3.2 and 3.5 -/

section
noncomputable section

namespace NilBohr.PaperMatrix
open Polynomial Matrix WeightedMatrices PolynomialRounding LeadingCoefficientControl
open CanonicalRepresentative MatrixPolynomialOscillation ActualSizeColoring SizeFunction

variable {n : ℕ}

/-- Dilation is a multiplicative bijection on the unitriangular group.
The two matrix identities also specify its inverse. -/
theorem dilation_automorphism (a : Fin n → ℕ) (ha : Monotone a)
    (u : ℝ) (hu : u ≠ 0) :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, UnitUpper A → UnitUpper (dilate a u A)) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℝ, UnitUpper A → UnitUpper B →
       dilate a u (A * B) = dilate a u A * dilate a u B) ∧
    (∀ A, dilate a u⁻¹ (dilate a u A) = A) ∧
    ∀ A, dilate a u (dilate a u⁻¹ A) = A :=
  ⟨unitUpper_dilate a u, fun A B hA hB => dilate_mul a ha u A B hA.1 hB.1,
    dilate_inv a u hu, fun A => by rw [dilate_dilate, mul_inv_cancel₀ hu, dilate_one]⟩

def rep (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (t : ℝ) :=
  canonicalRep (evalMat A t) (fun _ _ => -(1 / 2 : ℝ)) (unitUpper_evalMat A hA t)

/-- Lemma 3.2 directly for the canonical representatives in one box. -/
theorem rounding_of_common_box (a : Fin n → ℕ) (ha : Monotone a) (D M : ℕ)
    (hD : ∀ i j, i < j → a j - a i ≤ D) (hM : D + 2 ≤ M)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (hdA : DegreeBound a A)
    (lo : Matrix (Fin n) (Fin n) ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hsmall : (2 : ℝ) ^ (D + 1) * ξ < 1)
    (hbox : ∀ i j, i < j → ∀ t : ℕ, t < M →
      rep A hA t i j ∈ Set.Icc (lo i j) (lo i j + ξ)) :
    ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
      IntegerValued C ∧ A * C = Q ∧
      (∀ t : ℕ, t < M → evalMat Q t = rep A hA t) ∧
      ∀ i j, IsIntegralReal (((a j - a i).factorial : ℝ) *
        (C i j).coeff (a j - a i)) := by
  let B (t : ℝ) := chosenCorrection (evalMat A t) (fun _ _ => -(1 / 2 : ℝ))
    (unitUpper_evalMat A hA t)
  have spec (t : ℝ) : UnitUpper (B t) ∧ IntegralMatrix (B t) := by
    have h := chosenCorrection_spec (evalMat A t) (fun _ _ => -(1 / 2 : ℝ))
      (unitUpper_evalMat A hA t)
    exact ⟨h.1,h.2.1⟩
  obtain ⟨C,Q,hC,hQ,hdC,hdQ,hi,hp,_,hr,hf⟩ := polynomial_rounding a ha A hA hdA M
    B (rep A hA) (fun t _ => (spec t).1) (fun t _ => (spec t).2) (fun _ _ => rfl)
    lo ξ (by intro i j hij; have := hD i j hij; omega) hbox
    (fun i j hij => lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (hD i j hij))) hξ) hsmall)
  exact ⟨C,Q,hC,hQ,hdC,hdQ,hi,hp,hr,hf⟩

/-- Lemma 3.5 with the actual size function on the normalized family. -/
theorem size_uniform_sampling (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ b ∈ normalizedPolynomialCurves (ι := OffDiagonal n) D ρ,
        ∀ T : ℝ, T₀ ≤ T → ∀ c : ℕ, c < r →
          ∃ j : ℕ, j ≤ Nat.floor T ∧
            Int.floor (size (coordinateMatrix (coefficientCurve D b ((j : ℝ) / T))) / h)
              % (r : ℤ) = c :=
  normalized_family_uniform_sampling D ρ _ continuous_coordinateSize
    (normalized_coordinateSize_varies D ρ hρ) r hr

end NilBohr.PaperMatrix
end
end

/-! ## V4 -/

/-! # The dynamical conclusions of arXiv 2610.16605v4

The geometric assumptions in these reductions are explicit. The general
structure result used below says that points agreeing in every nilfactor
are regionally proximal of all orders. The passage from regional
proximality to finite sums does not require a further hypothesis.
-/

section
namespace NilBohr.V4

open ProLimits NilSystems Alweiss TopologicalSpace TestFactor

/-- Theorem 4.1 from polynomial coordinates. -/
theorem theorem41 (h : CoordinateInput) : Theorem41 IsNil :=
  theorem41_of_coordinates h

/-- Proposition 4.2 from two geometric hypotheses. -/
theorem proposition42 (coord : CoordinateInput) (shift : PolyGroup.MinimalShiftInput) (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  PolyGroup.proposition_4_2_of_geometry coord shift S

/-- The separation implication of the structure theorem for higher
regional proximality. It is stated for ordinary, finite-step factors. -/
def StructureInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), ForwardMinimal T →
      ∀ x y, Same IsNil T x y → RegionallyProximalAllOrders T x y

/-- The structure implication suffices for the pair criterion. -/
theorem cubes_of_structure (h : StructureInput) : CubeSeparation IsNil := by
  intro X _ _ _ _ T hm x y he
  exact ((h X T hm x y he).facePair hm).finiteSumsTo hm

/-- Theorem 4.3 from the structure implication. -/
theorem theorem43 (hstr : StructureInput)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y)
    (hm : ForwardMinimal T) (h : MaximalProFactor IsNil T R π)
    (U : Set X) (ho : IsOpen U) (ℓ : ℕ) :
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) :=
  NilBohr.theorem43 (cubes_of_structure hstr).characteristic hm h U ho ℓ

/-- The joint arithmetic factor separates every pair separated by a nilfactor. -/
theorem arithmetic_cubes (coord : CoordinateInput) (cube : CubeSeparation IsNil) :
    CubeSeparation ArithmeticSystem := by
  intro X _ _ _ _ T hm x y hxy
  apply cube X T hm x y
  intro A
  have : Nonempty A.stage.X := ⟨A.p x⟩
  exact hxy {
    stage := A.stage
    belongs := theorem41 coord _ _ A.belongs (A.map.minimal hm)
    p := A.p
    map := A.map
  }

/-- Theorem 1.7(ii). -/
theorem theorem17ii (coord : CoordinateInput) (hstr : StructureInput)
    {S : Set ℕ} (hs : PiecewiseSyndetic S) (hr : NilBohrRecurrent S) :
    TwoLarge S :=
  piecewise_of_arithmetic_lifting (arithmetic_cubes coord (cubes_of_structure hstr)).lift hs hr

end NilBohr.V4
end

/-! ## SizeSequences -/

/-!
# Compact orbit closures of polynomial size sequences

A sequence consists of the size at every integer, positive or negative.
The coefficient reduction gives a compact family containing all its shifts,
and each member of this family returns along the arithmetic filter.
-/

section
noncomputable section

namespace NilBohr.SizeSequences

open Filter Polynomial WeightedMatrices PolynomialRounding SizeFunction
open PolynomialReduction TriangularReturns WeightedInverse BoundedStepRounding
open Arithmetic
open scoped Topology

variable {n : ℕ}

abbrev Seq := ℤ → ℝ

def shift : Seq ≃ₜ Seq where
  toFun u z := u (z + 1)
  invFun u z := u (z - 1)
  left_inv u := by ext z; simp
  right_inv u := by ext z; simp
  continuous_toFun := continuous_pi fun z => continuous_apply (z + 1)
  continuous_invFun := continuous_pi fun z => continuous_apply (z - 1)

theorem shift_iterate (u : Seq) (d : ℕ) (z : ℤ) :
    shift^[d] u z = u (z + d) := by
  induction d generalizing z with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    change shift^[d] u (z + 1) = _
    rw [ih]
    congr 1
    omega

def observe (A : PMat n) : Seq := fun z => size (evalMat A z)

/-- A polynomial sequence of size observations at arbitrary basepoint
converges to its initial value along the arithmetic filter. -/
theorem tendsto_size (A : PMat n) (hA : UnitUpper A) :
    Tendsto (fun d : ℕ => size (evalMat A d)) arithmeticFilter (𝓝 (size (evalMat A 0))) := by
  let B := evalMat A 0
  have hu : UnitUpper B := unitUpper_evalMat A hA _
  let I := inverseSeries B
  have hi : UnitUpper I := inverseSeries_unitUpper B hu
  let C : ℕ → Mat n := fun d => I * evalMat A d
  have hp : PolynomialEntries C :=
    (polynomialEntries_const _).mul (fun i j => ⟨A i j, fun _ => rfl⟩)
  have hc (d : ℕ) : UnitUpper (C d) := unitUpper_mul _ _ hi (unitUpper_evalMat A hA _)
  have h0 : C 0 = 1 := by
    simp only [C, Nat.cast_zero]
    exact inverseSeries_mul _ hu
  let q : Unitriangular n → ℝ := fun x => size (B * x.val)
  have hq : Continuous q := continuous_size_comp _
    (continuous_const.mul continuous_subtype_val) (fun x => unitUpper_mul _ _ hu x.property)
  have hl : ∀ (D : Mat n) (hD : UnitUpper D) (L : Lattice n),
      q ⟨D * L.val, unitUpper_mul _ _ hD L.property.1⟩ = q ⟨D, hD⟩ := by
    intro D hD L
    change size (B * (D * L.val)) = size (B * D)
    rw [← mul_assoc, size_mul_lattice]
  have h := tendsto_projection hp hc h0 q hq hl
  have he : B * I = 1 := mul_inverseSeries B hu
  simpa only [q, C, ← mul_assoc, he, one_mul, mul_one] using h

/-- Simultaneous convergence at every coordinate gives recurrence of the
whole sequence in the product topology. -/
theorem tendsto_observe (A : PMat n) (hA : UnitUpper A) :
    Tendsto (fun d : ℕ => shift^[d] (observe A)) arithmeticFilter (𝓝 (observe A)) := by
  apply tendsto_pi_nhds.mpr
  intro z
  simpa only [observe, shift_iterate, Int.cast_add, Int.cast_natCast, evalMat_affine, one_mul,
    add_zero] using tendsto_size _ (unitUpper_affine A hA (z : ℝ) 1)

/-- Independent coefficients for all strict upper entries. Neither the
diagonal nor the zero entries below it are stored. -/
abbrev Coeffs (n D : ℕ) := Fin n → Fin n → Fin (D + 1) → ℝ

def make {D : ℕ} (c : Coeffs n D) : PMat n :=
  fun i j => if i < j then coefficientPolynomial D (c i j) else (1 : PMat n) i j

theorem make_unitUpper {D : ℕ} (c : Coeffs n D) : UnitUpper (make c) := by
  constructor
  · intro i j hji
    simp [make, not_lt_of_ge hji.le, hji.ne']
  · intro i
    simp [make]

theorem continuous_observe_make (n D : ℕ) :
    Continuous (fun c : Coeffs n D => observe (make c)) := by
  apply continuous_pi
  intro z
  apply continuous_size_comp (fun c : Coeffs n D => evalMat (make c) z) _
    (fun c => unitUpper_evalMat _ (make_unitUpper c) _)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hij : i < j
  · simp only [evalMat, make, ite_eq_left hij, coefficientPolynomial_eval]
    apply continuous_finsetSum
    intro l _
    have hc : Continuous (fun c : Coeffs n D => c i) := continuous_apply i
    have hd : Continuous (fun c : Coeffs n D => c i j) := (continuous_apply j).comp hc
    have he : Continuous (fun c : Coeffs n D => c i j l) := (continuous_apply l).comp hd
    exact he.mul continuous_const
  · simp only [evalMat, make, ite_eq_right hij]
    exact continuous_const

def family (n D : ℕ) : Set Seq :=
  (fun c : Coeffs n D => observe (make c)) '' Set.Icc 0 1

theorem compact_family (n D : ℕ) : IsCompact (family n D) :=
  isCompact_Icc.image (continuous_observe_make n D)

theorem mem_family (a : Fin n → ℕ) (ha : Monotone a) (D : ℕ) (hD : ∀ j, a j ≤ D)
    (A : PMat n) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    observe A ∈ family n D := by
  classical
  obtain ⟨Q, hQ, hdQ, hbox, he⟩ := PolynomialReduction.normalize a ha A hA hdA
  let c : Coeffs n D := fun i j k => if i < j then (Q i j).coeff k else 0
  have hc (i j : Fin n) (k : Fin (D+1)) : c i j k ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases h : i < j
    · simpa only [c, ite_eq_left h] using hbox i j h k
    · simp [c, h]
  refine ⟨c, ⟨fun i j k => (hc i j k).1, fun i j k => (hc i j k).2⟩, ?_⟩
  have hmake : make c = Q := by
    apply Matrix.ext
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · have hdeg : (Q i j).natDegree < D + 1 :=
        Nat.lt_succ_of_le ((hdQ i j).trans ((Nat.sub_le _ _).trans (hD j)))
      have hcoe : c i j = Polynomial.toFn (D+1) (Q i j) := by
        funext k
        exact ite_eq_left h
      rw [make, ite_eq_left h, hcoe]
      exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg
    · simp [make, hQ.2 i]
    · simp [make, not_lt_of_ge h.le, hQ.1 i j h, h.ne']
  change observe (make c) = observe A
  rw [hmake]
  exact funext fun z => (he z).symm

/-- Each point of the orbit closure has another polynomial realization.
In particular, it has arbitrarily precise arithmetic return neighborhoods. -/
theorem orbit_closure (a : Fin n → ℕ) (ha : Monotone a) (A : PMat n)
    (hA : UnitUpper A) (hdA : DegreeBound a A) :
    let K := closure (Set.range fun d : ℕ => shift^[d] (observe A))
    IsCompact K ∧ ∀ x ∈ K, Tendsto (fun d : ℕ => shift^[d] x) arithmeticFilter (𝓝 x) := by
  let D := Finset.univ.sup a
  have hD (i : Fin n) : a i ≤ D := Finset.le_sup (f := a) (Finset.mem_univ i)
  have hsub : Set.range (fun d : ℕ => shift^[d] (observe A)) ⊆ family n D := by
    rintro _ ⟨d, rfl⟩
    have he : shift^[d] (observe A) = observe (affine A d 1) := by
      funext z
      simp only [shift_iterate, observe, evalMat_affine, Int.cast_add, Int.cast_natCast, one_mul,
        add_comm (z : ℝ)]
    change shift^[d] (observe A) ∈ family n D
    rw [he]
    exact mem_family a ha D hD _ (unitUpper_affine _ hA _ _) (degreeBound_affine a _ hdA _ _)
  have hc := closure_minimal hsub (compact_family n D).isClosed
  refine ⟨(compact_family n D).of_isClosed_subset isClosed_closure hc, ?_⟩
  intro x hx
  obtain ⟨c, _, rfl⟩ := hc hx
  exact tendsto_observe _ (make_unitUpper c)

end NilBohr.SizeSequences
end
end

/-! ## ArithmeticOrbits -/

/-!
# A concrete minimal arithmetic model of weighted dilations

The coloring theorem and the finite-sums form of van der Waerden's theorem
imply that every arithmetic neighborhood is syndetic. This supplies
minimality of the orbit closures constructed in `SizeSequences`. The two
reverse implications can therefore be proved for `ArithmeticSystem`
without assuming any structural results about nilsystems.
-/

section
noncomputable section

namespace NilBohr

open Filter Set Function TopologicalSpace Arithmetic
open scoped Topology

/-- A thick set of common differences works for every binary coloring. -/
theorem Thick.twoLarge {S : Set ℕ} (h : Thick S) : TwoLarge S := by
  intro k _ c
  obtain ⟨b,hb⟩ := SyndeticReturns.syndetic_colored_steps (fun n => c (n+1)) k
  obtain ⟨a,ha,hs⟩ := h b
  obtain ⟨j,hj,hd,x,hx⟩ := hb a ha
  refine ⟨x + 1, a + j, Nat.succ_pos _, hd, hs _ hj, ?_⟩
  intro l hl
  rw [show x + 1 + l * (a + j) = x + l * (a + j) + 1 by omega]
  exact hx l hl.le

/-- All filter members have bounded gaps. -/
theorem Arithmetic.syndetic_of_mem {S : Set ℕ} (h : S ∈ arithmeticFilter) : Syndetic S := by
  by_contra hn
  have hr := Theorems.twoLarge_nilBohrRecurrent (thick_compl_of_not_syndetic hn).twoLarge
  obtain ⟨m, hm, P, ε, hε, hs⟩ := mem_arithmeticFilter.mp h
  obtain ⟨d, hd, hdS, hP⟩ := hr m hm P ε hε
  exact hdS (hs ⟨hd,hP⟩)

namespace ArithmeticOrbits

variable {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) (x : X)

def hull := closure (range (fun d : ℕ => T^[d] x))

theorem mem_hull : x ∈ hull T x := subset_closure (mem_range_self (f := fun d : ℕ => T^[d] x) 0)

theorem hull_maps : MapsTo T (hull T x) (hull T x) := by
  apply MapsTo.closure _ T.continuous
  rintro _ ⟨d, rfl⟩
  exact ⟨d+1, iterate_succ_apply' T d x⟩

variable [RegularSpace X]

/-- A point with arithmetic returns is uniformly recurrent. Every positive
orbit in the closure consequently meets every open set meeting the closure. -/
theorem hit_open (h : Tendsto (fun d : ℕ => T^[d] x) arithmeticFilter (𝓝 x))
    {U : Set X} (hU : IsOpen U) (hu : (U ∩ hull T x).Nonempty)
    {y : X} (hy : y ∈ hull T x) :
    ∃ d : ℕ, 0 < d ∧ T^[d] y ∈ U := by
  obtain ⟨z,hzu,hz⟩ := hu
  obtain ⟨_,hw,m,rfl⟩ := mem_closure_iff.mp hz U hU hzu
  obtain ⟨V,hv,hc,hsub⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hw)
  have hv' : ∀ᶠ d : ℕ in arithmeticFilter, T^[m] (T^[d] x) ∈ V :=
    ((T.continuous.iterate m).continuousAt.tendsto.comp h).eventually hv
  obtain ⟨b,hb⟩ := syndetic_of_mem hv'
  let W : Set X := ⋃ j ∈ Finset.range (b+1), ((T : X → X)^[m + (1 + j)]) ⁻¹' V
  have hW : IsClosed W := isClosed_biUnion_finset fun _ _ =>
    hc.preimage (T.continuous.iterate _)
  have hcvr : hull T x ⊆ W := by
    apply closure_minimal _ hW
    rintro _ ⟨n, rfl⟩
    obtain ⟨j,hj,hjv⟩ := hb (n+1) (Nat.succ_pos _)
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
    change T^[m + (1+j)] (T^[n] x) ∈ V
    change T^[m] (T^[n+1+j] x) ∈ V at hjv
    rw [← iterate_add_apply, show m + (1+j) + n = m + (n+1+j) by omega, iterate_add_apply]
    exact hjv
  obtain ⟨j,_,hjy⟩ := mem_iUnion₂.mp (hcvr hy)
  exact ⟨m + (1+j), by omega, hsub hjy⟩

/-- Restrict the homeomorphism to the full compact orbit closure. -/
theorem restrict (h : ∀ y ∈ hull T x, Tendsto (fun d : ℕ => T^[d] y) arithmeticFilter (𝓝 y)) :
    ∃ R : hull T x ≃ₜ hull T x, Semiconj (Subtype.val : hull T x → X) R T ∧
      ForwardMinimal R ∧ ArithmeticSystem (hull T x) R := by
  let K := hull T x
  have hm := hull_maps T x
  have hx := h x (mem_hull T x)
  have hinv : K = T ⁻¹' K := by
    ext y
    refine ⟨fun hy => hm hy, fun hy => ?_⟩
    by_contra hn
    have hnon : ((T '' K)ᶜ ∩ K).Nonempty := by
      refine ⟨T y, ?_, hy⟩
      rintro ⟨w, hw, hw'⟩
      exact hn (T.injective hw' ▸ hw)
    have hc : IsClosed K := isClosed_closure
    obtain ⟨d, hd, hdU⟩ := hit_open T x hx (T.isClosedMap K hc).isOpen_compl hnon (mem_hull T x)
    cases d with
    | zero => omega
    | succ d => exact hdU ⟨_, hm.iterate d (mem_hull T x), (iterate_succ_apply' T d x).symm⟩
  let R : K ≃ₜ K := T.sets hinv
  have hr : Semiconj (Subtype.val : K → X) R T := fun _ => rfl
  refine ⟨R, hr, ?_, ?_⟩
  · intro y U hU hne
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨z,hz⟩ := hne
    obtain ⟨d,hd,hdv⟩ := hit_open T x hx hV ⟨z,hz,z.property⟩ y.property
    refine ⟨d,hd,?_⟩
    change (R^[d] y).val ∈ V
    rwa [hr.iterate_right d y]
  · intro y
    apply hasSpecialReturnNeighborhoods_of_tendsto
    apply tendsto_subtype_rng.mpr
    exact (h _ y.property).congr (fun d => (hr.iterate_right d y).symm)

end ArithmeticOrbits

namespace SizeSequences

open WeightedMatrices PolynomialRounding SizeFunction ReverseModels
open ArithmeticOrbits ProLimits NilSystems

/-- The size model demanded by the decoder, constructed as a minimal
two-sided real shift on a compact set. -/
theorem arithmetic_orbit_input : OrbitInput ArithmeticSystem := by
  intro n a ha B hB
  let A := polynomialLift a B
  let x := observe A
  let K := hull shift x
  obtain ⟨hc,hr⟩ := orbit_closure a ha.monotone A (lift_unitUpper _ _ hB) (lift_degreeBound _ _)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let u : K := ⟨x, mem_hull shift x⟩
  let : Nonempty K := ⟨u⟩
  obtain ⟨R,hcomm,hmin,hK⟩ := ArithmeticOrbits.restrict shift x hr
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    R,hK,hmin,u,fun v => v.val 0,(continuous_apply _).comp continuous_subtype_val,?_⟩
  intro d
  change (R^[d] u).val 0 = _
  rw [hcomm.iterate_right d u, shift_iterate]
  change observe A (0+d) = _
  simp only [observe, A, zero_add, Int.cast_natCast, lift_eval]

theorem arithmetic_pointwise_iff (S : Set ℕ) :
    NilBohrRecurrent S ↔ Pointwise ArithmeticSystem S :=
  ⟨theorem41_iff.mp arithmetic_system_returns S, arithmetic_of_pointwise
    (point_models arithmetic_orbit_input)⟩

theorem arithmetic_multiple_iff (S : Set ℕ) :
    NilBohrRecurrent S ↔ Multiple ArithmeticSystem S :=
  ⟨multiple_of_theorem41 arithmetic_system_returns, arithmetic_of_multiple
    (multiple_models arithmetic_orbit_input)⟩

/-- Unconditional inverse-limit equivalence for the class of arithmetic
systems. No identification with the class of Lie nilsystems is used. -/
theorem arithmetic_proposition_4_2 (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro ArithmeticSystem) S) ∧
    (Pointwise (IsPro ArithmeticSystem) S ↔ Multiple (IsPro ArithmeticSystem) S) :=
  proposition_4_2 (arithmetic_pointwise_iff S)
    ((arithmetic_pointwise_iff S).symm.trans (arithmetic_multiple_iff S))

end SizeSequences
end NilBohr
end
end

/-! ## Construction -/

/-! # The recurrent set and the remaining implication

The set of Alweiss and both coloring obstructions are unconditional.
The binary largeness of the enlarged set still uses a structural input.
-/

section
namespace NilBohr

/-- The existence theorem used from the earlier work of Alweiss. -/
theorem Alweiss.recurrent_obstruction :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  Alweiss.seed_of_graph (Alweiss.graph_of_towers Alweiss.weighted_circle_tower)

/-- The phase construction gives a summable sequence and a single
200-term binary obstruction to all the allowed differences. -/
theorem Alweiss.phase_witness :
    ∃ α : ℕ → ℝ, Summable α ∧ NilBohrRecurrent (Alweiss.PhaseSet α) ∧
      ∃ c : ℕ → Fin 2, ∀ d ∈ Alweiss.PhaseSet α, ∀ a : ℕ,
        ¬ ∀ j : ℕ, j < 200 → c (a + j*d) = c a := by
  obtain ⟨α, hs, hr⟩ := Alweiss.fromPrefix (Alweiss.fromPointwise
    (Alweiss.fromGraph (Alweiss.graph_of_towers Alweiss.weighted_circle_tower)))
  exact ⟨α,hs,hr,Alweiss.color α,fun _ hd a => Alweiss.blocks hs hd a⟩

namespace V4
open NilSystems

/-- All parts of the witness construction except binary largeness.
The difference set in the conclusion is syndetic. -/
theorem syndetic_obstruction :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E ∧
      Syndetic (offThree ∪ E) ∧ NilBohrRecurrent (offThree ∪ E) ∧
      ¬ RLarge (offThree ∪ E) 3 ∧ ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
      Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
      ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) ∧
      Syndetic (offTwo ∪ E) ∧ NilBohrRecurrent (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 := by
  obtain ⟨E, hr, he⟩ := Alweiss.recurrent_obstruction
  obtain ⟨hd,hu,ha,hb⟩ := split_offThree E he
  have ht := not_three_large_union he
  exact ⟨E,hr,he,offThree_syndetic.mono Set.subset_union_left, hr.mono Set.subset_union_right,
    ht, fun h => ht (h 3 (by decide)), hd,hu,ha,hb,offTwo_syndetic.mono Set.subset_union_left,
    hr.mono Set.subset_union_right,not_three_large_union_odd he⟩

theorem piecewise_equivalence (cube : CubeSeparation ArithmeticSystem)
    {S : Set ℕ} (hs : PiecewiseSyndetic S) : TwoLarge S ↔ NilBohrRecurrent S :=
  ⟨Theorems.twoLarge_nilBohrRecurrent, piecewise_of_arithmetic_lifting cube.lift hs⟩

/-- Corollary 4.5, disjoint partition, and Remark 4.6 under one hypothesis. -/
theorem separation (cube : CubeSeparation ArithmeticSystem) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E ∧
      TwoLarge (offThree ∪ E) ∧ ¬ RLarge (offThree ∪ E) 3 ∧
      ¬ VanDerWaerdenLarge (offThree ∪ E) ∧
      Disjoint offThree (E \ offThree) ∧ offThree ∪ (E \ offThree) = offThree ∪ E ∧
      ¬ TwoLarge offThree ∧ ¬ TwoLarge (E \ offThree) ∧
      TwoLarge (offTwo ∪ E) ∧ ¬ RLarge (offTwo ∪ E) 3 := by
  obtain ⟨E,hr,he,hs,hrec,ht,hn,hd,hu,ha,hb,ho,hr',ht'⟩ := syndetic_obstruction
  exact ⟨E,hr,he,(piecewise_equivalence cube hs.piecewise).mpr hrec,ht,hn,hd,hu,ha,hb,
    (piecewise_equivalence cube ho.piecewise).mpr hr',ht'⟩

theorem disproof (cube : CubeSeparation ArithmeticSystem) :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 := by
  obtain ⟨E, _, _, hp, hn, _⟩ := separation cube
  exact ⟨_,hp,hn⟩

theorem partition (cube : CubeSeparation ArithmeticSystem) :
    ∃ A B : Set ℕ, Disjoint A B ∧ TwoLarge (A ∪ B) ∧ ¬ TwoLarge A ∧ ¬ TwoLarge B := by
  obtain ⟨E, _, _, hp, _, _, hd, hu, ha, hb, _⟩ := separation cube
  exact ⟨_, _, hd, hu.symm ▸ hp, ha, hb⟩

/-- Corollary 4.5 via polynomial coordinates and regional proximality. -/
theorem corollary45 (coord : CoordinateInput) (hstr : StructureInput) :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 :=
  disproof (arithmetic_cubes coord (cubes_of_structure hstr))

/-- The associated failure of partition regularity uses the same inputs. -/
theorem not_partition_regular (coord : CoordinateInput) (hstr : StructureInput) :
    ∃ A B : Set ℕ, Disjoint A B ∧ TwoLarge (A ∪ B) ∧ ¬ TwoLarge A ∧ ¬ TwoLarge B :=
  partition (arithmetic_cubes coord (cubes_of_structure hstr))

end V4
end NilBohr
end

/-! ## PolySeparation -/

/-!
# Separation of minimal arithmetic systems by nilfactors

The Hales-Jewett argument turns finite sums into binary largeness of the
hitting times of any neighborhood of the target. In an arithmetic system,
the coloring theorem then forces the two points to coincide. Thus the
higher regional proximal relation on a minimal arithmetic system is
diagonal. If nilfactors detect non-proximal pairs, they separate all its
points. Only common refinements of pairs of factors on such systems are
needed for the inverse-limit conclusion.
-/

section
noncomputable section

namespace NilBohr.PolySeparation

open Set Function TopologicalSpace TopologicalReturnTimes TestFactor
open ProLimits NilSystems SizeSequences

variable {X : Type} [TopologicalSpace X] {T : X ≃ₜ X} {x y : X}

theorem large_visits (h : FiniteSumsTo T x y) {U : Set X} (ho : IsOpen U) (hy : y ∈ U) :
    TwoLarge (returnTimes T x U) := by
  intro k _ c
  obtain ⟨d,hd,hx,a,hc⟩ := h.colored U ho hy (fun t => c (t+1)) k
  refine ⟨a+1,d,Nat.succ_pos _,hd,⟨hd,hx⟩,?_⟩
  intro j hj
  rw [show a + 1 + j*d = a + j*d + 1 by omega]
  exact hc _ hj.le

theorem eq_of_finite_sums [T2Space X] (ha : ArithmeticSystem X T)
    (h : FiniteSumsTo T x y) : x = y := by
  by_contra hne
  obtain ⟨U,V,ho,hv,hx,hy,hdis⟩ := t2_separation hne
  have hc := mem_closure_of_nilBohrRecurrent_returnTimes T x (ha x) V
    (Theorems.twoLarge_nilBohrRecurrent (large_visits h hv hy))
  obtain ⟨z,hzu,hzv⟩ := mem_closure_iff.mp hc U ho hx
  exact Set.disjoint_left.mp hdis hzu hzv

theorem eq_of_regional [CompactSpace X] [T2Space X] (ha : ArithmeticSystem X T)
    (hm : ForwardMinimal T) (h : RegionallyProximalAllOrders T x y) : x = y :=
  eq_of_finite_sums ha ((h.facePair hm).finiteSumsTo hm)

def Refinable : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X), ForwardMinimal T → ArithmeticSystem X T →
      ∀ A B : TestFactor IsNil T, ∃ C, Refines C A ∧ Refines C B

theorem refinable_of_common (h : CommonRefinements IsNil) : Refinable :=
  fun X _ _ _ _ T hm _ => (h X T hm).2

variable [CompactSpace X] [MetrizableSpace X] [Nonempty X]

theorem eq_of_same (h : CubeSeparation IsNil)
    (ha : ArithmeticSystem X T) (hm : ForwardMinimal T) (he : Same IsNil T x y) : x = y :=
  eq_of_finite_sums ha (h X T hm x y he)

/-- A nontrivial arithmetic system already has a nilfactor whenever the
separation implication holds. -/
theorem exists_factor (h : CubeSeparation IsNil)
    (ha : ArithmeticSystem X T) (hm : ForwardMinimal T) (he : x ≠ y) :
    Nonempty (TestFactor IsNil T) := by
  by_contra hn
  exact he (eq_of_same h ha hm fun A => (hn ⟨A⟩).elim)

/-- The projections of a countable refining family present the original
system as an inverse limit. No class membership of a general joining is
required here. -/
theorem pro_of_separated (h : CubeSeparation IsNil) (href : Refinable)
    (ha : ArithmeticSystem X T) (hm : ForwardMinimal T)
    (hfac : Nonempty (TestFactor IsNil T)) : IsPro IsNil X T := by
  obtain ⟨D⟩ := hfac
  obtain ⟨A,hA,hs⟩ := chain D (href X T hm ha)
  obtain ⟨P⟩ := tower A hA
  have ht := projectMap A
  refine ⟨{
    stage := P.stage
    belongs := P.belongs
    bond := P.bond
    bondCont := P.bondCont
    bondOnto := P.bondOnto
    bondComm := P.bondComm
    p := fun i => P.p i ∘ project A
    cont := fun i => (P.cont i).comp ht.cont
    comm := fun i x => (congrArg (P.p i) (ht.intertwine x)).trans (P.comm i _)
    compat := fun i x => P.compat i _
    separate := ?_
    realize := ?_
  }⟩
  · intro x y hxy
    have he : project A x = project A y := P.separate _ _ hxy
    exact eq_of_same h ha hm (hs x y (fun i => congrFun (congrArg Subtype.val he) i))
  · intro f hf
    obtain ⟨z,hz⟩ := P.realize f hf
    obtain ⟨x,rfl⟩ := ht.onto z
    exact ⟨x,hz⟩

/-- A nontrivial return test is available from the arithmetic model of
the half-integer frequency. Hence there is at least one minimal nilfactor. -/
theorem nontrivial_model (h : CubeSeparation IsNil) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (_ : Nonempty Y) (R : Y ≃ₜ Y), IsNil Y R ∧ ForwardMinimal R := by
  let P : Fin 1 → SpecialGP := fun _ => .atom (1/2) 1 one_pos
  obtain ⟨Y,_,_,_,_,R,ha,hm,u,U,_,hu,hs⟩ :=
    ReverseModels.point_models arithmetic_orbit_input 1 one_pos P (1/2) (by norm_num)
  have hne : u ≠ R u := by
    intro he
    have hv : (1 : ℕ) ∈ returnTimes R u U := ⟨one_pos, by simpa only
      [iterate_one, ← he] using hu⟩
    have hx := (hs hv).2 0
    norm_num [P, SpecialGP.eval, integerDistance, round_eq] at hx
  obtain ⟨A⟩ := exists_factor h ha hm hne
  exact ⟨A.stage.X,inferInstance,inferInstance,inferInstance,⟨A.p u⟩,A.stage.T,
    A.belongs,A.map.minimal hm⟩

variable {S : Set ℕ}

theorem arithmetic_of_point (h : CubeSeparation IsNil) (href : Refinable)
    (hr : Pointwise (IsPro IsNil) S) : NilBohrRecurrent S := by
  apply (arithmetic_pointwise_iff S).mpr
  intro X _ _ _ _ T ha hm x U ho hx
  by_cases he : x = T x
  · obtain ⟨Y,_,_,_,_,R,hR,hmR⟩ := nontrivial_model h
    obtain ⟨d,hd,hpos,_⟩ := hr Y R (isPro_of_mem hR) hmR
      Classical.ofNonempty univ isOpen_univ (mem_univ _)
    have hfix : Function.IsFixedPt T x := he.symm
    exact ⟨d,hd,hpos,by rwa [(hfix.iterate d).eq]⟩
  exact hr X T (pro_of_separated h href ha hm (exists_factor h ha hm he)) hm x U ho hx

theorem arithmetic_of_multiple_returns (h : CubeSeparation IsNil) (href : Refinable)
    (hr : Multiple (IsPro IsNil) S) : NilBohrRecurrent S := by
  apply (arithmetic_multiple_iff S).mpr
  intro X _ _ _ _ T ha hm U ho hne ℓ hℓ
  obtain ⟨x,hx⟩ := hne
  by_cases he : x = T x
  · obtain ⟨Y,_,_,_,_,R,hR,hmR⟩ := nontrivial_model h
    obtain ⟨d,hd,hpos,_⟩ := hr Y R (isPro_of_mem hR) hmR
      univ isOpen_univ univ_nonempty ℓ hℓ
    have hfix : Function.IsFixedPt T x := he.symm
    refine ⟨d,hd,hpos,x,fun j _ => ?_⟩
    rwa [(hfix.iterate (j*d)).eq]
  exact hr X T (pro_of_separated h href ha hm (exists_factor h ha hm he)) hm U ho ⟨x,hx⟩ ℓ hℓ

/-- Proposition 4.2 without the identification of polynomial shift
subsystems as individual Lie nilsystems. -/
theorem proposition42 (hc : Theorem41 IsNil) (h : CubeSeparation IsNil)
    (href : Refinable) (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  ⟨⟨theorem41_iff.mp (pro_theorem41_iff.mpr hc) S, arithmetic_of_point h href⟩,
    ⟨fun hr => pro_multiple_of_theorem41 hc (arithmetic_of_point h href hr),
      fun hr => theorem41_iff.mp (pro_theorem41_iff.mpr hc) S
        (arithmetic_of_multiple_returns h href hr)⟩⟩

theorem proposition42_of_structure (hc : CoordinateInput) (h : V4.StructureInput)
    (href : Refinable) (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  proposition42 (theorem41_of_coordinates hc) (V4.cubes_of_structure h) href S

end NilBohr.PolySeparation
end
end

/-! ## FaceRelation -/

/-!
# The relation defined by a dynamical cube with one exceptional vertex

We derive closedness, invariance, and transitivity from the results about
face orbits. We also prove that a factor identifying the related pairs
is distal, using an idempotent obtained from a proximal pair.
-/

section

namespace NilBohr.Face

open Function Set FiberRecurrence

variable {n : ℕ} {X Y : Type}

def cut (n : ℕ) (x y : X) : V n X := fun s => if s = ∅ then x else y

variable [TopologicalSpace X]

def Rel (T : X ≃ₜ X) (n : ℕ) (x y : X) : Prop := cut n x y ∈ Q T (Fin n)

theorem rel_closed (T : X ≃ₜ X) (n : ℕ) :
    IsClosed {z : X × X | Rel T n z.1 z.2} := by
  have hc : Continuous (fun z : X × X => cut n z.1 z.2) := by
    apply continuous_pi
    intro i
    by_cases hi : i = ∅
    · simp only [cut, hi, ↓reduceIte]
      exact continuous_fst
    · simp only [cut, hi, ↓reduceIte]
      exact continuous_snd
  exact isClosed_closure.preimage hc

theorem rel_diag (T : X ≃ₜ X) (n : ℕ) (x : X) : Rel T n x x := by
  unfold Rel
  rw [show cut n x x = (fun _ => x) by funext s; simp [cut]]
  exact constant_Q T x

theorem Rel.invariant {T : X ≃ₜ X} {a b : X} (h : Rel T n a b) (k : ℤ) :
    Rel T n ((T ^ k) a) ((T ^ k) b) := by
  have he : cut n ((T ^ k) a) ((T ^ k) b) = diag T k (cut n a b) := by
    funext s
    change (if s = ∅ then _ else _) = (T ^ k) (if s = ∅ then _ else _)
    split <;> rfl
  unfold Rel
  exact he.symm ▸ diag_Q T k h

variable [CompactSpace X] [T2Space X]

theorem Rel.in_P {T : X ≃ₜ X} (hm : ForwardMinimal T) {x y : X} (h : Rel T n x y) :
    cut n x y ∈ P T (Fin n) x :=
  corner T hm x y _ h (by simp [cut]) (fun s hs => by simp [cut,hs.ne_empty])

omit [CompactSpace X] [T2Space X] in
theorem replace_base {T : X ≃ₜ X} {x y z : X} (h : cut n x y ∈ P T (Fin n) x)
    (h' : cut n y z ∈ P T (Fin n) y) : cut n x z ∈ P T (Fin n) x := by
  let f : V n X → V n X := fun v s => if s = ∅ then x else v s
  have hc : Continuous f := by
    apply continuous_pi
    intro s
    by_cases hs : s = ∅
    · simp only [f, hs, ↓reduceIte]
      exact continuous_const
    · simp only [f, hs, ↓reduceIte]
      exact continuous_apply _
  have he : f (cut n y z) = cut n x z := by
    funext s
    by_cases hs : s = ∅ <;> simp [f,cut,hs]
  rw [← he]
  refine closure_minimal (t := f ⁻¹' P T (Fin n) x) ?_ (isClosed_closure.preimage hc) h'
  rintro _ ⟨w, rfl⟩
  have hh : f (face T w (fun _ => y)) = face T w (cut n x y) := by
    funext s
    change (if s = ∅ then x else (T ^ (∑ i ∈ s, w i)) y) =
      (T ^ (∑ i ∈ s, w i)) (if s = ∅ then x else y)
    split
    · subst s
      simp
    · rfl
  change f (face T w (fun _ => y)) ∈ P T (Fin n) x
  exact hh.symm ▸ face_preserves T w x h

omit [CompactSpace X] [T2Space X] in
theorem P_Q (T : X ≃ₜ X) (x : X) : P T (Fin n) x ⊆ Q T (Fin n) := by
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨w,rfl⟩
  exact face_Q T w (constant_Q T x)

theorem Rel.symm {T : X ≃ₜ X} (hm : ForwardMinimal T) {x y : X} (h : Rel T n x y) :
    Rel T n y x := by
  let f : V n X → V n X := fun v s => if s = ∅ then x else v s
  have hc : Continuous f := by
    apply continuous_pi
    intro s
    by_cases hs : s = ∅
    · simp only [f, hs, ↓reduceIte]
      exact continuous_const
    · simp only [f, hs, ↓reduceIte]
      exact continuous_apply _
  have hh : (fun _ => x) ∈ f '' P T (Fin n) y := by
    refine face_minimal T hm x _ (isClosed_closure.isCompact.image hc).isClosed ?_
      ⟨_, ⟨_,constant_P T y,rfl⟩, h.in_P hm⟩
    rintro w _ ⟨v,hv,rfl⟩
    refine ⟨_,face_preserves T w y hv,?_⟩
    funext s
    change (if s = ∅ then x else (T ^ (∑ i ∈ s, w i)) (v s)) =
      (T ^ (∑ i ∈ s, w i)) (if s = ∅ then x else v s)
    split
    · subst s
      simp
    · rfl
  obtain ⟨v,hv,he⟩ := hh
  have hv₀ : v ∅ = y := by
    refine closure_minimal (t := {z : V n X | z ∅ = y}) ?_
      (isClosed_eq (continuous_apply _) continuous_const) hv
    rintro _ ⟨w,rfl⟩
    change (T ^ (∑ i ∈ (∅ : Finset (Fin n)), w i)) y = y
    simp
  have hv' : v = cut n y x := by
    funext s
    by_cases hs : s = ∅
    · simp [cut,hs,hv₀]
    · simpa [cut, f,hs] using congrFun he s
  unfold Rel
  exact hv' ▸ P_Q T y hv

def relation (T : X ≃ₜ X) (hm : ForwardMinimal T) (n : ℕ) : Setoid X where
  r := Rel T n
  iseqv := ⟨rel_diag _ _, fun h => h.symm hm,
    fun h₁ h₂ => P_Q _ _ (replace_base (h₁.in_P hm) (h₂.in_P hm))⟩

omit [CompactSpace X] [T2Space X] in
theorem semiconj_zpow {T : X ≃ₜ X} [TopologicalSpace Y] {R : Y ≃ₜ Y}
    {π : X → Y} (he : Semiconj π T R) (k : ℤ) (x : X) :
    π ((T ^ k) x) = (R ^ k) (π x) := by
  cases k with
  | ofNat n =>
    change π ((T ^ (n : ℤ)) x) = (R ^ (n : ℤ)) (π x)
    rw [FiberRecurrence.zpow_iterate, FiberRecurrence.zpow_iterate, he.iterate_right]
  | negSucc n =>
    apply (R ^ ((n+1 : ℕ) : ℤ)).injective
    rw [zpow_zpow_apply, FiberRecurrence.zpow_iterate, ← he.iterate_right,
      ← FiberRecurrence.zpow_iterate, zpow_zpow_apply,
      show ((n+1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega]
    rfl

omit [CompactSpace X] [T2Space X] in
private theorem Rel.of_idempotent (T : X ≃ₜ X)
    (u : X → X) (hu : u ∈ closure (range fun k : ℤ => ⇑(T ^ k)))
    (hdup : ∀ x, u (u x) = u x) (x : X) (n : ℕ) :
    Rel T n x (u x) := by
  classical
  let v : V n X := fun _ => x
  let K := P T (Fin n) x
  have hv : v ∈ K := constant_P T x
  have hc : IsClosed K := isClosed_closure
  have hf := fun w : Fin n → ℤ => face_preserves T w x
  let applyAt (b : Finset (Fin n)) : Cube (Fin n) X :=
    fun s => if ∃ i ∈ b, i ∈ s then u (v s) else v s
  have ha : ∀ b, applyAt b ∈ K := by
    intro b
    induction b using Finset.induction_on with
    | empty => simpa [applyAt] using hv
    | @insert a b _ ih =>
      let g := fun f : X → X => fun s : Finset (Fin n) =>
        if a ∈ s then f (applyAt b s) else applyAt b s
      have hg : Continuous g := by
        apply continuous_pi
        intro s
        by_cases hs : a ∈ s
        · simpa [g, hs] using (show Continuous (fun p : X → X => p (applyAt b s)) from continuous_apply _)
        · simp only [g, hs, ↓reduceIte]
          exact continuous_const
      have hgu : g u ∈ K := by
        refine closure_minimal (t := g ⁻¹' K) ?_ (hc.preimage hg) hu
        rintro _ ⟨m,rfl⟩
        change g ⇑(T ^ m) ∈ K
        have he : g ⇑(T ^ m) = face T (fun i => if a = i then m else 0) (applyAt b) := by
          funext s
          change (if a ∈ s then _ else _) =
            (T ^ (∑ i ∈ s, if a = i then m else 0)) (applyAt b s)
          by_cases hs : a ∈ s <;> simp [hs]
        rw [he]
        exact hf _ ih
      have he : g u = applyAt (insert a b) := by
        funext s
        by_cases hs : a ∈ s
        · by_cases h : ∃ i ∈ b, i ∈ s <;> simp [g, applyAt, hs, h, hdup]
        · simp [g, applyAt, hs]
      exact he ▸ hgu
  have he : applyAt Finset.univ = cut n x (u x) := by
    funext s
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := hs
      simp [applyAt, v, cut, Finset.ne_empty_of_mem hi, show ∃ i, i ∈ s from ⟨i,hi⟩]
    · simp [applyAt, cut, v, Finset.not_nonempty_iff_eq_empty.mp hs]
  unfold Rel
  exact he ▸ P_Q T x (ha _)

variable [TopologicalSpace Y] [T2Space Y]

theorem disjoint_pair {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y}
    (hf : FactorMap T R π) (h : ∀ x y, Rel T n x y → π x = π y)
    (x y : X) (hne : π x ≠ π y) :
    ∃ D : Set (Y × Y), IsClosed D ∧ (π x,π y) ∈ D ∧ (∀ z, (z,z) ∉ D) ∧
      (∀ a b, (a,b) ∈ D → (b,a) ∈ D) ∧
      ∀ a b, (a,b) ∈ D → ∀ k : ℤ, ((R ^ k) a,(R ^ k) b) ∈ D := by
  let E := closure (range fun k : ℤ => ⇑(T ^ k))
  have hmul (p) (hp : p ∈ E) (q) (hq : q ∈ E) : p ∘ q ∈ E := by
    have hc : Continuous (fun e : X → X => e ∘ q) := continuous_pi fun z => continuous_apply _
    refine closure_minimal (t := (fun e : X → X => e ∘ q) ⁻¹' E) ?_
      (isClosed_closure.preimage hc) hp
    rintro _ ⟨k,rfl⟩
    refine MapsTo.closure ?_ (show Continuous (fun e : X → X => (T ^ k) ∘ e) from
      continuous_pi (fun z => (T ^ k).continuous.comp (continuous_apply _))) hq
    rintro _ ⟨m,rfl⟩
    exact ⟨k+m,funext fun _ => (zpow_zpow_apply T _ _ _).symm⟩
  have comm (p) (hp : p ∈ E) (a b) (he : π a = π b) : π (p a) = π (p b) := by
    refine closure_minimal (t := {e : X → X | π (e a) = π (e b)}) ?_
      (isClosed_eq (hf.cont.comp (continuous_apply _)) (hf.cont.comp (continuous_apply _))) hp
    rintro _ ⟨m,rfl⟩
    change π ((T ^ m) a) = π ((T ^ m) b)
    rw [semiconj_zpow hf.intertwine, semiconj_zpow hf.intertwine, he]
  have avoid (p) (hp : p ∈ E) : π (p x) ≠ π (p y) := by
    intro he
    let : Semigroup (X → X) := { mul := fun f g => f ∘ g, mul_assoc := fun _ _ _ => rfl }
    have hcont : ∀ f : X → X, Continuous (· * f) :=
      fun f => continuous_pi fun z => continuous_apply (f z)
    let A := {e ∈ E | π (e x) = π (e y)}
    have hA : IsClosed A := isClosed_closure.inter
      (isClosed_eq (hf.cont.comp (continuous_apply _)) (hf.cont.comp (continuous_apply _)))
    obtain ⟨u,hu,hu'⟩ := exists_idempotent_in_compact_subsemigroup hcont A
      ⟨p,hp,he⟩ hA.isCompact (fun r hr s hs =>
        ⟨hmul r hr.1 s hs.1, comm _ hr.1 _ _ hs.2⟩)
    have hfix (a : X) := h _ _ (Rel.of_idempotent T u hu.1 (fun z => congrFun hu' z) a n)
    exact hne ((hfix x).trans (hu.2.trans (hfix y).symm))
  let f := fun p : X → X => (π (p x),π (p y))
  let g := fun p : X → X => (π (p y),π (p x))
  have hc : Continuous f := (hf.cont.comp (continuous_apply _)).prodMk
    (hf.cont.comp (continuous_apply _))
  have hd : Continuous g := (hf.cont.comp (continuous_apply _)).prodMk
    (hf.cont.comp (continuous_apply _))
  refine ⟨(f '' E) ∪ (g '' E), (isClosed_closure.isCompact.image hc).isClosed.union
    (isClosed_closure.isCompact.image hd).isClosed, Or.inl ⟨_,subset_closure ⟨0,rfl⟩,rfl⟩,
    ?_, ?_, ?_⟩
  · rintro z (⟨p,hp,he⟩ | ⟨p,hp,he⟩)
    · exact avoid p hp ((Prod.mk.inj he).1.trans (Prod.mk.inj he).2.symm)
    · exact avoid p hp ((Prod.mk.inj he).2.trans (Prod.mk.inj he).1.symm)
  · rintro a b (⟨p,hp,he⟩ | ⟨p,hp,he⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inr ⟨_,hp,rfl⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inl ⟨_,hp,rfl⟩
  · rintro a b (⟨p,hp,he⟩ | ⟨p,hp,he⟩) k
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inl ⟨_, hmul _ (subset_closure ⟨k,rfl⟩) p hp,
        Prod.ext (semiconj_zpow hf.intertwine _ _) (semiconj_zpow hf.intertwine _ _)⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact Or.inr ⟨_, hmul _ (subset_closure ⟨k,rfl⟩) p hp,
        Prod.ext (semiconj_zpow hf.intertwine _ _) (semiconj_zpow hf.intertwine _ _)⟩

end NilBohr.Face
end

/-! ## FaceQuotient -/

/-!
# Passage from a quotient to systems of finite order

Suppose a factor identifies every pair witnessed by a cube with just
one exceptional vertex. We prove that no such exceptional pair remains
in the factor. A lifted cube is successively made constant on the
lower faces. Distality keeps the two projected values apart throughout.
Compare the lifting argument of Shao and Ye, arXiv:1007.0189, §6.
-/

section

namespace NilBohr.Face

open Function Set FiberRecurrence

variable {n : ℕ} {X Y : Type} [TopologicalSpace X]

/-- Reflect all axes to exchange the empty vertex and the full vertex. -/
theorem reflect_Q (T : X ≃ₜ X) (v : V n X) (hv : v ∈ Q T (Fin n)) :
    (fun s : Finset (Fin n) => v sᶜ) ∈ Q T (Fin n) := by
  let f := fun a : V n X => fun s : Finset (Fin n) => a sᶜ
  have hc : Continuous f := continuous_pi fun _ => continuous_apply _
  refine MapsTo.closure ?_ hc hv
  rintro _ ⟨w,x,rfl⟩
  refine ⟨-w, (T ^ (∑ i, w i)) x, ?_⟩
  funext s
  change (T ^ (∑ i ∈ sᶜ, w i)) x = (T ^ (∑ i ∈ s, -w i)) ((T ^ (∑ i, w i)) x)
  rw [zpow_zpow_apply, Finset.sum_neg_distrib, ← Finset.sum_add_sum_compl s w,
    neg_add_cancel_left]

def eraseFace (i : Fin n) (v : V n X) : V n X := fun s => v (s.erase i)

def eraseWeight (i : Fin n) (w : Fin n → ℤ) := fun j => if j = i then 0 else w j

theorem eraseWeight_eq (i : Fin n) (w : Fin n → ℤ) (s : Finset (Fin n)) :
    (∑ j ∈ s, eraseWeight i w j) = ∑ j ∈ s.erase i, w j := by
  rw [← Finset.sum_erase s (show eraseWeight i w i = 0 by simp [eraseWeight])]
  exact Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1

theorem erase_Q (T : X ≃ₜ X) (i : Fin n) :
    MapsTo (eraseFace i) (Q T (Fin n)) (Q T (Fin n)) := by
  have hc : Continuous (eraseFace i : V n X → V n X) :=
    continuous_pi fun _ => continuous_apply _
  apply MapsTo.closure _ hc
  rintro _ ⟨w,x,rfl⟩
  refine ⟨eraseWeight i w, x, ?_⟩
  funext s
  change (T ^ (∑ j ∈ s.erase i, w j)) x = (T ^ (∑ j ∈ s, eraseWeight i w j)) x
  rw [eraseWeight_eq]

variable [CompactSpace X] [T2Space X]

/-- Using only directions other than i, move a cube to one whose whole
lower i-face is the constant x. -/
theorem collapse (T : X ≃ₜ X) (hm : ForwardMinimal T)
    (i : Fin n) (v : V n X) (hv : v ∈ Q T (Fin n)) (x : X) (hx : v ∅ = x) :
    ∃ u ∈ Q T (Fin n), (∀ s : Finset (Fin n), u (s.erase i) = x) ∧
      u ∈ closure {z : V n X | ∃ w : Fin n → ℤ, w i = 0 ∧ z = face T w v} := by
  let K := closure {z : V n X | ∃ w : Fin n → ℤ, w i = 0 ∧ z = face T w v}
  have hc : IsClosed K := isClosed_closure
  have hvK : v ∈ K := subset_closure ⟨0,rfl,(face_zero T v).symm⟩
  have hQ : K ⊆ Q T (Fin n) := by
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨w,_,rfl⟩
    exact face_Q T w hv
  have he : Continuous (eraseFace i : V n X → V n X) :=
    continuous_pi fun _ => continuous_apply _
  let B := closure (range fun w => face T w (eraseFace i v))
  have hB : (fun _ => x) ∈ B := by
    have hstab (w : Fin n → ℤ) : MapsTo (face T w) B B := by
      apply MapsTo.closure _ (face T _).continuous
      rintro _ ⟨a,rfl⟩
      exact ⟨w+a,(shift_add T _ _ _).symm⟩
    refine recover_constant T hm x B isClosed_closure hstab ?_ (eraseFace i v)
      (subset_closure ⟨0, face_zero T _⟩) (by simpa [eraseFace] using hx)
    apply closure_minimal _ isClosed_closure
    rintro _ ⟨w,rfl⟩
    exact face_Q T w (erase_Q T i hv)
  have him : (fun _ => x) ∈ eraseFace i '' K := by
    refine closure_minimal ?_ ((hc.isCompact.image he).isClosed.preimage he) hB
    rintro _ ⟨w,rfl⟩
    refine ⟨_,subset_closure ⟨eraseWeight i w, by simp [eraseWeight],rfl⟩,?_⟩
    funext s
    change (T ^ (∑ j ∈ s.erase i, eraseWeight i w j)) (v (s.erase i)) =
      (T ^ (∑ j ∈ s.erase i,w j)) (v ((s.erase i).erase i))
    rw [eraseWeight_eq, Finset.erase_idem]
  obtain ⟨u,hu,hue⟩ := him
  exact ⟨u, hQ hu, fun s => congrFun hue s, hu⟩

variable [TopologicalSpace Y] [T2Space Y]
    {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y}

/-- Push an exceptional projected vertex across one more axis, preserving
the separation of the two projected values. -/
theorem move_exception (hf : FactorMap T R π) (hm : ForwardMinimal T)
    (D : Set (Y × Y)) (hd : IsClosed D)
    (hs : ∀ a b, (a,b) ∈ D → (b,a) ∈ D)
    (ht : ∀ a b, (a,b) ∈ D → ∀ k : ℤ, ((R ^ k) a,(R ^ k) b) ∈ D)
    (i : Fin n) (A : Finset (Fin n)) (hi : i ∉ A)
    (v : V n X) (hv : v ∈ Q T (Fin n))
    (hbase : ∀ s, ¬ A ⊆ s → v s = v ∅)
    (c : Y) (hproj : ∀ s, s ≠ A → π (v s) = c)
    (he : (π (v A),c) ∈ D) :
    ∃ u ∈ Q T (Fin n), (∀ s, ¬ insert i A ⊆ s → u s = u ∅) ∧
      (∀ s, s ≠ insert i A → π (u s) = π (u ∅)) ∧ (π (u (insert i A)),π (u ∅)) ∈ D := by
  obtain ⟨u,hu,hu',hcl⟩ := collapse T hm i v hv _ rfl
  have h0 : u ∅ = v ∅ := by simpa using hu' ∅
  have htransfer (s : Finset (Fin n)) (C : Set (X × X)) (hc : IsClosed C)
      (hh : ∀ k : ℤ, ((T ^ k) (v s),(T ^ k) (v (s.erase i))) ∈ C) :
      (u s,u (s.erase i)) ∈ C := by
    refine closure_minimal (t := (fun z : V n X => (z s,z (s.erase i))) ⁻¹' C)
      ?_ (hc.preimage ((continuous_apply _).prodMk (continuous_apply _))) hcl
    rintro _ ⟨w,hw,rfl⟩
    change ((T ^ (∑ j ∈ s,w j)) (v s),(T ^ (∑ j ∈ s.erase i,w j)) (v (s.erase i))) ∈ C
    rw [Finset.sum_erase _ hw]
    exact hh _
  refine ⟨u,hu,?_,?_,?_⟩
  · intro s h
    rw [h0, ← hu' s]
    by_cases his : i ∈ s
    · have hh : ¬ A ⊆ s := fun hA => h (Finset.insert_subset his hA)
      have hh' : ¬ A ⊆ s.erase i := fun hA => hh (hA.trans (Finset.erase_subset _ _))
      exact htransfer s (diagonal X) isClosed_diagonal
        (fun k => congrArg (T ^ k) ((hbase _ hh).trans (hbase _ hh').symm))
    · rw [Finset.erase_eq_of_notMem his]
  · intro s h
    rw [h0, ← hu' s]
    by_cases his : i ∈ s
    · have hh : s ≠ A := fun h' => hi (h' ▸ his)
      have hh' : s.erase i ≠ A := fun h' =>
        h (by rw [← h', Finset.insert_erase his])
      refine htransfer s {z | π z.1 = π z.2}
        (isClosed_eq (hf.cont.comp continuous_fst) (hf.cont.comp continuous_snd)) ?_
      intro k
      change π ((T ^ k) (v s)) = π ((T ^ k) (v (s.erase i)))
      rw [semiconj_zpow hf.intertwine, semiconj_zpow hf.intertwine, hproj _ hh, hproj _ hh']
    · rw [Finset.erase_eq_of_notMem his]
  · rw [h0, ← hu' (insert i A)]
    refine htransfer _ ((fun z => (π z.1,π z.2)) ⁻¹' D)
      (hd.preimage ((hf.cont.comp continuous_fst).prodMk (hf.cont.comp continuous_snd))) ?_
    intro k
    change (π ((T ^ k) (v (insert i A))),π ((T ^ k) (v ((insert i A).erase i)))) ∈ D
    have hh : insert i A ≠ A := fun h => hi (h ▸ Finset.mem_insert_self i A)
    rw [Finset.erase_insert hi, semiconj_zpow hf.intertwine, semiconj_zpow hf.intertwine,
      hproj _ hh]
    exact ht _ _ (hs _ _ he) k

omit [T2Space X] in
theorem lift_cube (hf : FactorMap T R π) (v : V n Y) (hv : v ∈ Q R (Fin n)) :
    ∃ u ∈ Q T (Fin n), ∀ s, π (u s) = v s := by
  let f := fun z : V n X => fun s => π (z s)
  have hc : Continuous f := continuous_pi fun s => hf.cont.comp (continuous_apply s)
  have hh : v ∈ f '' Q T (Fin n) := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image hc).isClosed hv
    rintro _ ⟨w,y,rfl⟩
    obtain ⟨x,rfl⟩ := hf.onto y
    exact ⟨_,face_Q T w (constant_Q T x),funext fun _ => semiconj_zpow hf.intertwine _ _⟩
  obtain ⟨u,hu,rfl⟩ := hh
  exact ⟨u,hu,fun _ => rfl⟩

theorem quotient_order (hf : FactorMap T R π) (hm : ForwardMinimal T)
    (h : ∀ x y, Rel T (n+1) x y → π x = π y)
    (x y : Y) (he : Rel R (n+1) x y) : x = y := by
  by_contra hne
  obtain ⟨a,rfl⟩ := hf.onto x
  obtain ⟨b,rfl⟩ := hf.onto y
  obtain ⟨D,hd,hab,hdis,hs,ht⟩ := disjoint_pair hf h a b hne
  obtain ⟨v,hv,hvπ⟩ := lift_cube hf _ he
  let F := fun A : Finset (Fin (n+1)) => ∃ u ∈ Q T (Fin (n+1)),
    (∀ s, ¬ A ⊆ s → u s = u ∅) ∧
    ∃ c, (∀ s, s ≠ A → π (u s) = c) ∧ (π (u A),c) ∈ D
  have hex (A : Finset (Fin (n+1))) : F A := by
    induction A using Finset.induction_on with
    | empty =>
      -- For the first axis we start directly at the exceptional empty vertex.
      refine ⟨v,hv,by simp,π b,?_,?_⟩
      · intro s hs'
        simp [hvπ,cut,hs']
      · simpa [hvπ,cut] using (show (π a,π b) ∈ D from hab)
    | @insert i A hi ih =>
      obtain ⟨u,hu,hbase,c,hproj,he'⟩ := ih
      obtain ⟨r,hr,hrb,hrp,hre⟩ := move_exception hf hm D hd hs ht i A hi u hu hbase c hproj he'
      exact ⟨r,hr,hrb,_,hrp,hre⟩
  obtain ⟨u,hu,hbase,c,hproj,he'⟩ := hex Finset.univ
  have h0 : (∅ : Finset (Fin (n+1))) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  have hc := hproj ∅ h0
  subst c
  have hrel : Rel T (n+1) (u Finset.univ) (u ∅) := by
    have hh : cut (n+1) (u Finset.univ) (u ∅) = fun s : Finset (Fin (n+1)) => u sᶜ := by
      funext s
      by_cases h0 : s = ∅
      · simp [cut,h0]
      · have hsub : ¬ Finset.univ ⊆ sᶜ := by
          obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          exact fun h => (Finset.mem_compl.mp (h (Finset.mem_univ i))) hi
        simp [cut,h0,hbase _ hsub]
    unfold Rel
    rw [hh]
    exact reflect_Q T _ hu
  rw [h _ _ hrel] at he'
  exact hdis _ he'

end NilBohr.Face
end

/-! ## CompactQuotient -/

/-! A closed equivalence relation on a compact metrizable space has a metrizable quotient. -/

section
namespace NilBohr

open TopologicalSpace Set Topology

/-- The quotient projection is closed. Its compact fibres can be separated
by disjoint open sets and covered by finite unions of basic open sets.
Passing to the largest saturated open subsets gives a Hausdorff countable
base downstairs, so the Urysohn metrization theorem applies. -/
theorem continuous_quotient {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (r : Setoid X) (hr : IsClosed {z : X × X | r.r z.1 z.2}) :
    MetrizableSpace (Quotient r) := by
  classical
  let p : X → Quotient r := Quotient.mk r
  have hp : IsQuotientMap p := isQuotientMap_quotient_mk'
  have fiber (y : Quotient r) : IsClosed (p ⁻¹' {y}) := by
    obtain ⟨z,rfl⟩ := hp.surjective y
    have he : (p ⁻¹' {p z}) = ((fun t : X => (t,z)) ⁻¹' {w : X × X | r.r w.1 w.2}) :=
      Set.ext fun x => Quotient.eq
    rw [he]
    exact hr.preimage (continuous_id.prodMk continuous_const)
  have hc : IsClosedMap p := by
    intro A hA
    apply hp.isClosed_preimage.mp
    let E := {z : X × X | r.r z.1 z.2} ∩ Prod.snd ⁻¹' A
    have he : p ⁻¹' (p '' A) = Prod.fst '' E := by
      ext x
      constructor
      · rintro ⟨z,hz,hzx⟩
        exact ⟨(x,z),⟨Quotient.exact hzx.symm,hz⟩,rfl⟩
      · rintro ⟨⟨u,v⟩,⟨huv,hv⟩,rfl⟩
        exact ⟨v,hv,(Quotient.sound huv).symm⟩
    rw [he]
    exact ((hr.inter (hA.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
  let W (U : Set X) := (p '' Uᶜ)ᶜ
  have hw (U : Set X) (hU : IsOpen U) : IsOpen (W U) := (hc _ hU.isClosed_compl).isOpen_compl
  have hwiff (y : Quotient r) (U : Set X) : y ∈ W U ↔ p ⁻¹' {y} ⊆ U := by
    constructor
    · intro hy x hx
      by_contra hn
      exact hy ⟨x,hn,hx⟩
    · rintro h ⟨x,hx,e⟩
      exact hx (h (show x ∈ p ⁻¹' {y} from e))
  let : T2Space (Quotient r) := ⟨by
    intro y z hyz
    have hd : Disjoint (p ⁻¹' {y}) (p ⁻¹' {z}) := Set.disjoint_left.mpr fun x hy hz =>
      hyz ((show p x = y from hy).symm.trans (show p x = z from hz))
    obtain ⟨U,V,hU,hV,hy,hz,hdis⟩ := normal_separation (fiber y) (fiber z) hd
    refine ⟨W U,W V,hw _ hU, hw _ hV,(hwiff _ _).mpr hy,(hwiff _ _).mpr hz,?_⟩
    apply Set.disjoint_left.mpr
    intro w hwu hwv
    obtain ⟨x,rfl⟩ := hp.surjective w
    exact Set.disjoint_left.mp hdis ((hwiff _ _).mp hwu (show x ∈ p ⁻¹' {p x} from rfl))
      ((hwiff _ _).mp hwv (show x ∈ p ⁻¹' {p x} from rfl))⟩
  let B := countableBasis X
  let cover : Finset B → Set X := fun A => ⋃ i ∈ A, i.val
  let F : Finset B → Set (Quotient r) := fun A => W (cover A)
  have hb : IsTopologicalBasis (Set.range F) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨A,rfl⟩
      exact hw _ (isOpen_biUnion fun i _ => isOpen_of_mem_countableBasis i.prop)
    · intro y U hy ho
      let K := p ⁻¹' {y}
      have hex (x : K) : ∃ i : B, x.val ∈ i.val ∧ i.val ⊆ p ⁻¹' U := by
        have hm : x.val ∈ p ⁻¹' U := by
          rw [mem_preimage,show p x.val = y from x.property]
          exact hy
        obtain ⟨b,hb,hx,hbu⟩ :=
          (isBasis_countableBasis X).exists_subset_of_mem_open hm (ho.preimage hp.continuous)
        exact ⟨⟨b,hb⟩,hx,hbu⟩
      choose i hi hsub using hex
      have hcov : K ⊆ ⋃ x : K, (i x).val := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hi _⟩
      obtain ⟨A,hA⟩ := (fiber y).isCompact.elim_finite_subcover (fun x : K => (i x).val)
        (fun x => isOpen_of_mem_countableBasis (i x).prop) hcov
      refine ⟨F (A.image i), mem_range_self _, (hwiff _ _).mpr ?_, ?_⟩
      · intro z hz
        obtain ⟨x,hx,hm⟩ := mem_iUnion₂.mp (hA hz)
        exact mem_iUnion₂.mpr ⟨i x,Finset.mem_image_of_mem _ hx,hm⟩
      · intro z hz
        obtain ⟨x,rfl⟩ := hp.surjective z
        have hm := (hwiff _ (cover (A.image i))).mp hz (show x ∈ p ⁻¹' {p x} from rfl)
        obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hm
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hb
        exact hsub u hx
  let : SecondCountableTopology (Quotient r) := hb.secondCountableTopology (Set.countable_range F)
  infer_instance

end NilBohr
end

/-! ## FiniteOrder -/

/-!
# A reduction to the inverse-limit theorem for systems of order d

A compact metrizable minimal system of order d has no nonconstant
(d+1)-cube with a single exceptional vertex. The Host–Kra–Maass structure
theorem presents such a system as an inverse limit of nilsystems. Only
this implication is an input here. We construct the required quotients
and show directly that they have the single exceptional vertex property.
-/

section

namespace NilBohr

open Function Set FiberRecurrence Face TopologicalSpace ProLimits TestFactor

namespace Face

variable {X : Type} [TopologicalSpace X] {T : X ≃ₜ X}

theorem Rel.down {m n : ℕ} {x y : X} (h : Rel T n x y) (hle : m ≤ n) : Rel T m x y := by
  let e : Fin m ↪ Fin n := Fin.castLEEmb hle
  let f := fun v : V n X => fun s : Finset (Fin m) => v (s.map e)
  have hc : Continuous f := continuous_pi fun _ => continuous_apply _
  have he : cut m x y = f (cut n x y) := by
    funext s
    simp [cut,f]
  unfold Rel
  rw [he]
  refine MapsTo.closure ?_ hc h
  rintro _ ⟨w,u,rfl⟩
  refine ⟨w ∘ e,u,?_⟩
  funext s
  change (T ^ (∑ j ∈ s.map e,w j)) u = (T ^ (∑ i ∈ s, w (e i))) u
  rw [Finset.sum_map]

variable [CompactSpace X] [T2Space X]

theorem all_rel_iff (hm : ForwardMinimal T) (x y : X) :
    (∀ n, 2 ≤ n → Rel T n x y) ↔ RegionallyProximalAllOrders T x y := by
  constructor
  · intro h n
    have hh := (h (n+2) (by omega)).down (show n+1 ≤ n+2 by omega)
    let v := cut (n+1) x y
    refine ⟨lo v,hi v,by simp [v,lo,cut],by simp [v,hi,cut],?_,?_⟩
    · intro s hs
      simp [lo,hi,v,cut,hs.ne_empty]
    · refine MapsTo.closure ?_ layers_cont hh
      rintro _ ⟨w,u,rfl⟩
      refine ⟨u,(T ^ w 0) u,fun i => w i.succ,?_⟩
      simp only [layers,lo_face,hi_face,diag_comm]
      rfl
  · intro h n hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,b,hx,hy,he,hab⟩ := h n
      obtain ⟨z,hz,heq⟩ := paired_cubes T hm a b hab
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      obtain ⟨v,hv,hv₀,hv'⟩ := coalesce T hm z hz x y hx hy he
      have he : v = cut (n+1) x y := by
        funext s
        by_cases hs : s = ∅
        · simp [cut,hs,hv₀]
        · simp [cut,hs,hv' s (Finset.nonempty_iff_ne_empty.mpr hs)]
      unfold Rel
      rwa [← he]

end Face

/-- The inverse-limit implication of the Host–Kra–Maass theorem for
systems of order d, stated for a general class of finite stages.
The dimension n in this statement equals d+1. -/
def FiniteOrderInput (K : SystemClass) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), ForwardMinimal T →
      (∃ n : ℕ, 2 ≤ n ∧ ∀ x y, Face.Rel T n x y → x = y) → IsPro K X T

namespace FiniteOrderInput

variable {K : SystemClass}

/-- Quotient by the closed equivalence relation identified by n-cubes. -/
theorem quotient (h : FiniteOrderInput K) (X : Type) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [Nonempty X] (T : X ≃ₜ X)
    (hm : ForwardMinimal T) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (R : Y ≃ₜ Y) (π : X → Y), FactorMap T R π ∧ IsPro K Y R ∧
        ∀ x y, π x = π y ↔ Face.Rel T n x y := by
  let r := relation T hm n
  let π := Quotient.mk r
  let : MetrizableSpace (Quotient r) := continuous_quotient r (rel_closed T n)
  have hp : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
  let f := fun k : ℤ => Quotient.lift (s := r) (π ∘ (T ^ k : X ≃ₜ X))
    (fun _ _ he => Quotient.sound (show Face.Rel T n _ _ from
      Rel.invariant (show Face.Rel T n _ _ from he) k))
  have hf (k : ℤ) : Continuous (f k) :=
    hp.continuous_iff.mpr (hp.continuous.comp (T ^ k).continuous)
  have hf' (k : ℤ) : LeftInverse (f (-k)) (f k) := by
    intro z
    obtain ⟨x,rfl⟩ := hp.surjective z
    change π ((T ^ (-k)) ((T ^ k) x)) = π x
    rw [zpow_zpow_apply, neg_add_cancel]
    rfl
  let R : Quotient r ≃ₜ Quotient r := {
    toFun := f 1
    invFun := f (-1)
    left_inv := hf' 1
    right_inv := by simpa only [RightInverse,neg_neg] using hf' (-1)
    continuous_toFun := hf 1
    continuous_invFun := hf (-1)
  }
  have hmap : FactorMap T R π := by
    refine ⟨hp.continuous,hp.surjective,?_⟩
    intro x
    change π (T x) = π ((T ^ (1 : ℤ)) x)
    rw [zpow_one]
  have heq (x y) : π x = π y ↔ Rel T n x y := Quotient.eq
  refine ⟨Quotient r,inferInstance,inferInstance,inferInstance,R,π,hmap,?_,heq⟩
  let : Nonempty (Quotient r) := ⟨π (Classical.arbitrary X)⟩
  refine h _ R (hmap.minimal hm) ⟨n, hn, ?_⟩
  cases n with
  | zero => omega
  | succ n => exact quotient_order hmap hm (fun x y => (heq x y).mpr)

/-- If every finite-stage test agrees, the points are regionally
proximal at every finite order. -/
theorem structureInput (h : FiniteOrderInput K) (X : Type) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [Nonempty X] (T : X ≃ₜ X)
    (hm : ForwardMinimal T) (x y : X) (he : Same K T x y) :
    RegionallyProximalAllOrders T x y := by
  apply (all_rel_iff hm _ _).mp
  intro n hn
  obtain ⟨Y,t,c,m,R,π,hf,⟨A⟩,hker⟩ := h.quotient X T hm n hn
  apply (hker x y).mp
  apply A.separate
  intro i
  exact he {
    stage := A.stage i
    belongs := A.belongs i
    p := A.p i ∘ π
    map := ⟨(A.cont i).comp hf.cont,(A.onto i).comp hf.onto,
      fun z => (congrArg (A.p i) (hf.intertwine z)).trans (A.comm i (π z))⟩
  }

end FiniteOrderInput

end NilBohr
end

/-! ## PolyFiniteOrder -/

/-!
# Arithmetic tests from the structure theorem for systems of finite order

Use the quotients by the relations in consecutive cube dimensions. The
intersection of these relations is diagonal on an arithmetic system.
Consequently the system is the inverse limit of these quotients. If
the structure theorem presents each such quotient as a limit of members
of K, two applications of the cylinder argument suffice to find arithmetic
test sets inside individual members of K. This avoids any geometric
description of a polynomial orbit closure or of a joining.
-/

section
noncomputable section

namespace NilBohr.PolyFiniteOrder

open Set Function TopologicalSpace TopologicalReturnTimes TestFactor
open ProLimits NilSystems SizeSequences

variable {K : SystemClass} {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MetrizableSpace X] [Nonempty X] {T : X ≃ₜ X}

/-- The quotient factors are nested and identify precisely the pairs
regionally proximal at every order when taken together. -/
theorem quotients (h : FiniteOrderInput K) (hm : ForwardMinimal T) :
    ∃ A : ℕ → TestFactor (IsPro K) T, (∀ i, Refines (A (i+1)) (A i)) ∧
      ∀ x y, (∀ n, (A n).p x = (A n).p y) ↔ RegionallyProximalAllOrders T x y := by
  have hex (n : ℕ) : ∃ B : TestFactor (IsPro K) T,
      ∀ x y, B.p x = B.p y ↔ Face.Rel T (n+2) x y := by
    obtain ⟨Y,t,c,m,R,π,hf,hY,hker⟩ := h.quotient X T hm (n+2) (by omega)
    exact ⟨⟨{X := Y, T := R},hY,π,hf⟩,hker⟩
  choose A hA using hex
  refine ⟨A,?_,fun x y => ?_⟩
  · intro i x y he
    exact (hA i x y).mpr (((hA (i+1) x y).mp he).down (by omega))
  · rw [← Face.all_rel_iff hm x y]
    constructor
    · intro he n _
      exact ((hA n x y).mp (he n)).down (by omega)
    · intro he n
      exact (hA n x y).mpr (he (n+2) (by omega))

/-- An arithmetic system is an inverse limit of inverse limits of K-systems. -/
theorem arithmetic_pro (h : FiniteOrderInput K) (ha : ArithmeticSystem X T)
    (hm : ForwardMinimal T) : IsPro (IsPro K) X T := by
  obtain ⟨A,hA,hs⟩ := quotients h hm
  obtain ⟨P⟩ := tower A hA
  have ht := projectMap A
  refine ⟨{
    stage := P.stage
    belongs := P.belongs
    bond := P.bond
    bondCont := P.bondCont
    bondOnto := P.bondOnto
    bondComm := P.bondComm
    p := fun i => P.p i ∘ project A
    cont := fun i => (P.cont i).comp ht.cont
    comm := fun i x => (congrArg (P.p i) (ht.intertwine x)).trans (P.comm i _)
    compat := fun i x => P.compat i _
    separate := ?_
    realize := ?_
  }⟩
  · intro x y hxy
    have he : project A x = project A y := P.separate _ _ hxy
    exact PolySeparation.eq_of_regional ha hm
      ((hs x y).mp (fun i => congrFun (congrArg Subtype.val he) i))
  · intro f hf
    obtain ⟨z,hz⟩ := P.realize f hf
    obtain ⟨x,rfl⟩ := ht.onto z
    exact ⟨x,hz⟩

/-- A point return test in an inverse limit admits a smaller test at one stage. -/
theorem point_descend (h : HasPointModels (IsPro K)) : HasPointModels K := by
  intro m hm P ε hε
  obtain ⟨Y,t,c,b,n,R,⟨A⟩,hR,y,U,ho,hy,hs⟩ := h m hm P ε hε
  obtain ⟨i,V,hv,hz,hsub⟩ := A.cylinder y U ho hy
  refine ⟨(A.stage i).X,inferInstance,inferInstance,inferInstance,⟨A.p i y⟩,
    (A.stage i).T,A.belongs i,A.minimal hR i,A.p i y,V,hv,hz,?_⟩
  rintro d ⟨hd,hret⟩
  refine hs ⟨hd,hsub ?_⟩
  rw [mem_preimage,(A.comm i).iterate_right d y]
  exact hret

/-- A multiple return test in an inverse limit can be pushed to one stage
without increasing its length. -/
theorem multiple_descend (h : HasMultipleModels (IsPro K)) : HasMultipleModels K := by
  intro m hm P ε hε
  obtain ⟨Y,t,c,b,n,R,⟨A⟩,hR,U,ℓ,ho,⟨y,hy⟩,hℓ,hs⟩ := h m hm P ε hε
  obtain ⟨i,V,hv,hz,hsub⟩ := A.cylinder y U ho hy
  refine ⟨(A.stage i).X,inferInstance,inferInstance,inferInstance,⟨A.p i y⟩,
    (A.stage i).T,A.belongs i,A.minimal hR i,V,ℓ,hv,⟨_,hz⟩,hℓ,?_⟩
  rintro d ⟨hd,z,hret⟩
  obtain ⟨w,rfl⟩ := A.onto i z
  refine hs ⟨hd,w,fun j hj => hsub ?_⟩
  rw [mem_preimage,(A.comm i).iterate_right (j*d) w]
  exact hret j hj

theorem point_models (h : FiniteOrderInput K) : HasPointModels K := by
  apply point_descend
  apply point_descend
  intro m hm P ε hε
  obtain ⟨Y,t,c,b,n,R,ha,hR,hmodel⟩ :=
    ReverseModels.point_models arithmetic_orbit_input m hm P ε hε
  exact ⟨Y,t,c,b,n,R,arithmetic_pro h ha hR,hR,hmodel⟩

theorem multiple_models (h : FiniteOrderInput K) : HasMultipleModels K := by
  apply multiple_descend
  apply multiple_descend
  intro m hm P ε hε
  obtain ⟨Y,t,c,b,n,R,ha,hR,hmodel⟩ :=
    ReverseModels.multiple_models arithmetic_orbit_input m hm P ε hε
  exact ⟨Y,t,c,b,n,R,arithmetic_pro h ha hR,hR,hmodel⟩

/-- Proposition 4.2 from Theorem 4.1 and the finite-order structure input. -/
theorem proposition42 (h41 : Theorem41 IsNil) (h : FiniteOrderInput IsNil) (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  nil_proposition_4_2 h41 (point_models h) (multiple_models h) S

end NilBohr.PolyFiniteOrder
end
end

/-! ## MetricPairs -/

/-!
# The metric definition of higher regional proximality

For a compact metric space we identify the simultaneous-limit
formulation with the arbitrarily-small-distance formulation.
-/

section

namespace NilBohr

open Function Set FiberRecurrence Face

variable {X : Type} [MetricSpace X] [CompactSpace X]

/-- The usual metric formulation, with integer times and all nonempty
vertices required simultaneously. -/
def MetricRegionalPair (T : X ≃ₜ X) (x y : X) : Prop :=
  ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ u v : X, ∃ w : Fin n → ℤ,
    dist u x < ε ∧ dist v y < ε ∧ ∀ s : Finset (Fin n), s.Nonempty →
      dist ((T ^ (∑ i ∈ s, w i)) u) ((T ^ (∑ i ∈ s, w i)) v) < ε

theorem metricRegionalPair_iff (T : X ≃ₜ X) (x y : X) :
    MetricRegionalPair T x y ↔ RegionallyProximalAllOrders T x y := by
  have hbase (n : ℕ) (w : Fin n → ℤ) (u : X) : face T w (fun _ => u) ∅ = u := by
    change (T ^ (∑ i ∈ (∅ : Finset (Fin n)), w i)) u = u
    simp
  constructor
  · intro h n
    let B := {z : V n X × V n X | ∃ u v : X, ∃ w : Fin n → ℤ,
      z = (face T w (fun _ => u), face T w (fun _ => v))}
    let C := fun ε : {r : ℝ // 0 < r} => {z : V n X × V n X |
      z ∈ closure B ∧ dist (z.1 ∅) x ≤ ε.val ∧ dist (z.2 ∅) y ≤ ε.val ∧
        ∀ s : Finset (Fin n), s.Nonempty → dist (z.1 s) (z.2 s) ≤ ε.val}
    have hC (ε) : IsClosed (C ε) := by
      change IsClosed (closure B ∩ ({z : V n X × V n X | dist (z.1 ∅) x ≤ ε.val} ∩
        ({z : V n X × V n X | dist (z.2 ∅) y ≤ ε.val} ∩
        {z : V n X × V n X | ∀ s : Finset (Fin n), s.Nonempty → dist (z.1 s) (z.2 s) ≤ ε.val})))
      refine isClosed_closure.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact isClosed_le (((continuous_apply _).comp continuous_fst).dist continuous_const)
          continuous_const
      · exact isClosed_le (((continuous_apply _).comp continuous_snd).dist continuous_const)
          continuous_const
      · exact forall_closed fun s => forall_closed fun _ =>
          isClosed_le (((continuous_apply s).comp continuous_fst).dist
            ((continuous_apply s).comp continuous_snd)) continuous_const
    have hn (ε) : (C ε).Nonempty := by
      obtain ⟨u,v,w,hu,hv,hw⟩ := h n ε.val ε.prop
      refine ⟨(face T w (fun _ => u), face T w (fun _ => v)),
        subset_closure ⟨u,v,w,rfl⟩, ?_, ?_, fun s hs => (hw s hs).le⟩
      · simpa only [hbase] using hu.le
      · simpa only [hbase] using hv.le
    have hd : Directed (· ⊇ ·) C := by
      have hsub (ε δ) (hh : ε ≤ δ) : C ε ⊆ C δ :=
        fun _ hz => ⟨hz.1, hz.2.1.trans hh, hz.2.2.1.trans hh,
          fun s hs => (hz.2.2.2 s hs).trans hh⟩
      intro ε δ
      rcases le_total ε δ with hle | hle
      · exact ⟨ε,Subset.rfl,hsub _ _ hle⟩
      · exact ⟨δ,hsub _ _ hle,Subset.rfl⟩
    let : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, one_pos⟩⟩
    obtain ⟨⟨a,b⟩,hh⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      C hd hn (fun ε => (hC ε).isCompact) hC
    have hz := mem_iInter.mp hh
    exact ⟨a,b,eq_of_forall_dist_le fun ε he => (hz ⟨ε,he⟩).2.1,
      eq_of_forall_dist_le fun ε he => (hz ⟨ε,he⟩).2.2.1,
      fun s hs => eq_of_forall_dist_le fun ε he => (hz ⟨ε,he⟩).2.2.2 s hs,
      (hz ⟨1,one_pos⟩).1⟩
  · intro h n ε hε
    obtain ⟨a,b,hx,hy,he,hcl⟩ := h n
    let F := fun s : {s : Finset (Fin n) // s.Nonempty} =>
      {z : V n X × V n X | dist (z.1 s.val) (z.2 s.val) < ε}
    let U := {z : V n X × V n X | dist (z.1 ∅) x < ε} ∩
      {z : V n X × V n X | dist (z.2 ∅) y < ε} ∩ ⋂ s, F s
    have ho : IsOpen U := by
      refine IsOpen.inter (IsOpen.inter ?_ ?_) (isOpen_iInter_of_finite fun s => ?_)
      · exact isOpen_lt (((continuous_apply _).comp continuous_fst).dist continuous_const)
          continuous_const
      · exact isOpen_lt (((continuous_apply _).comp continuous_snd).dist continuous_const)
          continuous_const
      · exact isOpen_lt (((continuous_apply s.val).comp continuous_fst).dist
          ((continuous_apply s.val).comp continuous_snd)) continuous_const
    have hu : (a,b) ∈ U := by
      refine ⟨⟨?_,?_⟩,mem_iInter.mpr fun s => ?_⟩
      · change dist (a ∅) x < ε
        rwa [hx,dist_self]
      · change dist (b ∅) y < ε
        rwa [hy,dist_self]
      · change dist (a s.val) (b s.val) < ε
        rwa [he _ s.prop,dist_self]
    obtain ⟨_, ⟨⟨hu,hv⟩,hw⟩, u,v,w,rfl⟩ := mem_closure_iff.mp hcl U ho hu
    exact ⟨u,v,w,by simpa only [mem_ofPred_eq,hbase] using hu,
      by simpa only [mem_ofPred_eq,hbase] using hv,fun s hs => mem_iInter.mp hw ⟨s,hs⟩⟩

theorem MetricRegionalPair.finiteSumsTo {T : X ≃ₜ X} {x y : X}
    (h : MetricRegionalPair T x y) (hm : ForwardMinimal T) : FiniteSumsTo T x y :=
  (((metricRegionalPair_iff T x y).mp h).facePair hm).finiteSumsTo hm

end NilBohr
end

/-! ## ProductSize -/

/-!
# The size function on a finite product of unitriangular groups

The block sizes may be different. Minimization over the product lattice
separates into minimizations over its factors. In particular every
minimizing tuple is built from minimizing coordinates.
-/

section
noncomputable section
namespace NilBohr.MatrixProduct

open PolynomialRounding MatrixPolynomialOscillation
open SizeFunction (Unitriangular Lattice)

variable {m : ℕ} {n : Fin m → ℕ}

/-- The product group and its integral lattice in (3.2). -/
abbrev G (n : Fin m → ℕ) := ∀ s, Unitriangular (n s)
abbrev Γ (n : Fin m → ℕ) := ∀ s, Lattice (n s)
abbrev Coordinate (n : Fin m → ℕ) := Σ s, OffDiagonal (n s)

def ν (n : Fin m → ℕ) : ℕ := ∑ s, (n s).choose 2

theorem card_offDiagonal (d : ℕ) : Fintype.card (OffDiagonal d) = d.choose 2 := by
  rw [Fintype.card_subtype]
  simpa only [Fintype.card_fin] using Fintype.card_product_filter_lt (α := Fin d)

theorem card_coordinate (n : Fin m → ℕ) : Fintype.card (Coordinate n) = ν n := by
  simp only [Coordinate, Fintype.card_sigma, card_offDiagonal, ν]

def translate (A : G n) (C : Γ n) : G n :=
  fun s => ⟨(A s).val * (C s).val, unitUpper_mul _ _ (A s).property (C s).property.1⟩

def energy (A : G n) : ℝ := ∑ s, SizeFunction.energy (A s).val

def size (A : G n) : ℝ := ∑ s, SizeFunction.size (A s).val

theorem energy_coordinates (A : G n) :
    energy A = ∑ p : Coordinate n, ((A p.1).val p.2.val.1 p.2.val.2)^2 := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun s _ => SizeFunction.energy_eq_sum_strictUpper (A s).val

theorem size_le_energy (A : G n) (C : Γ n) : size A ≤ energy (translate A C) :=
  Finset.sum_le_sum fun s _ => SizeFunction.size_le (A s).val (C s)

theorem minimizing_iff (A : G n) (C : Γ n) :
    size A = energy (translate A C) ↔
      ∀ s, SizeFunction.size (A s).val = SizeFunction.energy ((A s).val * (C s).val) := by
  constructor
  · intro h s
    apply (SizeFunction.size_le (A s).val (C s)).eq_or_lt.resolve_right
    intro hs
    exact h.not_lt (Finset.sum_lt_sum
      (fun j _ => SizeFunction.size_le (A j).val (C j)) ⟨s, Finset.mem_univ _, hs⟩)
  · exact fun h => Finset.sum_congr rfl fun s _ => h s

theorem exists_minimizer (A : G n) : ∃ C : Γ n, size A = energy (translate A C) := by
  choose C hC using fun s => SizeFunction.exists_minimizer (A s).val (A s).property
  exact ⟨C, (minimizing_iff A C).mpr hC⟩

/-- Equation (3.15), including attainment of the infimum. -/
theorem isLeast_energy (A : G n) :
    IsLeast (Set.range fun C : Γ n => energy (translate A C)) (size A) := by
  obtain ⟨C, hC⟩ := exists_minimizer A
  exact ⟨⟨C,hC.symm⟩, by rintro _ ⟨B,rfl⟩; exact size_le_energy A B⟩

theorem continuous_size (n : Fin m → ℕ) : Continuous (size (n := n)) := by
  apply continuous_finsetSum
  intro s _
  exact SizeFunction.continuous_size.comp (continuous_apply s)

theorem size_bounds (A : G n) : 0 ≤ size A ∧ size A ≤ (ν n : ℝ) / 4 := by
  refine ⟨Finset.sum_nonneg fun s _ => SizeFunction.size_nonneg (A s).val, ?_⟩
  rw [ν, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro s _
  rw [← card_offDiagonal]
  exact SizeFunction.size_le_strictUpper_dimension_bound _ (A s).property

theorem size_translate (A : G n) (C : Γ n) : size (translate A C) = size A :=
  Finset.sum_congr rfl fun s _ => SizeFunction.size_mul_lattice (A s).val (C s)

/-- Every minimizer on a given compact family belongs to a fixed finite
product of sets of lattice corrections. -/
theorem finite_minimizers (K : Set (G n)) (hK : IsCompact K) :
    Set.Finite {C : Γ n | ∃ A ∈ K, size A = energy (translate A C)} := by
  let f (s : Fin m) (A : G n) := (A s).val
  have hc (s : Fin m) : Continuous (f s) := continuous_subtype_val.comp (continuous_apply s)
  have hu (s : Fin m) : ∀ A ∈ f s '' K, UnitUpper A := by
    rintro _ ⟨A, _, rfl⟩
    exact (A s).property
  have hf := Set.Finite.pi fun s =>
    SizeFunction.finite_all_minimizers_on_compact _ (hK.image (hc s)) (hu s)
  apply hf.subset
  rintro C ⟨A,hA,he⟩ s _
  exact ⟨f s A, Set.mem_image_of_mem (f s) hA, (minimizing_iff A C).mp he s⟩

end NilBohr.MatrixProduct
end
end

/-! ## ProductVariation -/

/-!
# Variation of the product size along polynomial curves

One cannot just add conclusions of nonconstancy on separate blocks.
For each fixed lattice translation, put the polynomials belonging to all
the blocks in a single sum of squares. Its top coefficient is positive.
-/

section
noncomputable section
namespace NilBohr.MatrixProduct

open Polynomial PolynomialRounding MatrixPolynomialOscillation

variable {m : ℕ} {n : Fin m → ℕ}

abbrev Curves (n : Fin m → ℕ) := ∀ s, Matrix (Fin (n s)) (Fin (n s)) ℝ[X]

def curve (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s)) (t : ℝ) : G n :=
  fun s => ⟨evalMat (Q s) t, unitUpper_evalMat _ (hQ s) t⟩

theorem continuous_curve (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s)) :
    Continuous (curve Q hQ) := by
  apply continuous_pi
  intro s
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (Q s i j).continuous

def translated_entry (Q : Curves n) (C : Γ n) (p : Coordinate n) : ℝ[X] :=
  (Q p.1 * constantMatrix (C p.1).val) p.2.val.1 p.2.val.2

def translated_energy (Q : Curves n) (C : Γ n) : ℝ[X] :=
  ∑ p : Coordinate n, (translated_entry Q C p)^2

theorem eval_translated_energy (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s)) (C : Γ n)
    (t : ℝ) : (translated_energy Q C).eval t = energy (translate (curve Q hQ t) C) := by
  rw [energy_coordinates, translated_energy, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Polynomial.eval_pow]
  change evalMat (Q p.1 * constantMatrix (C p.1).val) t p.2.val.1 p.2.val.2 ^ 2 =
    ((evalMat (Q p.1) t * (C p.1).val) p.2.val.1 p.2.val.2) ^ 2
  rw [evalMat_mul, evalMat_constantMatrix]

theorem translated_energy_positive_degree (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s))
    {u v : ℝ} (huv : curve Q hQ u ≠ curve Q hQ v) (C : Γ n) :
    0 < (translated_energy Q C).natDegree := by
  obtain ⟨s, hs⟩ := Function.ne_iff.mp huv
  have hne : evalMat (Q s) u ≠ evalMat (Q s) v := fun he => hs (Subtype.ext he)
  obtain ⟨i, j, hij, hpos⟩ := exists_pos_natDegree_mul_constant
    (Q s) (hQ s) (C s).val (C s).property.1 u v hne
  exact natDegree_sum_squares_pos Finset.univ (translated_entry Q C)
    ⟨⟨s, ⟨(i,j), hij⟩⟩, Finset.mem_univ _, hpos⟩

/-- Lemma 3.4 for an arbitrary finite product of unitriangular groups.
The witnesses of nonconstancy can be outside the specified interval. -/
theorem size_varies (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s))
    {u v : ℝ} (huv : curve Q hQ u ≠ curve Q hQ v) {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, size (curve Q hQ s) ≠ size (curve Q hQ t) := by
  classical
  have hf := finite_minimizers _ (isCompact_Icc.image (continuous_curve Q hQ)
    : IsCompact (curve Q hQ '' Set.Icc a b))
  have hsel (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ∃ C ∈ hf.toFinset, size (curve Q hQ t) = (translated_energy Q C).eval t := by
    obtain ⟨C,hC⟩ := exists_minimizer (curve Q hQ t)
    refine ⟨C, hf.mem_toFinset.mpr ⟨_, Set.mem_image_of_mem (curve Q hQ) ht, hC⟩, ?_⟩
    rw [eval_translated_energy Q hQ, hC]
  have hnon := finite_polynomial_selection_not_constant hf.toFinset (translated_energy Q)
    (fun C _ => translated_energy_positive_degree Q hQ huv C) a b hab
    (fun t => size (curve Q hQ t)) hsel
  by_contra! h
  exact hnon ⟨size (curve Q hQ a), fun t ht => h t ht a ⟨le_rfl, hab.le⟩⟩

end NilBohr.MatrixProduct
end
end

/-! ## ProductSampling -/

/-!
# Common sampling and confinement across all blocks

We apply compactness to the coefficient chart with one coordinate for
each strictly upper entry of each block. The shell is determined by the
sum of all block sizes, so the mesh threshold works for this single
coloring of the product.
-/

section
noncomputable section
namespace NilBohr.MatrixProduct

open Polynomial PolynomialRounding MatrixPolynomialOscillation
open ActualSizeColoring (matrixCoefficients coefficientCurve_matrixCoefficients
  matrixCoordinates coordinateMatrix_matrixCoordinates)

variable {m : ℕ} {n : Fin m → ℕ}

def point (x : Coordinate n → ℝ) : G n :=
  fun s => ⟨coordinateMatrix (fun i => x ⟨s,i⟩), unitUpper_coordinateMatrix _⟩

theorem point_injective : Function.Injective (point (n := n)) := by
  intro x y he
  funext ⟨s,i⟩
  have hh := congrArg Subtype.val (congrFun he s)
  change coordinateMatrix (fun u : OffDiagonal (n s) => x ⟨s,u⟩) =
    coordinateMatrix (fun u : OffDiagonal (n s) => y ⟨s,u⟩) at hh
  exact congrFun (coordinateMatrix_injective hh) i

theorem continuous_point (n : Fin m → ℕ) : Continuous (point (n := n)) := by
  apply continuous_pi
  intro s
  apply Continuous.subtype_mk
  have h : Continuous (fun x : Coordinate n → ℝ => fun u : OffDiagonal (n s) => x ⟨s,u⟩) :=
    continuous_pi fun u => continuous_apply (⟨s,u⟩ : Coordinate n)
  exact continuous_coordinateMatrix.comp h

def coordinateSize (x : Coordinate n → ℝ) := size (point x)

theorem continuous_coordinateSize (n : Fin m → ℕ) : Continuous (coordinateSize (n := n)) :=
  (continuous_size n).comp (continuous_point n)

theorem normalized_varies (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (a : Coordinate n → Fin (D + 1) → ℝ) (ha : a ∈ normalizedPolynomialCurves D ρ) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      coordinateSize (coefficientCurve D a u) ≠ coordinateSize (coefficientCurve D a v) := by
  let Q : Curves n := fun s => coefficientMatrix D (fun i => a ⟨s,i⟩)
  have hQ : ∀ s, UnitUpper (Q s) := fun _ => unitUpper_coordinateMatrix _
  have hcurve (t : ℝ) : curve Q hQ t = point (coefficientCurve D a t) := by
    funext s
    apply Subtype.ext
    exact evalMat_coefficientMatrix D (fun i => a ⟨s,i⟩) t
  have huv : curve Q hQ 0 ≠ curve Q hQ 1 := by
    rw [hcurve, hcurve]
    intro he
    have hnorm := ha.2
    rw [point_injective he, sub_self, norm_zero] at hnorm
    linarith
  simpa only [hcurve, coordinateSize] using size_varies Q hQ huv zero_lt_one

def entries (A : G n) (p : Coordinate n) : ℝ := (A p.1).val p.2.val.1 p.2.val.2

theorem point_entries (A : G n) : point (entries A) = A := by
  funext s
  apply Subtype.ext
  exact coordinateMatrix_matrixCoordinates _ (A s).property

def coeffs (D : ℕ) (Q : Curves n) (p : Coordinate n) :=
  matrixCoefficients D (Q p.1) p.2

def Degrees (Q : Curves n) (D : ℕ) : Prop :=
  ∀ s i j, i < j → (Q s i j).natDegree ≤ D

theorem coeffs_eval {D : ℕ} (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s))
    (hd : Degrees Q D) (t : ℝ) :
    coefficientCurve D (coeffs D Q) t = entries (curve Q hQ t) := by
  funext ⟨s,i⟩
  exact congrFun (coefficientCurve_matrixCoefficients D (Q s) (hd s) t) i

theorem coeffs_size {D : ℕ} (Q : Curves n) (hQ : ∀ s, UnitUpper (Q s))
    (hd : Degrees Q D) (t : ℝ) :
    coordinateSize (coefficientCurve D (coeffs D Q) t) = size (curve Q hQ t) := by
  rw [coordinateSize, coeffs_eval Q hQ hd, point_entries]

/-- Lemma 3.5 with the family (3.16) in the product group and the
actual size (3.15). The norm is the maximum absolute coordinate. -/
theorem uniform_sampling (n : Fin m → ℕ) (D r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ Q : Curves n, ∀ hQ : ∀ s, UnitUpper (Q s),
      Degrees Q D →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖entries (curve Q hQ t)‖ ≤ 1) →
      ‖entries (curve Q hQ 1) - entries (curve Q hQ 0)‖ = 1 / 4 →
      ∀ T : ℝ, T₀ ≤ T → ∀ c : ℕ, c < r →
        ∃ j : ℕ, j ≤ Nat.floor T ∧
          Int.floor (size (curve Q hQ ((j : ℝ) / T)) / h) % (r : ℤ) = c := by
  obtain ⟨h,hh,T₀,hT,hs⟩ := normalized_family_uniform_sampling D (1/4) coordinateSize
    (continuous_coordinateSize n) (normalized_varies D _ (by norm_num)) r hr
  refine ⟨h, hh, T₀, hT, ?_⟩
  intro Q hQ hd hb he T hT' c hc
  have hmem : coeffs D Q ∈ normalizedPolynomialCurves D (1/4) := by
    constructor
    · simpa only [coeffs_eval Q hQ hd] using hb
    · rw [coeffs_eval Q hQ hd, coeffs_eval Q hQ hd, he]
  simpa only [coeffs_size Q hQ hd] using hs (coeffs D Q) hmem T hT' c hc

/-- The common real-interval bound and the resulting coefficient bound
used after the auxiliary van der Waerden step. -/
theorem coefficient_bound (n : Fin m → ℕ) (D r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ Q : Curves n, ∀ hQ : ∀ s, UnitUpper (Q s), Degrees Q D → ∀ J : ℝ, 0 < J →
        (∀ k : ℕ, k < M → ∀ s i j, i < j → |evalMat (Q s) k i j| ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (size (curve Q hQ j) / h) % (r : ℤ) ≠ c) →
          ∀ s i j, i < j → ∀ w : ℕ, 0 < w → (Q s i j).natDegree ≤ w →
            |(Q s i j).coeff w| ≤
              ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4) / J ^ w := by
  obtain ⟨h, hh, M, hM, hconf⟩ := polynomial_curve_confinement_from_omitted_color
    D (1/4) (by norm_num) (by norm_num) coordinateSize (continuous_coordinateSize n)
    (normalized_varies D _ (by norm_num)) r hr
  refine ⟨h, hh, M, hM, ?_⟩
  intro Q hQ hd J hJ hs c hc ho s i j hij w hw hdw
  have hs' : ∀ k : ℕ, k < M → ‖coefficientCurve D (coeffs D Q) k‖ ≤ 1 / 2 := by
    intro k hk
    rw [coeffs_eval Q hQ hd]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    intro p
    exact hs k hk p.1 p.2.val.1 p.2.val.2 p.2.property
  have ho' : ∀ j : ℕ, j ≤ Nat.floor J →
      Int.floor (coordinateSize (coefficientCurve D (coeffs D Q) j) / h) % (r : ℤ) ≠ c := by
    simpa only [coeffs_size Q hQ hd] using ho
  apply abs_coeff_le_of_bounded_interval (Q s i j) w hdw hw J (3 / 4) hJ
  intro t ht
  have hb := hconf (coeffs D Q) J hs' c hc ho' t ht
  rw [coeffs_eval Q hQ hd, show (1/2 : ℝ) + 1/4 = 3/4 by norm_num] at hb
  exact (norm_le_pi_norm (entries (curve Q hQ t)) ⟨s, ⟨(i,j),hij⟩⟩).trans hb

end NilBohr.MatrixProduct
end
end

/-! ## PaperDilation -/

/-! # Proposition 3.7 with the parameters in (3.23) and (3.25) -/

section
noncomputable section

namespace NilBohr.PaperDilation

open Polynomial Matrix WeightedMatrices PolynomialRounding
open ActualSizeColoring BoundedStepRounding SizeFunction SharpMatrixApproximation

variable {n : ℕ}

/-- The dilation in (3.23). -/
def dilation (D W : ℕ) : ℕ :=
  D.factorial * (Finset.Icc 1 W).lcm id

theorem dilation_pos (D W : ℕ) : 0 < dilation D W := by
  refine Nat.mul_pos (Nat.factorial_pos _) (Nat.pos_of_ne_zero ?_)
  rw [Finset.lcm_ne_zero_iff]
  intro x hx
  exact Nat.ne_of_gt (Finset.mem_Icc.mp hx).1

theorem clears (D W q : ℕ) (hq : 0 < q) (hqW : q ≤ W) :
    ∃ z : ℕ, D.factorial ∣ z ∧ z * q = dilation D W := by
  have hd : q ∣ (Finset.Icc 1 W).lcm id :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hq, hqW⟩)
  obtain ⟨t, ht⟩ := hd
  refine ⟨D.factorial * t, dvd_mul_right _ _, ?_⟩
  rw [dilation, ht, Nat.mul_assoc, Nat.mul_comm t q]

/-- For arbitrary fixed dimension the threshold is exactly 4W + 2.
Both W and the shell width are independent of the coefficients. -/
theorem proposition_3_7 (D r : ℕ) (hr : 1 ≤ r) :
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
              (2 * (dilation D W : ℝ)) ^ (a j - a i) / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨h, hh, M, hM, hcoeff⟩ :=
    actual_size_polynomial_matrix_coefficient_bound (n := n) D r hr
  obtain ⟨W, hW, hround⟩ := bounded_step_polynomial_rounding (n := n) D M hM
  let L := dilation D W
  refine ⟨W, hW, h, hh, ?_⟩
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨b, q, hb, hq, hqW, _, C, Q, hC, hQ, hdC, hdQ, hiC, hprod,
      hsamples, hsize, _⟩ := hround a ha.monotone hD A hA hdA
  let J := (k - 1 - b) / q
  obtain ⟨hJ, hlength, hindex⟩ := full_interval_bounds W k b q hk hb hq hqW
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hQdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D := by
    intro i j hij
    exact (hdQ i j).trans (hD i j hij)
  have homitQ : ∀ j : ℕ, j ≤ Nat.floor (J : ℝ) →
      Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c := by
    intro j hj
    have hjJ : j ≤ J := by simpa using hj
    have heq : size (evalMat Q (j : ℝ)) = size (evalMat A ((b + q * j : ℕ) : ℝ)) := by
      simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hsize (j : ℤ)
    rw [heq]
    exact homit (b + q * j) (hindex j hjJ)
  have hbound : ∀ i j, i < j → |extract a Q i j| ≤
      ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
        ((a j - a i).factorial : ℝ)) * (3 / 4) / (J : ℝ) ^ (a j - a i) := by
    intro i j hij
    exact hcoeff Q hQ hQdeg J hJR hsamples c hc homitQ i j hij (a j - a i)
      (Nat.sub_pos_of_lt (ha hij)) (hdQ i j)
  obtain ⟨z, hzdiv, hzq⟩ := clears D W q hq hqW.le
  have hzqR : (z : ℝ) * (q : ℝ) = (L : ℝ) := by exact_mod_cast hzq
  have hDall : ∀ i j, a j - a i ≤ D := by
    intro i j
    by_cases hij : i < j
    · exact hD i j hij
    · have hji := ha.monotone (le_of_not_gt hij)
      omega
  let γ := dilate a (z : ℝ) (extract a C)
  let E := dilate a (z : ℝ) (extract a Q)
  refine ⟨γ, E,
    LeadingCoefficientControl.unitUpper_dilate a _ _
      (LeadingCoefficientControl.unitUpper_extract a C hC),
    LeadingCoefficientControl.dilate_extract_integral a C hdC hiC D z hDall hzdiv,
    LeadingCoefficientControl.unitUpper_dilate a _ _
      (LeadingCoefficientControl.unitUpper_extract a Q hQ), ?_, ?_⟩
  · have heq := LeadingCoefficientControl.extracted_factorization a ha.monotone
      A C Q hA.1 hC.1 hdA hdC (b : ℝ) (q : ℝ) (z : ℝ)
      (by exact_mod_cast (Nat.ne_of_gt hq)) hprod
    simpa only [hzqR] using heq
  · intro i j hij
    exact sharp_dilated_decay k J q z L (a j - a i) (by omega) hJ hlength hzq
      (extract a Q i j)
      (((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
        ((a j - a i).factorial : ℝ)) * (3 / 4)) (by positivity) (hbound i j hij)

end NilBohr.PaperDilation
end
end

/-! ## ProductRounding -/

/-!
# Simultaneous box rounding for a finite product

All blocks use the same arithmetic progression. The centered half-open
box gives exactly the number of colors preceding (3.23), without endpoint bins.
-/

section
noncomputable section
namespace NilBohr.MatrixProduct

open Polynomial PolynomialRounding WeightedMatrices CanonicalRepresentative
open BoundedStepRounding BoxProgression MatrixPolynomialOscillation

variable {m : ℕ} {n : Fin m → ℕ}

abbrev Weights (n : Fin m → ℕ) := ∀ s, Fin (n s) → ℕ

/-- Lemma 3.2, with a common width and possibly different lower
endpoints on all the strictly upper coordinates of all the blocks. -/
theorem rounding_of_common_box (a : Weights n) (ha : ∀ s, Monotone (a s)) (D M : ℕ)
    (hD : ∀ s i j, i < j → a s j - a s i ≤ D) (hM : D + 2 ≤ M)
    (A : Curves n) (hA : ∀ s, UnitUpper (A s)) (hdA : ∀ s, DegreeBound (a s) (A s))
    (lo : Coordinate n → ℝ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (hsmall : (2 : ℝ) ^ (D + 1) * ξ < 1)
    (hbox : ∀ s i j (hij : i < j), ∀ t : ℕ, t < M →
      PaperMatrix.rep (A s) (hA s) t i j ∈
        Set.Icc (lo ⟨s,⟨(i,j),hij⟩⟩) (lo ⟨s,⟨(i,j),hij⟩⟩ + ξ)) :
    ∃ C Q : Curves n,
      (∀ s, UnitUpper (C s)) ∧ (∀ s, UnitUpper (Q s)) ∧
      (∀ s, DegreeBound (a s) (C s)) ∧ (∀ s, DegreeBound (a s) (Q s)) ∧
      (∀ s, IntegerValued (C s)) ∧ (∀ s, A s * C s = Q s) ∧
      (∀ s, ∀ t : ℕ, t < M → evalMat (Q s) t = PaperMatrix.rep (A s) (hA s) t) ∧
      ∀ s i j, IsIntegralReal (((a s j - a s i).factorial : ℝ) *
        (C s i j).coeff (a s j - a s i)) := by
  let lower (s : Fin m) : Matrix (Fin (n s)) (Fin (n s)) ℝ :=
    fun i j => if h : i < j then lo ⟨s,⟨(i,j),h⟩⟩ else 0
  choose C Q hC hQ hdC hdQ hiC hprod hm hfac using fun s =>
    PaperMatrix.rounding_of_common_box (a s) (ha s) D M (hD s) hM (A s) (hA s) (hdA s)
      (lower s) ξ hξ hsmall (by
        intro i j hij t ht
        simpa only [lower, dite_eq_left hij] using hbox s i j hij t ht)
  exact ⟨C,Q,hC,hQ,hdC,hdQ,hiC,hprod,hm,hfac⟩

theorem rep_mem {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ[X])
    (hA : UnitUpper A) (t : ℝ) (i j : Fin d) (hij : i < j) :
    PaperMatrix.rep A hA t i j ∈ Set.Ico (-(1/2 : ℝ)) (1/2) := by
  have hb := canonicalRep_mem_box (evalMat A t) (fun _ _ => -(1/2 : ℝ))
    (unitUpper_evalMat A hA t) i j hij
  change -(1/2 : ℝ) ≤ PaperMatrix.rep A hA t i j ∧
    PaperMatrix.rep A hA t i j < -(1/2 : ℝ) + 1 at hb
  exact ⟨hb.1, by linarith [hb.2]⟩

theorem rep_affine {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ[X]) (hA : UnitUpper A)
    (b q t : ℝ) : PaperMatrix.rep (affine A b q) (unitUpper_affine A hA b q) t =
    PaperMatrix.rep A hA (b + q * t) := by
  have hc (B C : Matrix (Fin d) (Fin d) ℝ) (hB : UnitUpper B) (hC : UnitUpper C)
      (he : B = C) : canonicalRep B (fun _ _ => -(1/2 : ℝ)) hB =
        canonicalRep C (fun _ _ => -(1/2 : ℝ)) hC := by subst C; rfl
  exact hc _ _ _ _ (evalMat_affine A b q t)

theorem card_boxes (n : Fin m → ℕ) (D : ℕ) :
    Fintype.card (Coordinate n → Fin (2 ^ (D + 3))) = 2 ^ ((D + 3) * ν n) := by
  classical
  rw [Fintype.card_fun, Fintype.card_fin, card_coordinate, pow_mul]

/-- A single small box along a bounded arithmetic progression of times. -/
theorem product_box (n : Fin m → ℕ) (P M : ℕ) (hP : 0 < P) (hM : 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∀ R : ℕ → Coordinate n → ℝ,
      (∀ k i, R k i ∈ Set.Ico (-(1/2 : ℝ)) (1/2)) →
      ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
        ∃ lo : Coordinate n → ℝ, ∀ k : ℕ, k < M → ∀ i,
          R (b + k * q) i ∈ Set.Icc (lo i) (lo i + 1 / (P : ℝ)) := by
  classical
  obtain ⟨W,hW,hmono⟩ := finite_vanDerWaerden (Coordinate n → Fin P) M (by omega)
  refine ⟨W,hW,?_⟩
  intro R hR
  have hPR : 0 < (P : ℝ) := by exact_mod_cast hP
  let color : ℕ → Coordinate n → Fin P := fun k i =>
    ⟨Nat.floor ((P : ℝ) * (R k i + 1/2)), by
      apply (Nat.floor_lt (mul_nonneg hPR.le (by linarith [(hR k i).1]))).mpr
      nlinarith [(hR k i).2]⟩
  obtain ⟨b,q,hq,hend,hconstant⟩ := hmono color
  have hqle : q ≤ (M - 1) * q := by
    calc
      q = 1 * q := by simp
      _ ≤ (M - 1) * q := Nat.mul_le_mul_right q (by omega)
  refine ⟨b,q,by omega,hq,by omega,hend,(fun i => ((color b i).val : ℝ) / P - 1/2),?_⟩
  intro k hk i
  have hindex := congrArg (fun f : Coordinate n → Fin P => (f i).val) (hconstant k hk)
  have hri := hR (b+k*q) i
  have hb := boxIndex_interval P hP (R (b+k*q) i) (abs_le.mpr ⟨hri.1,hri.2.le⟩)
  change R (b + k * q) i ∈ Set.Icc
    (((color (b + k * q) i).val : ℝ) / P - 1 / 2)
    (((color (b + k * q) i).val : ℝ) / P - 1 / 2 + 1 / P) at hb
  simpa only [hindex] using hb

end NilBohr.MatrixProduct
end
end

/-! ## ProductAlgebra -/

/-!
# Weighted polynomial maps on the product group

Successive differences of a strictly increasing list give the
adjacent weights of each block. Their partial sums telescope, so the
weight of position (i,j) is a(j) − a(i).
-/

section
noncomputable section
namespace NilBohr.MatrixProduct

open Polynomial PolynomialRounding WeightedMatrices CanonicalRepresentative
open WeightedInverse MatrixPolynomialOscillation LeadingCoefficientControl

variable {m : ℕ} {n : Fin m → ℕ}

def H (a : Weights n) : Set (Curves n) :=
  {A | (∀ s, UnitUpper (A s)) ∧ (∀ s, DegreeBound (a s) (A s))}

def mul (A B : G n) : G n :=
  fun s => ⟨(A s).val * (B s).val, unitUpper_mul _ _ (A s).property (B s).property⟩

def δ (a : Weights n) (u : ℝ) (B : G n) : G n :=
  fun s => ⟨dilate (a s) u (B s).val, unitUpper_dilate _ _ _ (B s).property⟩

def τ (a : Weights n) (A : Curves n) (hA : A ∈ H a) : G n :=
  fun s => ⟨extract (a s) (A s), unitUpper_extract _ _ (hA.1 s)⟩

def reparam (A : Curves n) (b q : ℝ) : Curves n := fun s => affine (A s) b q

theorem mul_mem {a : Weights n} (ha : ∀ s, Monotone (a s))
    {A B : Curves n} (hA : A ∈ H a) (hB : B ∈ H a) : A * B ∈ H a :=
  ⟨fun s => unitUpper_mul _ _ (hA.1 s) (hB.1 s),
    fun s => degreeBound_mul _ (ha s) _ _ (hA.1 s).1 (hB.1 s).1 (hA.2 s) (hB.2 s)⟩

theorem inverse_mem {a : Weights n} (ha : ∀ s, Monotone (a s))
    {A : Curves n} (hA : A ∈ H a) : ∃ B ∈ H a, A * B = 1 ∧ B * A = 1 := by
  choose B hB hdB hr hl using fun s =>
    polynomial_inverse_closed _ (ha s) _ (hA.1 s) (hA.2 s)
  exact ⟨B,⟨hB,hdB⟩,funext hr,funext hl⟩

theorem reparam_mem {a : Weights n} {A : Curves n} (hA : A ∈ H a) (b q : ℝ) :
    reparam A b q ∈ H a :=
  ⟨fun s => unitUpper_affine _ (hA.1 s) b q,
    fun s => degreeBound_affine _ _ (hA.2 s) b q⟩

theorem dilation_automorphism (a : Weights n) (ha : ∀ s, Monotone (a s))
    (u : ℝ) (hu : u ≠ 0) :
    Function.Bijective (δ a u) ∧ ∀ A B : G n, δ a u (mul A B) = mul (δ a u A) (δ a u B) := by
  have left : Function.LeftInverse (δ a u⁻¹) (δ a u) :=
    fun A => funext fun s => Subtype.ext (dilate_inv _ _ hu (A s).val)
  have right : Function.RightInverse (δ a u⁻¹) (δ a u) :=
    fun A => funext fun s => Subtype.ext
      ((PaperMatrix.dilation_automorphism _ (ha s) u hu).2.2.2 (A s).val)
  exact ⟨⟨left.injective,right.surjective⟩, fun A B => funext fun s =>
    Subtype.ext (dilate_mul _ (ha s) u _ _ (A s).property.1 (B s).property.1)⟩

/-- The two identities of (3.5). -/
theorem tau_mul {a : Weights n} (ha : ∀ s, Monotone (a s))
    {A B : Curves n} (hA : A ∈ H a) (hB : B ∈ H a) :
    τ a (A * B) (mul_mem ha hA hB) = mul (τ a A hA) (τ a B hB) :=
  funext fun s => Subtype.ext
    (extract_mul _ (ha s) _ _ (hA.1 s).1 (hB.1 s).1 (hA.2 s) (hB.2 s))

theorem tau_reparam {a : Weights n} {A : Curves n} (hA : A ∈ H a)
    (b q : ℝ) (hq : q ≠ 0) :
    τ a (reparam A b q) (reparam_mem hA b q) = δ a q (τ a A hA) :=
  funext fun s => Subtype.ext (extract_affine _ _ (hA.2 s) b q hq)

def constCurve (A : G n) : Curves n := fun s => constantMatrix (A s).val

theorem const_mem (a : Weights n) (A : G n) : constCurve A ∈ H a := by
  refine ⟨fun s => unitUpper_constantMatrix _ (A s).property, ?_⟩
  intro s i j
  simp [constCurve,constantMatrix]

theorem tau_constant (a : Weights n) (ha : ∀ s, StrictMono (a s))
    (A : G n) : ∀ s, (τ a (constCurve A) (const_mem a A) s).val = 1 :=
  fun s => extract_constant _ (ha s) _ (A s).property.1 (A s).property.2

/-- The simultaneous canonical representative in §3.3. -/
def correction (A : G n) : Γ n := fun s =>
  let h := chosenCorrection_spec (A s).val (fun _ _ => -(1/2 : ℝ)) (A s).property
  ⟨_,h.1,h.2.1⟩

def rep (A : G n) : G n := translate A (correction A)

def Centered (A : G n) : Prop := ∀ p, entries A p ∈ Set.Ico (-(1/2 : ℝ)) (1/2)

theorem centered_iff (A : G n) :
    Centered A ↔ ∀ s, InUnitBox (fun _ _ => -(1/2 : ℝ)) (A s).val := by
  have he : -(1/2 : ℝ) + 1 = 1/2 := by norm_num
  constructor
  · intro h s i j hij
    rw [he]
    exact h ⟨s,⟨(i,j),hij⟩⟩
  · rintro h ⟨s,⟨⟨i,j⟩,hij⟩⟩
    simpa only [he,entries] using h s i j hij

theorem centered_rep (A : G n) : Centered (rep A) :=
  (centered_iff _).mpr fun s => canonicalRep_mem_box _ _ (A s).property

theorem unique_correction (A : G n) : ∃! C : Γ n, Centered (translate A C) := by
  refine ⟨correction A,centered_rep A,?_⟩
  intro C hC
  funext s
  exact Subtype.ext (canonical_correction_unique _ _ _ _ (A s).property
    (C s).property.1 (correction A s).property.1
    (C s).property.2 (correction A s).property.2
    ((centered_iff _).mp hC s) ((centered_iff _).mp (centered_rep A) s))

theorem rep_translate (A : G n) (C : Γ n) : rep (translate A C) = rep A :=
  funext fun s => Subtype.ext (canonicalRep_mul_lattice _ _ (fun _ _ => -(1/2 : ℝ))
    (A s).property (C s).property.1 (C s).property.2)

end NilBohr.MatrixProduct
end
end

/-! ## ProductSharp -/

/-!
# Proposition 3.7 on the full product

The same shell coloring, affine reparametrization and clearing factor
work for every coordinate, including across different block sizes.
-/

section
noncomputable section
namespace NilBohr.MatrixProduct

open Polynomial PolynomialRounding WeightedMatrices CanonicalRepresentative
open BoundedStepRounding MatrixPolynomialOscillation SharpMatrixApproximation
open PaperDilation (dilation clears)

variable {m : ℕ} {n : Fin m → ℕ}

/-- One affine change and one product lattice lift. -/
theorem bounded_step (n : Fin m → ℕ) (D M : ℕ) (hM : D + 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧
      ∀ a : Weights n, (∀ s, Monotone (a s)) → (∀ s i j, i < j → a s j - a s i ≤ D) →
      ∀ A : Curves n, ∀ hA : ∀ s, UnitUpper (A s), (∀ s, DegreeBound (a s) (A s)) →
        ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
          ∃ C Q : Curves n, (∀ s, UnitUpper (C s)) ∧ ∃ hQ : ∀ s, UnitUpper (Q s),
            (∀ s, DegreeBound (a s) (C s)) ∧ (∀ s, DegreeBound (a s) (Q s)) ∧
            (∀ s, IntegerValued (C s)) ∧ (∀ s, affine (A s) b q * C s = Q s) ∧
            (∀ k : ℕ, k < M → ∀ s i j, i < j → |evalMat (Q s) k i j| ≤ 1 / 2) ∧
            ∀ z : ℤ, size (curve Q hQ z) = size (curve A hA ((b : ℝ) + q * z)) := by
  let P : ℕ := 2 ^ (D + 3)
  have hP : 0 < P := by positivity
  obtain ⟨W,hW,hextract⟩ := product_box n P M hP (by omega)
  refine ⟨W,hW,?_⟩
  intro a ha hD A hA hdA
  let R (k : ℕ) (p : Coordinate n) :=
    PaperMatrix.rep (A p.1) (hA p.1) k p.2.val.1 p.2.val.2
  obtain ⟨b,q,hb,hq,hqW,hend,lo,hbox⟩ := hextract R
    (fun k p => rep_mem _ _ k _ _ p.2.property)
  let A' : Curves n := fun s => affine (A s) b q
  have hA' : ∀ s, UnitUpper (A' s) := fun s => unitUpper_affine _ (hA s) _ _
  have hsmall : (2 : ℝ) ^ (D + 1) * (1 / (P : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one (by exact_mod_cast hP)]
    simp only [P, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  obtain ⟨C,Q,hC,hQ,hdC,hdQ,hiC,hprod,hm,_⟩ :=
    rounding_of_common_box a ha D M hD hM A' hA'
      (fun s => degreeBound_affine _ _ (hdA s) _ _) lo (1 / (P : ℝ))
      (by positivity) hsmall (by
        intro s i j hij k hk
        have h := hbox k hk ⟨s,⟨(i,j),hij⟩⟩
        change PaperMatrix.rep (affine (A s) b q) (unitUpper_affine _ (hA s) _ _) k i j ∈ _
        rw [rep_affine]
        simpa only [R,Nat.cast_add,Nat.cast_mul,mul_comm (q : ℝ) (k : ℝ)] using h)
  refine ⟨b,q,hb,hq,hqW,hend,C,Q,hC,hQ,hdC,hdQ,hiC,hprod,?_,?_⟩
  · intro k hk s i j hij
    rw [hm s k hk]
    have h := rep_mem _ (hA' s) k i j hij
    exact abs_le.mpr ⟨h.1,h.2.le⟩
  · intro z
    apply Finset.sum_congr rfl
    intro s _
    change SizeFunction.size (evalMat (Q s) z) =
      SizeFunction.size (evalMat (A s) ((b : ℝ) + q * z))
    rw [← hprod s, evalMat_mul]
    let hlat : SizeFunction.Lattice (n s) :=
      ⟨evalMat (C s) z, unitUpper_evalMat _ (hC s) z, hiC s z⟩
    rw [show evalMat (C s) (z : ℝ) = hlat.val from rfl, SizeFunction.size_mul_lattice]
    exact congrArg SizeFunction.size (evalMat_affine _ _ _ _)

/-- Proposition 3.7, including the exact dilation, threshold and constants. -/
theorem proposition_3_7 (n : Fin m → ℕ) (D r : ℕ) (hr : 1 ≤ r) :
    ∃ W : ℕ, 0 < W ∧ 0 < dilation D W ∧ ∃ h > (0 : ℝ),
      ∀ a : Weights n, (∀ s, StrictMono (a s)) → (∀ s i j, i < j → a s j - a s i ≤ D) →
      ∀ A : Curves n, ∀ hA : ∀ s, UnitUpper (A s), (∀ s, DegreeBound (a s) (A s)) →
      ∀ k : ℕ, 4 * W + 2 ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (curve A hA j) / h) % (r : ℤ) ≠ c) →
      ∃ γ : Γ n, ∃ E : G n,
        (∀ s, dilate (a s) (dilation D W : ℝ) (extract (a s) (A s)) * (γ s).val =
          (E s).val) ∧
        ∀ s i j, i < j → let w := a s j - a s i; |(E s).val i j| ≤
            (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)) *
              (2 * (dilation D W : ℝ)) ^ w / (k : ℝ) ^ w := by
  obtain ⟨h,hh,M,hM,hcoeff⟩ := coefficient_bound n D r hr
  obtain ⟨W,hW,hround⟩ := bounded_step n D M hM
  let L := dilation D W
  refine ⟨W,hW,PaperDilation.dilation_pos _ _,h,hh,?_⟩
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨b,q,hb,hq,hqW,_,C,Q,hC,hQ,hdC,hdQ,hiC,hprod,hsamples,hsize⟩ :=
    hround a (fun s => (ha s).monotone) hD A hA hdA
  let J := (k - 1 - b) / q
  obtain ⟨hJ,hlength,hindex⟩ := full_interval_bounds W k b q hk hb hq hqW
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hQdeg : Degrees Q D := fun s i j hij => (hdQ s i j).trans (hD s i j hij)
  have homitQ : ∀ j : ℕ, j ≤ Nat.floor (J : ℝ) →
      Int.floor (size (curve Q hQ j) / h) % (r : ℤ) ≠ c := by
    intro j hj
    have hjJ : j ≤ J := by simpa using hj
    have heq : size (curve Q hQ j) = size (curve A hA ((b + q * j : ℕ) : ℝ)) := by
      simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hsize (j : ℤ)
    rw [heq]
    exact homit (b + q * j) (hindex j hjJ)
  obtain ⟨z,hzdiv,hzq⟩ := clears D W q hq hqW.le
  have hzqR : (z : ℝ) * (q : ℝ) = (L : ℝ) := by exact_mod_cast hzq
  have hDall : ∀ s i j, a s j - a s i ≤ D := by
    intro s i j
    by_cases hij : i < j
    · exact hD s i j hij
    · have hji := (ha s).monotone (le_of_not_gt hij)
      omega
  let γ : Γ n := fun s => ⟨dilate (a s) z (extract (a s) (C s)),
    LeadingCoefficientControl.unitUpper_dilate _ _ _
      (LeadingCoefficientControl.unitUpper_extract _ _ (hC s)),
    LeadingCoefficientControl.dilate_extract_integral _ _ (hdC s) (hiC s) D z (hDall s) hzdiv⟩
  let E : G n := fun s => ⟨dilate (a s) z (extract (a s) (Q s)),
    LeadingCoefficientControl.unitUpper_dilate _ _ _
      (LeadingCoefficientControl.unitUpper_extract _ _ (hQ s))⟩
  refine ⟨γ,E,?_,?_⟩
  · intro s
    have heq := LeadingCoefficientControl.extracted_factorization (a s) (ha s).monotone
      (A s) (C s) (Q s) (hA s).1 (hC s).1 (hdA s) (hdC s) (b : ℝ) (q : ℝ) (z : ℝ)
      (by exact_mod_cast (Nat.ne_of_gt hq)) (hprod s)
    simpa only [hzqR] using heq
  · intro s i j hij
    let w := a s j - a s i
    have hbound := hcoeff Q hQ hQdeg J hJR hsamples c hc homitQ s i j hij w
      (Nat.sub_pos_of_lt (ha s hij)) (hdQ s i j)
    exact sharp_dilated_decay k J q z L w (by omega) hJ hlength hzq
      (extract (a s) (Q s) i j)
      (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)) (by positivity) hbound

end NilBohr.MatrixProduct
end
end

/-! ## Paper -/

/-! # The remaining implications of Section 4

All geometric inputs are ordinary arguments. In this route the
finite-order structure theorem is used only in the direction from
single-vertex rigidity to an inverse limit. This suffices for the reverse
implications of Proposition 4.2 as well as for Theorem 4.3.
-/

section
namespace NilBohr.Paper

open TopologicalSpace ProLimits NilSystems TopologicalReturnTimes

/-- Theorem 4.1 under the geometric orbit-coordinate hypothesis. -/
theorem theorem_4_1 (coord : CoordinateInput)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X) (hT : IsNil X T) (hm : ForwardMinimal T)
    (x : X) (U : Set X) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP, ∃ ε : ℝ,
      0 < ε ∧ specialNeighborhood P ε ⊆ returnTimes T x U :=
  V4.theorem41 coord X T hT hm x U ho hx

/-- Proposition 4.2 for countable towers of Lie nilsystems. -/
theorem proposition_4_2 (coord : CoordinateInput) (order : FiniteOrderInput IsNil)
    (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  PolyFiniteOrder.proposition42 (V4.theorem41 coord) order S

/-- Theorem 4.3 uses only the finite-order structure implication. -/
theorem theorem_4_3 (order : FiniteOrderInput IsNil)
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [Nonempty X] (T : X ≃ₜ X) (R : Y ≃ₜ Y) (π : X → Y)
    (hm : ForwardMinimal T) (h : MaximalProFactor IsNil T R π)
    (U : Set X) (ho : IsOpen U) (ℓ : ℕ) :
    ¬ PiecewiseSyndetic (multipleReturns R (interior (π '' U)) ℓ \ multipleReturns T U ℓ) :=
  V4.theorem43 order.structureInput T R π hm h U ho ℓ

/-- A direct topological route to the disproof. It suffices that
minimal systems of finite order have presentations by arithmetic systems. -/
theorem arithmetic_criterion (order : FiniteOrderInput ArithmeticSystem) :
    CubeSeparation ArithmeticSystem := by
  intro X _ _ _ _ T hm x y he
  exact ((order.structureInput X T hm x y he).facePair hm).finiteSumsTo hm

/-- Theorem 1.7(ii). Combining with (i) gives an equivalence. -/
theorem theorem_1_7_ii (coord : CoordinateInput) (order : FiniteOrderInput IsNil)
    {S : Set ℕ} (hs : PiecewiseSyndetic S) :
    TwoLarge S ↔ NilBohrRecurrent S :=
  ⟨Theorems.twoLarge_nilBohrRecurrent, V4.theorem17ii coord order.structureInput hs⟩

/-- Corollary 4.5, with the two structural premises displayed. -/
theorem corollary_4_5 (coord : CoordinateInput) (order : FiniteOrderInput IsNil) :
    ∃ S : Set ℕ, TwoLarge S ∧ ¬ RLarge S 3 :=
  V4.corollary45 coord order.structureInput

theorem partition_failure (coord : CoordinateInput) (order : FiniteOrderInput IsNil) :
    ∃ A B : Set ℕ, Disjoint A B ∧ TwoLarge (A ∪ B) ∧ ¬ TwoLarge A ∧ ¬ TwoLarge B :=
  V4.not_partition_regular coord order.structureInput

end NilBohr.Paper
end

/-! ## PolyMaximal -/

/-!
# The maximal factor with arithmetic return sets

A canonical quotient by regional proximality of all orders is obtained as
a tower of the finite-order quotients. Its universal property and the
finite-sums description of its fibres follow from the two structural
hypotheses used in Proposition 4.2. This construction retains both levels
of inverse limits, so a separate flattening theorem for nilsystems is
unnecessary.
-/

section
noncomputable section

namespace NilBohr

open Set Function TopologicalSpace TestFactor
open ProLimits NilSystems SizeSequences

variable {K : SystemClass} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y} {x y : X}

/-- Finite sums witnessing visits survive projection to any factor. -/
theorem FiniteSumsTo.factor (hs : FiniteSumsTo T x y) (hf : FactorMap T R π) :
    FiniteSumsTo R (π x) (π y) := by
  intro U ho hy n
  obtain ⟨w,hw,hw'⟩ := hs (π ⁻¹' U) (ho.preimage hf.cont) hy n
  refine ⟨w,hw,fun I hI => ?_⟩
  rw [← hf.intertwine.iterate_right]
  exact hw' I hI

namespace PolyFiniteOrder

/-- A factor whose system has arithmetic point returns identifies each
pair related by finite-sums visits. -/
theorem same_of_sums (h41 : Theorem41 K) (hm : ForwardMinimal T)
    (hs : FiniteSumsTo T x y) : Same K T x y := by
  intro A
  let : Nonempty A.stage.X := ⟨A.p x⟩
  exact PolySeparation.eq_of_finite_sums (h41 _ _ A.belongs (A.map.minimal hm))
    (hs.factor A.map)

variable [CompactSpace X] [MetrizableSpace X] [Nonempty X]

/-- Equivalence of the geometric and arithmetic return properties, with
two successive limits on the geometric side. -/
theorem arithmetic_iff (h41 : Theorem41 K) (h : FiniteOrderInput K)
    (hm : ForwardMinimal T) : ArithmeticSystem X T ↔ IsPro (IsPro K) X T :=
  ⟨fun ha => arithmetic_pro h ha hm,
    fun hp => pro_theorem41_iff.mpr (pro_theorem41_iff.mpr h41) X T hp hm⟩

theorem same_iff_regional (h41 : Theorem41 K) (h : FiniteOrderInput K)
    (hm : ForwardMinimal T) : Same K T x y ↔ RegionallyProximalAllOrders T x y :=
  ⟨h.structureInput X T hm x y,fun hr =>
    same_of_sums h41 hm ((hr.facePair hm).finiteSumsTo hm)⟩

theorem same_iff_sums (h41 : Theorem41 K) (h : FiniteOrderInput K)
    (hm : ForwardMinimal T) : Same K T x y ↔ FiniteSumsTo T x y :=
  ⟨fun he => ((h.structureInput X T hm x y he).facePair hm).finiteSumsTo hm,
    same_of_sums h41 hm⟩

/-- Existence of the maximal factor in the class of two-level limits. -/
theorem maximal (h41 : Theorem41 K) (h : FiniteOrderInput K) : HasMaximalFactors (IsPro K) := by
  intro Z _ _ _ _ Q hm
  obtain ⟨A,hA,hs⟩ := quotients h hm
  refine ⟨Image A,inferInstance,inferInstance,inferInstance,action A,project A,
    universal A ?_ (tower A hA)⟩
  intro u v he
  exact same_of_sums (pro_theorem41_iff.mpr h41) hm
    ((((hs u v).mp he).facePair hm).finiteSumsTo hm)

/-- Any maximal two-level limit factor has exactly the finite-sums
pairs as fibres. -/
theorem kernel (h41 : Theorem41 K) (h : FiniteOrderInput K)
    [CompactSpace Y] [MetrizableSpace Y] (hm : ForwardMinimal T)
    (hf : MaximalProFactor (IsPro K) T R π) :
    π x = π y ↔ FiniteSumsTo T x y := by
  constructor
  · intro he
    apply (same_iff_sums h41 h hm).mp
    intro B
    obtain ⟨g,_,hg⟩ := hf.maximal _ B.stage.T B.p B.map (isPro_of_mem (isPro_of_mem B.belongs))
    rw [hg,comp_apply,comp_apply,he]
  · intro hs
    let : Nonempty Y := ⟨π x⟩
    exact PolySeparation.eq_of_finite_sums
      ((arithmetic_iff h41 h (hf.toFactorMap.minimal hm)).mpr hf.pro)
      (hs.factor hf.toFactorMap)

theorem characteristic (h41 : Theorem41 K) (h : FiniteOrderInput K) :
    Characteristic (IsPro K) := by
  intro Z W _ _ _ _ _ _ _ Q P f hm hf
  exact (fiber_of_sums (T := Q) (π := f) fun _ _ =>
    (kernel h41 h hm hf).mp).linearLifting hm hf.cont hf.onto

end PolyFiniteOrder

end NilBohr
end
end
