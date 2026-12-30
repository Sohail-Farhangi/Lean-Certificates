module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! # Sharp s-nice recurrence without the van der Corput property

Standalone Lean proof for arXiv:2611.28496v2. The statement vocabulary
is at the beginning. Search for namespace Certified for the 30 review targets.
The source and adaptations are distributed under Apache-2.0; see NOTICE.
-/

@[expose] public section

/-! ## Sharp.Statements -/

/-! # Self-contained manuscript vocabulary -/

section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

/-! All definitions used by the submission targets are collected here.
This file imports only Mathlib; in particular it has no access to the proofs. -/

namespace Paper

abbrev Circle := AddCircle (1 : ℝ)

def fourierCoeff (μ : Measure Circle) (r : ℤ) : ℂ :=
  ∫ x, fourier (-r) x ∂μ

def limitCorr {X : Type} [MeasurableSpace X] (R : Set ℕ) (μ : Measure X) (T : X ≃ᵐ X)
    (A : Set X) : ℝ :=
  limsup (fun r => μ.real (A ∩ (T : X → X)^[r] '' A)) (atTop ⊓ 𝓟 R)

def nicely (R : Set ℕ) (s : ℝ) : Prop :=
  R.Infinite ∧
    ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
      [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ →
        ∀ A : Set X, MeasurableSet A → 0 < μ.real A → μ.real A ^ s ≤ limitCorr R μ T A

def strongly (R : Set ℕ) : Prop :=
  R.Infinite ∧
    ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
      [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ →
        ∀ A : Set X, MeasurableSet A → 0 < μ.real A → 0 < limitCorr R μ T A

def vdc (R : Set ℕ) : Prop :=
  ∀ μ : Measure Circle, IsProbabilityMeasure μ →
    (∀ r ∈ R, fourierCoeff μ r = 0) → μ {0} = 0

def sharp (R : Set ℕ) (s : ℝ) : Prop :=
  0 ∉ R ∧ (∀ t : ℝ, nicely R t ↔ s ≤ t) ∧ ¬ vdc R ∧
    ∃ μ : ProbabilityMeasure Circle, μ.toMeasure.map (fun x => -x) = μ.toMeasure ∧
      (∀ r ∈ R, fourierCoeff μ r = 0) ∧ μ.toMeasure.real {0} = (s-2)/(2*(s-1))

/-! ### Boolean cube and its two averaging operators -/

abbrev V (n : ℕ) := Fin n → ZMod 2

section
variable {n : ℕ}

def distance (x y : V n) := #{i | x i ≠ y i}
def weight (x : V n) := #{i | x i ≠ 0}
def density (B : Finset (V n)) : ℝ := (#B : ℝ) / 2^n
def pairs (B : Finset (V n)) (d : ℕ) := (B ×ˢ B).filter fun z => distance z.1 z.2 = d
def probability (B : Finset (V n)) (d : ℕ) : ℝ :=
  (#(pairs B d) : ℝ) / (2^n * (n.choose d : ℝ))
def noise (ρ : ℝ) (f : V n → ℝ) (x : V n) : ℝ :=
  ∑ z : V n, (∏ i, if z i = 0 then (1+ρ)/2 else (1-ρ)/2) * f (x+z)
def sphere (d : ℕ) (f : V n → ℝ) (x : V n) : ℝ :=
  ∑ z : V n, (if weight z = d then 1/(n.choose d:ℝ) else 0) * f (x+z)
def bracket (f g : V n → ℝ) := (∑ x, f x * g x) / 2^n
def normP (p : ℝ) (f : V n → ℝ) : ℝ := ((∑ x, f x ^ p) / 2^n) ^ p⁻¹
def norm2 (f : V n → ℝ) : ℝ := √(bracket f f)
def errorOp (d : ℕ) (f : V n → ℝ) (x : V n) :=
  (sphere d f x + sphere (d+1) f x)/2 - noise (1 - 2*(d:ℝ)/n) f x
def eigen (n d k : ℕ) : ℝ :=
  ((1 - Polynomial.X : Polynomial ℝ)^k * (1 + Polynomial.X)^(n-k)).coeff d / n.choose d

end

/-! ### Inputs and quantities in Sections 2 and 3 -/

structure GoodBlock where
  n : ℕ
  d : ℕ
  p : ℝ
  ε : ℝ
  dp : 0 < d
  dn : d < n
  even : Even d
  big : 2 < p
  radius : (d:ℝ) = (1-1/p)*n
  error : 0 < ε
  bound : ∀ B : Finset (V n), 2 ^ (1-p) * density B ^ p - ε ≤ probability B d

def peak {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (T : Y → Y) (A : Set Y)
    (D : Finset ℕ) (hD : D.Nonempty) :=
  D.sup' hD fun r => ν.real (A ∩ T^[r] ⁻¹' A)

structure Primes (n : ℕ) where
  q : Fin n → ℕ
  prime : ∀ i, Nat.Prime (q i)
  big : ∀ i, 2 < q i
  inj : Function.Injective q

def modulus {n : ℕ} (m : Primes n) := ∏ i, m.q i
def W {n : ℕ} (m : Primes n) : ℝ := ∑ i, 1/(1+Real.cos (π/m.q i))
def D {n : ℕ} (m : Primes n) (d : ℕ) : Set ℕ :=
  {r | 0 < r ∧ r < modulus m ∧
    (∀ i, (r:ℤ) ≡ 0 [ZMOD m.q i] ∨ (r:ℤ) ≡ 1 [ZMOD m.q i] ∨ (r:ℤ) ≡ -1 [ZMOD m.q i]) ∧
    #{i | ¬(r:ℤ) ≡ 0 [ZMOD m.q i]} = d}

def polynomial (L : ℕ) (a : ℤ → ℝ) (x : Circle) : ℝ :=
  (∑ k ∈ Finset.Icc (-(L:ℤ)) L, (a k:ℂ) * fourier k x).re
def coeff (P : Circle → ℝ) (r : ℤ) : ℂ :=
  ∫ x, fourier (-r) x * (P x : ℂ) ∂AddCircle.haarAddCircle
def regular (L : ℕ) (a : ℤ → ℝ) : Prop :=
  (∀ k, a (-k) = a k) ∧ a 0 = 1 ∧ ∀ x, 0 < polynomial L a x

def stage (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ) (m : ℕ) : Measure Circle :=
  AddCircle.haarAddCircle.withDensity fun x => ENNReal.ofReal
    (∏ j ∈ range m, polynomial (L j) (a j) ((H j : ℤ) • x))

def expansion (L H : ℕ → ℕ) (k : ℤ) (e : ℕ → ℤ) : Prop :=
  (∀ j, (e j).natAbs ≤ L j) ∧
    ∃ m, (∀ j, m ≤ j → e j = 0) ∧ (∑ j ∈ range m, e j * (H j : ℤ)) = k

/-! ### The Gaussian input and the group formulation in Appendix B -/

def positiveDefinite {G : Type} [AddGroup G] (c : G → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (v : I → G), (Matrix.of (fun i j => c (v i - v j))).PosSemidef

def acts {G X : Type} [AddGroup G] [MeasurableSpace X]
    (μ : Measure X) (T : G → X → X) : Prop :=
  (∀ x, T 0 x = x) ∧ (∀ g h x, T (g+h) x = T g (T h x)) ∧
    ∀ g, MeasurePreserving (T g) μ μ

abbrev G₂ := ℕ →₀ ZMod 2
abbrev Dual₂ := ℕ → ZMod 2

def char₂ (g : G₂) (ω : Dual₂) : ℝ :=
  if (g.sum fun j a => a * ω j) = 0 then 1 else -1

def nice₂ (R : Set G₂) (s : ℝ) : Prop :=
  R.Infinite ∧
    ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
      [IsProbabilityMeasure μ] (T : G₂ → X → X), acts μ T →
        ∀ A : Set X, MeasurableSet A → 0 < μ.real A →
          μ.real A ^ s ≤ limsup (fun g => μ.real (A ∩ T g ⁻¹' A)) (cofinite ⊓ 𝓟 R)

def vdc₂ (R : Set G₂) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : G₂ → X → X), acts μ T →
      ∀ f : X → ℂ, MemLp f ∞ μ →
        (∀ g ∈ R, (∫ x, f (T g x) * conj (f x) ∂μ) = 0) → (∫ x, f x ∂μ) = 0

def sharp₂ (R : Set G₂) (s : ℝ) : Prop :=
  0 ∉ R ∧ (∀ t : ℝ, nice₂ R t ↔ s ≤ t) ∧ ¬ vdc₂ R ∧
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X)
      (μ : Measure X) (_ : IsProbabilityMeasure μ) (T : G₂ → X → X) (f : X → ℝ),
        acts μ T ∧ MemLp f ∞ μ ∧ MemLp f 2 μ ∧ eLpNorm f 2 μ = 1 ∧
        (∫ x, f x ∂μ) = √((s-2)/(2*(s-1))) ∧ 0 < (∫ x, f x ∂μ) ∧
        ∀ g ∈ R, (∫ x, f (T g x) * f x ∂μ) = 0

end Paper

end Sharp
end
end

/-! ## Sharp.Cube -/

/-! # The Boolean cube and normalized averages -/

section

noncomputable section
open Finset Real

namespace Sharp

abbrev Bit := ZMod 2
abbrev Cube (n : ℕ) := Fin n → Bit

variable {n : ℕ}

theorem cases_bit (x : Bit) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ a : Bit, a = 0 ∨ a = 1) x

@[simp] theorem bit_double (x : Bit) : x + x = 0 :=
  (by decide : ∀ a : Bit, a + a = 0) x

@[simp] theorem cube_double (x : Cube n) : x + x = 0 := by
  funext i
  exact bit_double _

theorem sum_bit {R : Type*} [AddCommMonoid R] (f : Bit → R) :
    ∑ b, f b = f 0 + f 1 := by
  rw [show (univ : Finset Bit) = {0, 1} by decide]
  simp

def cons (b : Bit) (x : Cube n) : Cube (n+1) :=
  Fin.cons (α := fun _ => Bit) b x

@[simp] theorem cons_zero (b : Bit) (x : Cube n) : cons b x 0 = b := Fin.cons_zero ..
@[simp] theorem cons_succ (b : Bit) (x : Cube n) (i : Fin n) : cons b x i.succ = x i :=
  Fin.cons_succ ..

theorem sum_cons {R : Type*} [AddCommMonoid R] (f : Cube (n+1) → R) :
    ∑ x, f x = (∑ y : Cube n, f (cons 0 y)) + ∑ y : Cube n, f (cons 1 y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bit)) f, Fintype.sum_prod_type,
    sum_bit]
  rfl

theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube, Bit, ZMod.card]

def wt (x : Cube n) := #{i | x i ≠ 0}
def distH (x y : Cube n) := wt (x+y)
def avg (f : Cube n → ℝ) := (∑ x, f x) / 2^n
def dot (f g : Cube n → ℝ) := avg (fun x => f x * g x)

theorem avg_cons (f : Cube (n+1) → ℝ) :
    avg f = (avg (fun x : Cube n => f (cons 0 x)) + avg (fun x : Cube n => f (cons 1 x)))/2 := by
  unfold avg
  rw [sum_cons, pow_succ]
  ring


theorem cons_add (b c : Bit) (x y : Cube n) :
    cons b x + cons c y = cons (b+c) (x+y) := by
  funext i
  cases i using Fin.cases <;> simp

theorem avg_zero_dim (f : Cube 0 → ℝ) : avg f = f 0 := by
  rw [avg, Fintype.sum_unique, pow_zero, div_one]
  exact congrArg f (Subsingleton.elim _ _)

theorem avg_const (c : ℝ) : avg (fun _ : Cube n => c) = c := by
  simp only [avg, sum_const, card_univ, card_cube, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

theorem avg_linear (a b : ℝ) (f g : Cube n → ℝ) :
    avg (fun x => a*f x + b*g x) = a*avg f + b*avg g := by
  simp only [avg, sum_add_distrib, ← mul_sum]
  ring

theorem wt_le (x : Cube n) : wt x ≤ n := by
  exact (card_filter_le _ _).trans (by simp)

theorem distH_eq (x y : Cube n) : distH x y = #{i | x i ≠ y i} := by
  have h : ∀ a b : Bit, a+b ≠ 0 ↔ a ≠ b := by decide
  simp [distH, wt, h]

theorem wt_eq_zero {x : Cube n} : wt x = 0 ↔ x = 0 := by
  rw [wt, card_eq_zero, filter_eq_empty_iff]
  simp [funext_iff]

end Sharp
end
end

/-! ## Sharp.Walsh -/

/-! # Walsh analysis on the Boolean cube -/

section

noncomputable section
open Finset Real

namespace Sharp

variable {n : ℕ}

def sgn (a : Bit) : ℝ := if a = 0 then 1 else -1

@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] theorem sgn_one : sgn 1 = -1 := by simp [sgn]

theorem sgn_add (a b : Bit) : sgn (a+b) = sgn a * sgn b := by
  rcases cases_bit a with rfl|rfl <;> rcases cases_bit b with rfl|rfl <;> simp

theorem abs_sgn (a : Bit) : |sgn a| = 1 := by
  rcases cases_bit a with rfl|rfl <;> simp

def wal (s x : Cube n) := ∏ i, sgn (s i * x i)

theorem wal_comm (s x : Cube n) : wal s x = wal x s := by
  simp only [wal, mul_comm]

@[simp] theorem wal_zero (s : Cube n) : wal s 0 = 1 := by simp [wal]
@[simp] theorem zero_wal (s : Cube n) : wal 0 s = 1 := by simp [wal]

theorem wal_add (s x y : Cube n) : wal s (x+y) = wal s x * wal s y := by
  simp only [wal, Pi.add_apply, mul_add, sgn_add, prod_mul_distrib]

theorem wal_abs (s x : Cube n) : |wal s x| = 1 := by
  simp [wal, abs_prod, abs_sgn]

theorem cube_prod_sum (x : Cube n) (f : Bit → Bit → ℝ) :
    ∑ z : Cube n, ∏ i, f (x i) (z i) = ∏ i, (f (x i) 0 + f (x i) 1) := by
  rw [← Fintype.prod_sum (fun i b => f (x i) b)]
  simp only [sum_bit]


theorem wal_sum (s : Cube n) :
    ∑ z : Cube n, wal s z = if s = 0 then (2 : ℝ)^n else 0 := by
  rw [show (∑ z, wal s z) = ∏ i, (sgn (s i * 0) + sgn (s i * 1)) from
    cube_prod_sum s (fun i b => sgn (i*b))]
  split
  · subst s
    simp [one_add_one_eq_two]
  next h =>
    have h' : ∃ i, s i ≠ 0 := by
      by_contra! e
      exact h (funext e)
    obtain ⟨i, hi⟩ := h'
    apply prod_eq_zero (mem_univ i)
    simp [(cases_bit _).resolve_left hi]

theorem wal_orth (x y : Cube n) :
    ∑ s, wal s x * wal s y = if x = y then (2 : ℝ)^n else 0 := by
  have h : x+y = 0 ↔ x = y := by
    constructor
    · intro e
      have h' := congrArg (· + y) e
      simpa [add_assoc] using h'
    · rintro rfl
      simp
  simp_rw [← wal_add, fun s => wal_comm s (x+y)]
  simp only [wal_sum, h]

def coeff (f : Cube n → ℝ) (s : Cube n) := dot f (wal s)

theorem inversion (f : Cube n → ℝ) (x : Cube n) :
    ∑ s, coeff f s * wal s x = f x := by
  simp only [coeff, dot, avg, div_mul_eq_mul_div, sum_mul, sum_div, mul_assoc]
  rw [sum_comm]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum, wal_orth]
  simp [mul_ite]

theorem dot_expand (f g : Cube n → ℝ) :
    dot f g = ∑ s, coeff f s * coeff g s := by
  calc
    _ = (∑ x, (∑ s, coeff f s * wal s x) * g x) / 2^n := by
      simp only [inversion, dot, avg]
    _ = _ := by
      simp_rw [sum_mul]
      rw [sum_comm]
      simp only [coeff, dot, avg, sum_div, ← mul_div_assoc, mul_sum, sum_mul,
        div_mul_eq_mul_div]
      simp only [mul_comm, mul_left_comm, mul_assoc]


theorem parseval_cube (f : Cube n → ℝ) : dot f f = ∑ s, (coeff f s)^2 := by
  simp only [dot_expand f f, sq]

def conv (w f : Cube n → ℝ) (x : Cube n) : ℝ := ∑ z, w z * f (x+z)

theorem conv_coeff (w f : Cube n → ℝ) (s : Cube n) :
    coeff (conv w f) s = (∑ z, w z * wal s z) * coeff f s := by
  have h (z : Cube n) :
      (∑ x, w z * f (x+z) * wal s x) = w z * wal s z * ∑ x, f x * wal s x := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ ?_
    intro x
    change _ = w z * wal s z * (f (x+z) * wal s (x+z))
    have hsq : wal s z * wal s z = 1 := by rw [← wal_add, cube_double, wal_zero]
    rw [wal_add]
    linear_combination -w z * f (x+z) * wal s x * hsq
  simp only [coeff, dot, avg, conv, sum_mul]
  rw [sum_comm]
  simp_rw [h]
  rw [← sum_mul, mul_div_assoc, sum_mul]

end Sharp
end
end

/-! ## Sharp.Sphere -/

/-! # Krawtchouk polynomials and adjacent degrees -/

section

noncomputable section
open Finset Real

namespace Sharp

open Polynomial

/-- Generating polynomial for degree k. -/
def Kpol (n k : ℕ) : ℝ[X] := (1 - X)^k * (1+X)^(n-k)

/-- Eigenvalue of the normalized distance-d average in degree k. -/
def lam (n d k : ℕ) : ℝ := (Kpol n k).coeff d / n.choose d

def rho (n d : ℕ) : ℝ := 1 - 2 * (d:ℝ) / n

theorem lam_zero {n d : ℕ} (hd : d ≤ n) : lam n d 0 = 1 := by
  have h : (n.choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hd).ne'
  simp [lam, Kpol, coeff_one_add_X_pow, h]

lemma coeff_deriv_X (P : ℝ[X]) (d : ℕ) :
    (X * derivative P).coeff d = d * P.coeff d := by
  cases d with
  | zero => simp
  | succ d => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private lemma poly_rec (k m : ℕ) :
    C (↑(k+1+(m+1) : ℕ) : ℝ) * ((1-X)^(k+1) * (1+X)^(m+1)) -
      C 2 * (X * derivative ((1-X)^(k+1) * (1+X)^(m+1))) =
    C (↑(k+1 : ℕ) : ℝ) * ((1-X)^k * (1+X)^(m+2)) +
    C (↑(m+1 : ℕ) : ℝ) * ((1-X)^(k+2) * (1+X)^m) := by
  simp only [derivative_mul, derivative_pow, derivative_sub,
    derivative_one, derivative_X, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    map_add, map_one, map_ofNat]
  ring

theorem lam_one {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) :
    lam n d 1 = rho n d := by
  have he : C (n:ℝ) * Kpol n 0 - C 2 * (X * derivative (Kpol n 0)) =
      C (n:ℝ) * Kpol n 1 := by
    unfold Kpol
    rw [pow_zero, one_mul, Nat.sub_zero, pow_one, derivative_pow,
      derivative_add, derivative_one, zero_add, derivative_X, mul_one]
    have hp : (1+X : ℝ[X])^n = (1+X)^(n-1) * (1+X) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hp, map_ofNat]
    ring
  have hh := congrArg (fun P : ℝ[X] => P.coeff d) he
  simp only [coeff_sub, coeff_C_mul, coeff_deriv_X] at hh
  have h0 := lam_zero hd
  have hnd : 0 < (n.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold lam at h0 ⊢
  unfold rho
  field_simp at h0 ⊢
  nlinarith


theorem lam_rec {n d k : ℕ} (hk : k+2 ≤ n) (hd : d ≤ n) :
    lam n d (k+2) - rho n d * lam n d (k+1) =
      ((k:ℝ)+1) / n * (lam n d (k+2) - lam n d k) := by
  obtain ⟨m,hm⟩ : ∃ m, n = k+1+(m+1) := ⟨n-(k+2),by omega⟩
  subst n
  have hh := congrArg (fun P : ℝ[X] => P.coeff d) (poly_rec k m)
  simp only [coeff_sub, coeff_C_mul, coeff_add, coeff_deriv_X] at hh
  have a : k+1+(m+1)-(k+2) = m := by omega
  have b : k+1+(m+1)-(k+1) = m+1 := by omega
  have c : k+1+(m+1)-k = m+2 := by omega
  have e : (0:ℝ) < ((k+1+(m+1)).choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
  unfold lam Kpol rho
  rw [a,b,c]
  field_simp
  push_cast at hh ⊢
  linarith only [hh]

theorem abs_rho_le {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) : |rho n d| ≤ 1 := by
  have a : (0:ℝ) < n := by exact_mod_cast hn
  have b : (d:ℝ) ≤ n := by exact_mod_cast hd
  unfold rho
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem lam_low {n d : ℕ} (hn : 0 < n) (hd : d ≤ n)
    (hb : ∀ k ≤ n, |lam n d k| ≤ 1) :
    ∀ k ≤ n, |lam n d k - (rho n d)^k| ≤ (k:ℝ)*(k-1:ℕ)/n := by
  intro k
  induction k with
  | zero => simp [lam_zero hd]
  | succ k ih =>
    intro hk
    cases k with
    | zero => simp [lam_one hn hd]
    | succ k =>
      have eq : lam n d (k+2) - rho n d ^ (k+2) =
          ((k:ℝ)+1) / n * (lam n d (k+2) - lam n d k) +
          rho n d * (lam n d (k+1) - rho n d^(k+1)) := by
        rw [← lam_rec hk hd, pow_succ _ (k+1)]
        ring
      rw [eq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((k:ℝ)+1)/n), abs_mul]
      have e : |lam n d (k+2) - lam n d k| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [hb (k+2) hk, hb k (by omega)])
      refine (add_le_add (mul_le_mul_of_nonneg_left e (by positivity))
        (mul_le_mul (abs_rho_le hn hd) (ih (by omega)) (abs_nonneg _) zero_le_one)).trans ?_
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      apply le_of_eq
      ring

end Sharp
end
end

/-! ## Sharp.Scalar -/

/-! # The two-point inequality in Appendix A -/

section

noncomputable section

open Real Set

namespace Sharp

private theorem ratio_aux {q t : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) :
    (1 + q*t) * (1+t)^(-q) ≤ (1-q*t) * (1-t)^(-q) := by
  let G (x : ℝ) := q * (log (1+x) - log (1-x)) -
      (log (1 + q*x) - log (1-q*x))
  have der (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt G (q * (1 / (1+x) - (-1) / (1-x)) -
        (q / (1+q*x) - (-q) / (1-q*x))) x := by
    have a := hx.1
    have b := hx.2.trans_lt ht'
    have d : q*x < 1 := (mul_le_of_le_one_left a hq').trans_lt b
    have e := hasDerivAt_id' x
    have f := e.const_mul q
    have h := ((((e.const_add 1).log (by dsimp; positivity)).sub
      ((e.const_sub 1).log (by dsimp; linarith))).const_mul q).sub
      (((f.const_add 1).log (by dsimp; positivity)).sub
        ((f.const_sub 1).log (by dsimp; linarith)))
    simpa only [G, mul_one] using! h
  have inc : MonotoneOn G (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (der x hx).continuousAt.continuousWithinAt)
      (fun x hx => (der x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x h
    have hx : x ∈ Icc 0 t := interior_subset h
    have a := hx.1
    have b := hx.2.trans_lt ht'
    have d : q*x < 1 := (mul_le_of_le_one_left a hq').trans_lt b
    rw [(der x hx).deriv]
    have e : 0 < 1 - x := by linarith
    have f : 0 < 1 - q*x := by linarith
    field_simp
    nlinarith [show 0 ≤ q * x^2 * (1-q^2) by
      have : 0 ≤ 1-q^2 := by nlinarith
      positivity]
  have h := inc (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht⟩)
    (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩) ht
  have a : 0 < 1-t := by linarith
  have b : 0 < 1-q*t := sub_pos.mpr ((mul_le_of_le_one_left ht hq').trans_lt ht')
  simp only [G, add_zero, sub_zero, mul_zero, log_one] at h
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul b.ne' (by positivity), log_rpow (by positivity), log_rpow a]
  linarith


/-- Appendix A, scalar estimate. The endpoint t=1 is included. -/
theorem scalar_bound {p t : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (((1+t)^p + (1-t)^p) / 2) ^ (2/p) ≤ 1 - (1-p)*t^2 := by
  let q := 1-p
  have hq : 0 ≤ q := sub_nonneg.mpr hp'
  have hq' : q < 1 := by dsimp [q]; linarith
  let f (x : ℝ) := ((1+x)^p + (1-x)^p)/2
  let g (x : ℝ) := 1 - q * x^2
  let F (x : ℝ) := log (f x) - p/2 * log (g x)
  have fp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < f x := by
    have a := hx.1
    have b := sub_nonneg.mpr hx.2
    unfold f
    positivity
  have gp (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < g x := by
    have h : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    exact sub_pos.mpr ((mul_le_of_le_one_right hq h).trans_lt hq')
  have der (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      HasDerivAt F (((p*(1+x)^(p-1) + (-p)*(1-x)^(p-1))/2) / f x -
        p/2 * ((-(q*(2*x)))/g x)) x := by
    have ha := interior_subset hx
    rw [interior_Icc] at hx
    have a := hx.1
    have b := hx.2
    have e := hasDerivAt_id' x
    have ef : HasDerivAt f ((p*(1+x)^(p-1) + (-p)*(1-x)^(p-1))/2) x := by
      have h := (((e.const_add 1).rpow_const (p:=p) (.inl (by dsimp; positivity))).add
        ((e.const_sub 1).rpow_const (p:=p) (.inl (by dsimp; linarith)))).div_const 2
      simpa only [f, one_mul, neg_mul] using! h
    have eg : HasDerivAt g (-(q*(2*x))) x := by
      simpa [g] using (((e.pow 2).const_mul q).const_sub 1)
    exact (ef.log (fp x ha).ne').sub ((eg.log (gp x ha).ne').const_mul _)
  have cf : Continuous f := by
    have h : Continuous (fun u : ℝ => u^p) := continuous_rpow_const hp.le
    exact ((h.comp (continuous_const.add continuous_id')).add
      (h.comp (continuous_const.sub continuous_id'))).div_const _
  have cg : Continuous g := by unfold g; fun_prop
  have anti : AntitoneOn F (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => ((cf.continuousAt.log (fp x hx).ne').sub
        ((cg.continuousAt.log (gp x hx).ne').const_mul _)).continuousWithinAt)
      (fun x hx => (der x hx).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(der x hx).deriv]
    have a := fp x (interior_subset hx)
    have b := gp x (interior_subset hx)
    rw [interior_Icc] at hx
    have h := ratio_aux hq hq'.le hx.1.le hx.2
    rw [show -q = p-1 by dsimp [q]; ring] at h
    have hpw (y : ℝ) (hy : 0 < y) : y^p = y^(p-1)*y := by
      rw [rpow_sub hy, rpow_one, div_mul_cancel₀ _ hy.ne']
    field_simp
    unfold f g
    rw [hpw (1+x) (by linarith [hx.1]), hpw (1-x) (by linarith [hx.2])]
    linarith [mul_le_mul_of_nonneg_left h hp.le]
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ht,ht'⟩
  have h := anti (left_mem_Icc.mpr zero_le_one) ht1 ht
  change f t ^ (2/p) ≤ g t
  rw [← log_le_log_iff (rpow_pos_of_pos (fp t ht1) _) (gp t ht1), log_rpow (fp t ht1)]
  simp only [F, show f 0 = 1 by simp [f], show g 0 = 1 by simp [g], log_one] at h
  field_simp
  linarith

end Sharp
end
end

/-! ## Sharp.Pair -/

/-! # Reverse hypercontractivity on one Boolean coordinate -/

section

noncomputable section
open Real

namespace Sharp

/-- Normalized two-point power mean. -/
def twoNorm (p x y : ℝ) := ((x^p + y^p) / 2) ^ p⁻¹

theorem twoNorm_nonneg {p x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ twoNorm p x y := by
  unfold twoNorm
  positivity

theorem twoNorm_symm (p x y : ℝ) : twoNorm p x y = twoNorm p y x := by
  unfold twoNorm
  rw [add_comm]

private lemma pair_norm_aux {p a b : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    (twoNorm p (a+b) (a-b))^2 ≤ a^2 - (1-p)*b^2 := by
  rcases (hb.trans hba).eq_or_lt with e|ha
  · have f : b = 0 := by linarith
    rw [← e, f]
    simp [twoNorm, zero_rpow hp.ne', zero_rpow (inv_ne_zero hp.ne')]
  have r : b/a ≤ 1 := (div_le_one ha).2 hba
  have s := scalar_bound hp hp' (div_nonneg hb ha.le) r
  have u := mul_le_mul_of_nonneg_left s (sq_nonneg a)
  have h₁ : a+b = a*(1+b/a) := by field_simp
  have h₂ : a-b = a*(1-b/a) := by field_simp
  unfold twoNorm
  rw [h₁,h₂,mul_rpow ha.le (by positivity),mul_rpow ha.le (sub_nonneg.mpr r),
    ← mul_add, mul_div_assoc, mul_rpow (rpow_nonneg ha.le _) (by
      have e := sub_nonneg.mpr r
      positivity), ← rpow_mul ha.le, mul_inv_cancel₀ hp.ne', rpow_one, mul_pow,
    ← rpow_mul_natCast (by have e := sub_nonneg.mpr r; positivity) p⁻¹ 2,
    show p⁻¹ * (↑(2 : ℕ) : ℝ) = 2/p by push_cast; ring]
  refine u.trans (le_of_eq ?_)
  field_simp


private lemma pair_norm {p a b : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hba : |b| ≤ a) :
    (twoNorm p (a+b) (a-b))^2 ≤ a^2 - (1-p)*b^2 := by
  have h := pair_norm_aux hp hp' (abs_nonneg b) hba
  rw [sq_abs] at h
  rcases le_total 0 b with hb|hb
  · rwa [abs_of_nonneg hb] at h
  · rw [abs_of_nonpos hb, ← sub_eq_add_neg, sub_neg_eq_add, twoNorm_symm] at h
    exact h

private lemma pair_lower {ρ a b c e : ℝ} (hr : |ρ| < 1)
    (hba : |b| ≤ a) (hec : |e| ≤ c) :
    twoNorm (1-|ρ|) (a+b) (a-b) * twoNorm (1-|ρ|) (c+e) (c-e) ≤
      a*c + ρ*b*e := by
  have hp := sub_pos.mpr hr
  have hp' : 1-|ρ| ≤ 1 := sub_le_self _ (abs_nonneg _)
  have f := pair_norm hp hp' hba
  have g := pair_norm hp hp' hec
  rw [sub_sub_cancel] at f g
  have h : |ρ| * |b| * |e| ≤ a*c := by
    gcongr
    · exact (abs_nonneg _).trans hba
    · exact (mul_le_of_le_one_left (abs_nonneg _) hr.le).trans hba
  have hv : a*c - |ρ| * |b| * |e| ≤ a*c + ρ*b*e := by
    rw [← abs_mul, ← abs_mul]
    linarith [neg_le_abs (ρ*b*e)]
  refine le_trans ?_ hv
  apply le_of_sq_le_sq _ (sub_nonneg.mpr h)
  rw [mul_pow]
  refine (mul_le_mul f g (sq_nonneg _) ((sq_nonneg _).trans f)).trans ?_
  have hsq : 0 ≤ |ρ| * (a * |e| - c * |b|)^2 :=
    mul_nonneg (abs_nonneg _) (sq_nonneg _)
  nth_rw 1 [← sq_abs b, ← sq_abs e]
  linarith only [hsq]


/-- Reverse hypercontractivity for the two by two transition kernel,
including a negatively correlated pair. -/
theorem two_point {ρ x y z w : ℝ} (hr : |ρ| < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    twoNorm (1-|ρ|) x y * twoNorm (1-|ρ|) z w ≤
      (x * ((1+ρ)/2*z + (1-ρ)/2*w) + y * ((1+ρ)/2*w + (1-ρ)/2*z))/2 := by
  have h := pair_lower hr
    (show |(x-y)/2| ≤ (x+y)/2 by rw [abs_le]; constructor <;> linarith)
    (show |(z-w)/2| ≤ (z+w)/2 by rw [abs_le]; constructor <;> linarith)
  rw [show (x+y)/2 + (x-y)/2 = x by ring, show (x+y)/2 - (x-y)/2 = y by ring,
      show (z+w)/2 + (z-w)/2 = z by ring, show (z+w)/2 - (z-w)/2 = w by ring] at h
  exact h.trans (le_of_eq (by ring))

end Sharp
end
end

/-! ## Sharp.Noise -/

/-! # Independent Boolean flips and reverse hypercontractivity -/

section

noncomputable section
open Finset Real

namespace Sharp

variable {n : ℕ}

def coin (ρ : ℝ) (i : Bit) := if i = 0 then (1+ρ)/2 else (1-ρ)/2
def noiseMass (ρ : ℝ) (z : Cube n) : ℝ := ∏ i, coin ρ (z i)
def noise (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ z, noiseMass ρ z * f (x+z)
def pn (p : ℝ) (f : Cube n → ℝ) : ℝ := (avg (fun x => (f x)^p)) ^ p⁻¹
def sectionAt (f : Cube (n+1) → ℝ) (b : Bit) : Cube n → ℝ := fun x => f (cons b x)

theorem noise_cons (ρ : ℝ) (f : Cube (n+1) → ℝ) (i : Bit) (x : Cube n) :
    noise ρ f (cons i x) =
      (1+ρ)/2 * noise ρ (sectionAt f i) x +
      (1-ρ)/2 * noise ρ (sectionAt f (i+1)) x := by
  unfold noise
  rw [sum_cons, mul_sum, mul_sum]
  simp only [cons_add, add_zero, sectionAt, noiseMass, Fin.prod_univ_succ, cons_zero, cons_succ]
  simp [coin, mul_assoc]

theorem pn_cons {p : ℝ} (hp : 0 < p) (f : Cube (n+1) → ℝ) (hf : ∀ x, 0 ≤ f x) :
    pn p f = twoNorm p (pn p (sectionAt f 0)) (pn p (sectionAt f 1)) := by
  have h (b : Bit) : 0 ≤ avg (fun x => (sectionAt f b x)^p) :=
    div_nonneg (sum_nonneg fun _ _ => rpow_nonneg (hf _) _) (by positivity)
  unfold pn twoNorm
  rw [rpow_inv_rpow (h 0) hp.ne', rpow_inv_rpow (h 1) hp.ne', avg_cons]
  rfl

theorem noise_pair (ρ : ℝ) (f g : Cube (n+1) → ℝ) :
    dot f (noise ρ g) =
      let a := (1+ρ)/2
      let b := (1-ρ)/2
      let c := fun i j => dot (sectionAt f i) (noise ρ (sectionAt g j))
      (a*c 0 0 + b*c 0 1 + (a*c 1 1 + b*c 1 0))/2 := by
  unfold dot
  rw [avg_cons]
  simp only [noise_cons, sectionAt, zero_add, bit_double, avg, mul_add, sum_add_distrib]
  simp only [mul_left_comm (f (_ : Cube (n+1))), ← mul_sum]
  ring


/-- Appendix A: the two-function form, for both signs of the correlation. -/
theorem reverse_hypercontractivity {ρ : ℝ} (hr : |ρ| < 1)
    (f g : Cube n → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    pn (1-|ρ|) f * pn (1-|ρ|) g ≤ dot f (noise ρ g) := by
  have hp := sub_pos.mpr hr
  induction n with
  | zero =>
    have h (f : Cube 0 → ℝ) (hf : ∀ x, 0 ≤ f x) :
        pn (1-|ρ|) f = f 0 := by
      unfold pn
      rw [avg_zero_dim, ← rpow_mul (hf _), mul_inv_cancel₀ hp.ne', rpow_one]
    rw [h f hf, h g hg, dot, avg_zero_dim, noise, Fintype.sum_unique]
    simp [noiseMass]
  | succ n ih =>
    let p := 1-|ρ|
    have pos (f : Cube (n+1) → ℝ) (h : ∀ x, 0 ≤ f x) (i : Bit) :
        0 ≤ pn p (sectionAt f i) :=
      rpow_nonneg (div_nonneg (sum_nonneg fun _ _ => rpow_nonneg (h _) _) (by positivity)) _
    have h (i j : Bit) := ih (sectionAt f i) (sectionAt g j)
      (fun _ => hf _) (fun _ => hg _)
    rw [pn_cons hp f hf, pn_cons hp g hg, noise_pair]
    refine (two_point hr (pos f hf 0) (pos f hf 1) (pos g hg 0) (pos g hg 1)).trans ?_
    have ha : 0 ≤ (1+ρ)/2 := by linarith [(abs_lt.mp hr).1]
    have hb : 0 ≤ (1-ρ)/2 := by linarith [(abs_lt.mp hr).2]
    dsimp only [p]
    linarith only [mul_le_mul_of_nonneg_left (h 0 0) ha, mul_le_mul_of_nonneg_left (h 1 1) ha,
      mul_le_mul_of_nonneg_left (h 0 1) hb, mul_le_mul_of_nonneg_left (h 1 0) hb]

end Sharp
end
end

/-! ## Sharp.Spectrum -/

/-! # The exact spectrum of Hamming spheres and independent noise -/

section

noncomputable section
open Finset Real

namespace Sharp

variable {n : ℕ}

theorem prod_weights {M : Type*} [CommMonoid M] (x : Cube n) (a b : M) :
    (∏ i, if x i ≠ 0 then a else b) = a ^ wt x * b ^ (n - wt x) := by
  rw [prod_ite, prod_const, prod_const]
  have h := card_filter_add_card_filter_not (s := univ) (fun i => x i ≠ 0)
  rw [card_univ, Fintype.card_fin] at h
  unfold wt
  congr 2
  omega

open Polynomial in
theorem Kpol_sum (x : Cube n) :
    (∑ z : Cube n, C (wal x z) * X ^ wt z) = Kpol n (wt x) := by
  let f := fun i (b : Bit) => C (sgn (x i * b)) * (if b ≠ 0 then (X : ℝ[X]) else 1)
  have e (z : Cube n) : C (wal x z) * X ^ wt z = ∏ i, f i (z i) := by
    unfold f wal
    rw [prod_mul_distrib, prod_weights, one_pow, mul_one, map_prod]
  have g (i : Fin n) : ∑ b, f i b = if x i ≠ 0 then (1-X : ℝ[X]) else 1+X := by
    rw [sum_bit]
    rcases cases_bit (x i) with h|h <;> simp [f,h, sub_eq_add_neg]
  simp_rw [e]
  rw [← Fintype.prod_sum f]
  simp_rw [g]
  exact prod_weights x _ _

theorem Kpol_coeff (x : Cube n) (d : ℕ) :
    (Kpol n (wt x)).coeff d = ∑ z : Cube n, if wt z = d then wal x z else 0 := by
  rw [← Kpol_sum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, eq_comm (a := d)]

theorem sphere_card (n d : ℕ) : #{x : Cube n | wt x = d} = n.choose d := by
  have h := Kpol_coeff (0 : Cube n) d
  rw [wt_eq_zero.mpr rfl, Kpol, pow_zero, one_mul, Nat.sub_zero,
    Polynomial.coeff_one_add_X_pow] at h
  simp only [zero_wal, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h.symm

theorem realize_wt {k : ℕ} (hk : k ≤ n) : ∃ x : Cube n, wt x = k := by
  obtain ⟨x,hx⟩ := card_pos.mp ((sphere_card n k).symm ▸ Nat.choose_pos hk :
    0 < #{x : Cube n | wt x = k})
  exact ⟨x,(mem_filter.mp hx).2⟩


theorem abs_lam_le {d : ℕ} (hd : d ≤ n) (k : ℕ) (hk : k ≤ n) :
    |lam n d k| ≤ 1 := by
  obtain ⟨x,rfl⟩ := realize_wt hk
  have hp : (0:ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
  rw [lam, Kpol_coeff, ← sum_filter, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp [wal_abs, sphere_card]

theorem wt_flip (x : Cube n) : wt (x+1) = n - wt x := by
  have h (i : Fin n) : (x+1) i ≠ 0 ↔ ¬ x i ≠ 0 := by
    rcases cases_bit (x i) with h|h <;> simp [h]
  have he := card_filter_add_card_filter_not (s := univ) (fun i => x i ≠ 0)
  rw [card_univ, Fintype.card_fin] at he
  unfold wt
  simp_rw [h]
  omega

theorem wal_one (z : Cube n) : wal 1 z = (-1)^wt z := by
  have h (i : Fin n) : sgn ((1 : Cube n) i * z i) = if z i ≠ 0 then -1 else 1 := by
    simp [sgn]
  unfold wal
  simp_rw [h]
  rw [prod_weights, one_pow, mul_one]

theorem lam_flip (d : ℕ) {k : ℕ} (hk : k ≤ n) :
    lam n d (n-k) = (-1)^d * lam n d k := by
  obtain ⟨x,rfl⟩ := realize_wt hk
  rw [← wt_flip, lam, lam, Kpol_coeff, Kpol_coeff, ← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases h : wt z = d
  · simp [h, wal_comm (x+1) z, wal_add, wal_comm z 1, wal_one, wal_comm z x, mul_comm]
  · simp [h]

def sphereMass (d : ℕ) (z : Cube n) : ℝ := if wt z = d then 1 / n.choose d else 0

def sphereAvg (d : ℕ) (f : Cube n → ℝ) : Cube n → ℝ := conv (sphereMass d) f

theorem sphere_spectrum (d : ℕ) (f : Cube n → ℝ) (x : Cube n) :
    coeff (sphereAvg d f) x = lam n d (wt x) * coeff f x := by
  rw [sphereAvg, conv_coeff, lam, Kpol_coeff, sum_div]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases h : wt z = d <;> simp [sphereMass,h,div_eq_mul_inv,mul_comm]

theorem noise_spectrum (ρ : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    coeff (noise ρ f) x = ρ ^ wt x * coeff f x := by
  change coeff (conv (noiseMass ρ) f) x = _
  rw [conv_coeff]
  congr 1
  let g := fun i b => coin ρ b * sgn (i*b)
  have e (i : Bit) : g i 0 + g i 1 = if i ≠ 0 then ρ else 1 := by
    rcases cases_bit i with rfl|rfl <;> simp [g,coin] <;> ring
  simp only [noiseMass, wal, ← prod_mul_distrib]
  rw [cube_prod_sum x g]
  simp_rw [e]
  rw [prod_weights, one_pow, mul_one]

end Sharp
end
end

/-! ## Sharp.Edges -/

/-! # Hamming edges as ordered pairs -/

section

noncomputable section
open Finset Real

namespace Sharp

variable {n : ℕ}

def edges (n d : ℕ) : Finset (Cube n × Cube n) := univ.filter fun z => distH z.1 z.2 = d

def within (B : Finset (Cube n)) (d : ℕ) :=
  (edges n d).filter fun z => z.1 ∈ B ∧ z.2 ∈ B

def dens (B : Finset (Cube n)) : ℝ := (#B:ℝ)/2^n

def edgeProb (B : Finset (Cube n)) (d : ℕ) : ℝ :=
  (#(within B d):ℝ)/(2^n * (n.choose d:ℝ))

def ind (B : Finset (Cube n)) (x : Cube n) : ℝ := if x ∈ B then 1 else 0

@[simp] theorem mem_edges {x y : Cube n} {d : ℕ} : (x,y) ∈ edges n d ↔ distH x y = d := by
  simp [edges]

@[simp] theorem mem_within {x y : Cube n} {d : ℕ} {B : Finset (Cube n)} :
    (x,y) ∈ within B d ↔ distH x y = d ∧ x ∈ B ∧ y ∈ B := by
  simp [within]

theorem ed_count (n d : ℕ) : #(edges n d) = 2^n * n.choose d := by
  have e (x : Cube n) : (∑ y : Cube n, if distH x y = d then 1 else 0) = n.choose d := by
    calc
      _ = ∑ z : Cube n, if wt z = d then 1 else 0 :=
        Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
      _ = _ := by rw [← sum_filter, sum_const, sphere_card]; simp
  rw [show #(edges n d) = ∑ _ ∈ edges n d, (1:ℕ) by simp,
    edges, sum_filter, Fintype.sum_prod_type]
  simp_rw [e]
  simp

theorem dens_nn (B : Finset (Cube n)) : 0 ≤ dens B := by unfold dens; positivity

theorem dens_le (B : Finset (Cube n)) : dens B ≤ 1 := by
  rw [dens, div_le_one (by positivity)]
  exact_mod_cast (card_le_univ B).trans_eq (card_cube n)

theorem avg_ind (B : Finset (Cube n)) : avg (ind B) = dens B := by
  unfold avg ind dens
  simp

theorem dot_ind (B : Finset (Cube n)) : dot (ind B) (ind B) = dens B := by
  rw [← avg_ind]
  have e (x : Cube n) : ind B x * ind B x = ind B x := by
    by_cases h : x ∈ B <;> simp [ind,h]
  simp only [dot,e]

theorem ind_nonneg (B : Finset (Cube n)) (x : Cube n) : 0 ≤ ind B x := by
  unfold ind
  split <;> norm_num

theorem pn_ind (B : Finset (Cube n)) {p : ℝ} (hp : 0 < p) :
    pn p (ind B) = dens B ^ p⁻¹ := by
  rw [pn, ← avg_ind]
  have a (x : Cube n) : (ind B x)^p = ind B x := by
    by_cases h : x ∈ B <;> simp [ind,h,hp.ne']
  simp_rw [a]


theorem dot_sphere (f : Cube n → ℝ) (d : ℕ) :
    dot f (sphereAvg d f) = (∑ e ∈ edges n d, f e.1 * f e.2) / (2^n * n.choose d) := by
  rw [dot, avg, edges, sum_filter, Fintype.sum_prod_type, mul_comm (2^n : ℝ), ← div_div]
  congr 1
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  rw [sphereAvg, conv, mul_sum, sum_div]
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro z
  change f x * (sphereMass d z * f (x+z)) =
    (if distH x (x+z) = d then f x * f (x+z) else 0) / _
  have a : distH x (x+z) = wt z := by rw [distH, ← add_assoc, cube_double, zero_add]
  by_cases h : wt z = d <;> simp [sphereMass,a,h]
  ring

theorem edge_id (B : Finset (Cube n)) (d : ℕ) :
    dot (ind B) (sphereAvg d (ind B)) = edgeProb B d := by
  rw [dot_sphere, edgeProb]
  congr 1
  have h (e : Cube n × Cube n) : ind B e.1 * ind B e.2 =
      if e.1 ∈ B ∧ e.2 ∈ B then 1 else 0 := by
    by_cases a : e.1 ∈ B <;> simp [ind,a]
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl


theorem edgeProb_mono {B E : Finset (Cube n)} (h : E ⊆ B) (d : ℕ) :
    edgeProb E d ≤ edgeProb B d := by
  have he : within E d ⊆ within B d := by
    rintro ⟨x,y⟩ he
    obtain ⟨a,b,c⟩ := mem_within.mp he
    exact mem_within.mpr ⟨a,h b,h c⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card he) (by positivity)

theorem wal_cases (x z : Cube n) : wal x z = 1 ∨ wal x z = -1 :=
  eq_or_eq_neg_of_abs_eq (by rw [wal_abs])

theorem parity_part (B : Finset (Cube n)) :
    ∃ E ⊆ B, dens B/2 ≤ dens E ∧ ∀ x ∈ E, ∀ y ∈ E, wal 1 x = wal 1 y := by
  let E := B.filter fun x => wal 1 x = 1
  let F := B.filter fun x => ¬wal 1 x = 1
  have e : #E + #F = #B := card_filter_add_card_filter_not _
  have ee (x : Cube n) (h : x ∈ E) : wal 1 x = 1 := (mem_filter.mp h).2
  have ff (x : Cube n) (h : x ∈ F) : wal 1 x = -1 :=
    (wal_cases 1 x).resolve_left (mem_filter.mp h).2
  rcases le_total (#E) (#F) with h|h
  · refine ⟨F,filter_subset _ _,?_,fun x hx y hy => (ff x hx).trans (ff y hy).symm⟩
    unfold dens
    field_simp
    exact_mod_cast (show #B ≤ 2 * #F by omega)
  · refine ⟨E,filter_subset _ _,?_,fun x hx y hy => (ee x hx).trans (ee y hy).symm⟩
    unfold dens
    field_simp
    exact_mod_cast (show #B ≤ 2 * #E by omega)

theorem parity_avoid {B : Finset (Cube n)} (h : ∀ x ∈ B, ∀ y ∈ B, wal 1 x = wal 1 y)
    {d : ℕ} (hd : Odd d) : within B d = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨x,y⟩ he
  obtain ⟨e,hx,hy⟩ := mem_within.mp he
  have a := wal_one (x+y)
  change wt (x+y) = d at e
  rw [wal_add, e, hd.neg_one_pow, h x hx y hy, ← wal_add, cube_double, wal_zero] at a
  norm_num at a

/-- The parity obstruction at all odd distances (last remark of Appendix A). -/
theorem odd_distance_failure (hn : 0 < n) :
    ∃ B : Finset (Cube n), dens B = 1/2 ∧ ∀ d : ℕ, Odd d → within B d = ∅ := by
  let B := univ.filter fun x : Cube n => wal 1 x = 1
  refine ⟨B,?_,fun d hd => parity_avoid (fun x hx y hy =>
    (show wal 1 x = 1 from (mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) hd⟩
  have he : (1 : Cube n) ≠ 0 := by
    intro e
    have a : (1:Bit) = 0 := congrFun e ⟨0,hn⟩
    exact one_ne_zero a
  have hid (x : Cube n) : ind B x = 1/2 * wal 1 x + 1/2 * 1 := by
    rcases wal_cases 1 x with h|h <;> norm_num [ind,B,h]
  rw [← avg_ind, show ind B = fun x => 1/2 * wal 1 x + 1/2 * 1 from funext hid,
    avg_linear, avg_const, avg, wal_sum, ite_eq_right he]
  ring

end Sharp
end
end

/-! ## Sharp.Middle -/

/-! # A coefficient estimate for the middle degrees -/

section

noncomputable section
open Finset Real

namespace Sharp

open Polynomial

theorem choose_term_le (n d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (n.choose d:ℝ) * t^d ≤ (1+t)^n := by
  rw [add_comm, add_pow]
  by_cases hd : d ≤ n
  · have h := Finset.single_le_sum (f := fun j => t^j * (1:ℝ)^(n-j) * n.choose j)
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hd))
    simpa only [one_pow, mul_one, mul_comm] using h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    exact sum_nonneg fun _ _ => by positivity

theorem Kpol_step {n k : ℕ} (hk : 2*(k+1) ≤ n) :
    Kpol n (k+1) = Kpol (n-2) k - X^2 * Kpol (n-2) k := by
  unfold Kpol
  rw [show n-(k+1) = n-2-k+1 by omega, pow_succ, pow_succ]
  ring


theorem coeff_bound {n k : ℕ} (hk : 2*k ≤ n) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |(Kpol n k).coeff d| * t^d ≤ (1+t^2)^k * (1+t)^(n-2*k) := by
  induction k generalizing n d with
  | zero =>
    simp only [Kpol, pow_zero, one_mul, Nat.sub_zero, Nat.mul_zero, coeff_one_add_X_pow,
      Nat.abs_cast]
    exact choose_term_le n d ht
  | succ k ih =>
    have hk' : 2*k ≤ n-2 := by omega
    have b := ih hk' d
    have h2 : |(X^2 * Kpol (n-2) k).coeff d| * t^d ≤
        (1+t^2)^k * (1+t)^(n-2-2*k) * t^2 := by
      rw [coeff_X_pow_mul']
      split
      next hd =>
        rw [show t^d = t^(d-2)*t^2 by rw [← pow_add, Nat.sub_add_cancel hd],
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih hk' (d-2)) (sq_nonneg _)
      next => simp only [abs_zero,zero_mul]; positivity
    rw [Kpol_step hk, coeff_sub]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_nonneg ht d)).trans ?_
    rw [add_mul, show n-2*k.succ = n-2-2*k by omega, pow_succ]
    exact (add_le_add b h2).trans (by apply le_of_eq; ring)


theorem binomial_mode {n d : ℕ} (hd : d < n) {t : ℝ} (ht : 0 ≤ t)
    (he : t * (n-d : ℝ) = d) :
    (1+t)^n ≤ ((n:ℝ)+1) * ((n.choose d:ℝ) * t^d) := by
  let a := fun j => (n.choose j:ℝ) * t^j
  have hn : (d:ℝ) < n := by exact_mod_cast hd
  have hrec (j : ℕ) (hj : j ≤ n) : a (j+1) * ((j:ℝ)+1) = a j * (((n:ℝ)-j)*t) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hj] at e
    dsimp only [a]
    rw [pow_succ]
    linear_combination t^j * t * e
  have hle (j : ℕ) (hj : j ≤ d) : a j ≤ a d := by
    induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      apply le_trans _ ih
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < j+1)
      rw [hrec j (by omega)]
      apply mul_le_mul_of_nonneg_left _ (by unfold a; positivity)
      have e : (j:ℝ)+1 ≤ d := by exact_mod_cast hj
      nlinarith
  have hge (j : ℕ) (hj : d ≤ j) (hjn : j ≤ n) : a j ≤ a d := by
    induction j, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply le_trans _ (ih (by omega))
      apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < j+1)
      rw [hrec j (by omega)]
      apply mul_le_mul_of_nonneg_left _ (by unfold a; positivity)
      have e : (d:ℝ) ≤ j := by exact_mod_cast hj
      nlinarith
  rw [add_comm, add_pow]
  calc
    _ ≤ ∑ _ ∈ range (n+1), a d := by
      apply sum_le_sum
      intro i hi
      rw [one_pow, mul_one, mul_comm]
      rcases le_total i d with h|h
      · exact hle i h
      · exact hge i h (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by simp [a]


def qRate (n d : ℕ) : ℝ := ((d:ℝ)/n)^2 + (1-d/(n:ℝ))^2

theorem qRate_nn (n d : ℕ) : 0 ≤ qRate n d := by unfold qRate; positivity

theorem lam_half {n d k : ℕ} (hd : 0 < d) (hdn : d < n) (hk : 2*k ≤ n) :
    |lam n d k| ≤ ((n:ℝ)+1) * qRate n d ^ k := by
  have hn : (d:ℝ) < n := by exact_mod_cast hdn
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hnp : (0:ℝ) < n := hp.trans hn
  have hsub : (0:ℝ) < n-d := sub_pos.mpr hn
  let t : ℝ := d / ((n:ℝ)-d)
  have ht : 0 < t := div_pos hp hsub
  have he : t*((n:ℝ)-d) = d := div_mul_cancel₀ _ hsub.ne'
  have hq : 1+t^2 = qRate n d * (1+t)^2 := by
    unfold qRate t
    field_simp
    ring
  have hm : (0:ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hdn.le
  rw [lam, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  apply le_of_mul_le_mul_right _ (pow_pos ht d)
  refine (coeff_bound hk d ht.le).trans ?_
  rw [hq, mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
  refine (mul_le_mul_of_nonneg_left (binomial_mode hdn ht.le he)
    (pow_nonneg (qRate_nn n d) _)).trans ?_
  apply le_of_eq
  ring

end Sharp
end
end

/-! ## Sharp.Estimates -/

/-! # All degrees, including the parity obstruction -/

section

noncomputable section
open Finset Real

namespace Sharp

variable {n d k : ℕ}

theorem lam_middle (hd : 0 < d) (hdn : d < n) (hk : k ≤ n) :
    |lam n d k| ≤ ((n:ℝ)+1) * qRate n d ^ min k (n-k) := by
  rcases le_total k (n-k) with h|h
  · rw [min_eq_left h]
    exact lam_half hd hdn (by omega)
  · rw [min_eq_right h]
    have b := lam_half hd hdn (k := n-k) (by omega)
    simpa only [lam_flip _ hk, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using b

/-- Lemma A.3. -/
theorem spectral_estimates (hd : 0 < d) (hdn : d < n) (hk : k ≤ n) :
    |lam n d k - (rho n d)^k| ≤ (k:ℝ)*(k-1:ℕ)/n ∧
    lam n d (n-k) = (-1)^d * lam n d k ∧
    |lam n d k| ≤ ((n:ℝ)+1) * qRate n d ^ min k (n-k) := by
  exact ⟨lam_low (hd.trans hdn) hdn.le (abs_lam_le hdn.le) k hk, lam_flip d hk,
    lam_middle hd hdn hk⟩

theorem pow_diff {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (k : ℕ) :
    |x^k-y^k| ≤ (k:ℝ)*|x-y| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x^(k+1)-y^(k+1) = x*(x^k-y^k) + y^k*(x-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow]
    have hy' : |y|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) hy
    refine (add_le_add (mul_le_mul hx ih (abs_nonneg _) zero_le_one)
      (mul_le_mul_of_nonneg_right hy' (abs_nonneg _))).trans ?_
    rw [Nat.cast_succ]
    apply le_of_eq
    ring


theorem shifted_bound (h : d < n) (hk : k ≤ n) :
    |lam n d k - (rho n d)^k| ≤ 2*(k:ℝ)^2/n ∧
    |lam n (d+1) k - (rho n d)^k| ≤ 2*(k:ℝ)^2/n := by
  have hn : 0 < n := by omega
  have l := lam_low hn h.le (abs_lam_le h.le) k hk
  have r := lam_low hn h (abs_lam_le h) k hk
  have hp := pow_diff (abs_rho_le hn h) (abs_rho_le hn h.le) k
  rw [show rho n (d+1)-rho n d = -(2/(n:ℝ)) by unfold rho; push_cast; ring,
    abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2/(n:ℝ)), ← mul_div_assoc] at hp
  have a : (k:ℝ)*(k-1:ℕ) + k*2 ≤ 2*(k:ℝ)^2 := by
    cases k with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one,Nat.cast_succ]; nlinarith [(Nat.cast_nonneg (α := ℝ) k)]
  constructor
  · exact l.trans (div_le_div_of_nonneg_right (by linarith : (k:ℝ)*(k-1:ℕ) ≤ 2*(k:ℝ)^2)
      (by positivity))
  · refine (abs_sub_le _ (rho n (d+1)^k) _).trans ((add_le_add r hp).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right a (by positivity)

def adjacent (n d k : ℕ) := (lam n d k + lam n (d+1) k)/2

theorem adj_low (h : d < n) (hk : k ≤ n) :
    |adjacent n d k - (rho n d)^k| ≤ 2*(k:ℝ)^2/n := by
  obtain ⟨l,r⟩ := shifted_bound h hk
  unfold adjacent
  rw [abs_le] at l r ⊢
  constructor <;> linarith

theorem adj_high (h : d < n) (hk : k ≤ n) :
    |adjacent n d (n-k)| ≤ 2*(k:ℝ)^2/n := by
  obtain ⟨l,r⟩ := shifted_bound h hk
  have he : adjacent n d (n-k) = (-1)^d * ((lam n d k - lam n (d+1) k)/2) := by
    rw [adjacent, lam_flip d hk, lam_flip (d+1) hk, pow_succ]
    ring
  rw [he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [abs_le] at l r ⊢
  constructor <;> linarith

theorem rate_le {η : ℝ} (hη : 0 < η) (hn : 0 < n) (hl : η*n ≤ d)
    (hu : (d:ℝ) ≤ (1-η)*n) :
    qRate n d ≤ 1-η ∧ |rho n d| ≤ 1-η := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have a := (le_div_iff₀ hp).mpr hl
  have b := (div_le_iff₀ hp).mpr hu
  unfold qRate rho
  rw [mul_div_assoc, abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  · constructor <;> linarith

end Sharp
end
end

/-! ## Sharp.LogError -/

/-! # Uniform logarithmic errors -/

section

noncomputable section
open Finset Real

namespace Sharp

open Filter Topology

def logErr (n : ℕ) := (log ((n:ℝ)+1))^2 / n

theorem logErr_nonneg (n : ℕ) : 0 ≤ logErr n := by unfold logErr; positivity

theorem tendsto_succ_real : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

theorem logErr_tendsto : Tendsto logErr atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log ((n:ℝ)+1)^2/((n:ℝ)+1)) atTop (𝓝 0) := by
    have e := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_one, Real.rpow_two] using e.comp tendsto_succ_real
  have h' : Tendsto (fun n : ℕ => (1:ℝ) + 1 / (n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  apply Tendsto.congr' _ (by simpa only [zero_mul] using h.mul h' :
    Tendsto (fun n : ℕ => log ((n:ℝ)+1)^2/((n:ℝ)+1)*(1 + 1/(n:ℝ))) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold logErr
  field_simp

theorem large_n (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 ≤ log ((n:ℝ)+1) ∧
      2*(2/η * log ((n:ℝ)+1)) ≤ n := by
  have h : Tendsto (fun n => 4 / η * logErr n) atTop (𝓝 0) := by
    simpa using logErr_tendsto.const_mul (4 / η)
  filter_upwards [eventually_gt_atTop 0,
      (tendsto_log_atTop.comp tendsto_succ_real).eventually (eventually_ge_atTop 1),
      h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hl hh
  change 1 ≤ log ((n:ℝ)+1) at hl
  refine ⟨hn,hl,?_⟩
  change 4 / η * logErr n < 1 at hh
  unfold logErr at hh
  field_simp at hh ⊢
  nlinarith

theorem pow_decay {η x : ℝ} {k n : ℕ} (hn : 0 < n) (hη : 0 < η)
    (hx : 0 ≤ x) (hx' : x ≤ 1-η) (hk : 2/η * log ((n:ℝ)+1) ≤ k) :
    ((n:ℝ)+1) * x^k ≤ 1/n := by
  have ht : x ≤ exp (-η) := hx'.trans (by linarith [add_one_le_exp (-η)])
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx ht k) (by positivity :
    (0:ℝ) ≤ n+1)).trans ?_
  rw [← exp_nat_mul]
  have e : (k:ℝ) * (-η) ≤ -(2 * log ((n:ℝ)+1)) := by
    field_simp at hk
    linarith
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) (by positivity :
    (0:ℝ) ≤ n+1)).trans ?_
  rw [exp_neg, two_mul, exp_add, exp_log (by positivity)]
  field_simp
  linarith

end Sharp
end
end

/-! ## Sharp.Comparison -/

/-! # Uniform comparison of adjacent sphere averages with independent noise -/

section

noncomputable section
open Finset Real

namespace Sharp

variable {n d k : ℕ} {η : ℝ}

def compareC (η : ℝ) := 2*(2/η)^2 + 2

theorem compareC_pos (η : ℝ) : 0 < compareC η := by unfold compareC; positivity

theorem eigen_comparison (hη : 0 < η) (hn : 0 < n)
    (hlog : 1 ≤ log ((n:ℝ)+1))
    (hl : η*n ≤ d) (hu : (d:ℝ)+1 ≤ (1-η)*n) (hk : k ≤ n) :
    |adjacent n d k - rho n d ^ k| ≤ compareC η * logErr n := by
  let c := 2/η * log ((n:ℝ)+1)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hd : 0 < d := by exact_mod_cast (show (0:ℝ) < d from (mul_pos hη hp).trans_le hl)
  have hd' : d+1 < n := by
    exact_mod_cast (show (d:ℝ)+1 < n from hu.trans_lt (by nlinarith))
  obtain ⟨hq,hr⟩ := rate_le hη hn hl (by linarith)
  have hq' := (rate_le (d := d+1) hη hn (by push_cast; linarith) (by push_cast; linarith)).1
  have hb : 2*c^2/n + 2*(1/(n:ℝ)) ≤ compareC η * logErr n := by
    unfold compareC logErr c
    field_simp
    nlinarith [sq_nonneg (log ((n:ℝ)+1) - 1)]
  apply le_trans _ hb
  have hlc {j : ℕ} (hj : (j:ℝ) ≤ c) : 2*(j:ℝ)^2/n ≤ 2*c^2/n :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj _) (by norm_num))
      (by positivity)
  rcases le_total (k:ℝ) c with lo|hi
  · exact ((adj_low (by omega) hk).trans (hlc lo)).trans (le_add_of_nonneg_right (by positivity))
  have rh : |rho n d ^ k| ≤ 1/(n:ℝ) := by
    rw [abs_pow]
    exact (le_mul_of_one_le_left (by positivity) (by linarith : (1:ℝ) ≤ n+1)).trans
      (pow_decay hn hη (abs_nonneg _) hr hi)
  apply (abs_sub _ _).trans
  rcases le_total ((n-k:ℕ):ℝ) c with hj|hj
  · have hh := (adj_high (d := d) (n := n) (k := n-k) (by omega) (by omega)).trans (hlc hj)
    rw [Nat.sub_sub_self hk] at hh
    linarith [show (0:ℝ) < 1/n by positivity]
  · have hmid : c ≤ ((min k (n-k) : ℕ):ℝ) := by
      rw [Nat.cast_min]; exact le_min hi hj
    have hlm := (lam_middle hd (by omega) hk).trans (pow_decay hn hη (qRate_nn n d) hq hmid)
    have hrm := (lam_middle (by omega : 0 < d+1) hd' hk).trans
      (pow_decay hn hη (qRate_nn n (d+1)) hq' hmid)
    have ha : |adjacent n d k| ≤ 1/(n:ℝ) := by
      unfold adjacent
      rw [abs_le] at hlm hrm ⊢
      constructor <;> linarith
    linarith [show (0:ℝ) ≤ 2*c^2/n by positivity]


def diffOp (d : ℕ) (f : Cube n → ℝ) (x : Cube n) :=
  (sphereAvg d f x + sphereAvg (d+1) f x)/2 - noise (rho n d) f x

theorem diffOp_coeff (d : ℕ) (f : Cube n → ℝ) (x : Cube n) :
    coeff (diffOp d f) x = (adjacent n d (wt x) - (rho n d)^wt x) * coeff f x := by
  rw [sub_mul, adjacent, div_mul_eq_mul_div, add_mul, ← noise_spectrum, ← sphere_spectrum,
    ← sphere_spectrum]
  simp only [coeff, dot, avg, diffOp, sub_mul, div_mul_eq_mul_div, add_mul,
    sum_sub_distrib, sum_add_distrib, ← sum_div]
  ring

def rms (f : Cube n → ℝ) := Real.sqrt (dot f f)

theorem rms_comparison {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ k ≤ n, |adjacent n d k - rho n d ^ k| ≤ ε) (f : Cube n → ℝ) :
    rms (diffOp d f) ≤ ε * rms f := by
  rw [rms, rms, parseval_cube, parseval_cube, ← Real.sqrt_sq he, ← Real.sqrt_mul (sq_nonneg _),
    mul_sum]
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro x _
  rw [diffOp_coeff, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((h _ (wt_le x)).trans (le_abs_self _)))
    (sq_nonneg _)

theorem form_comparison {ε : ℝ}
    (h : ∀ k ≤ n, |adjacent n d k - rho n d ^ k| ≤ ε) (f : Cube n → ℝ) :
    |dot f (diffOp d f)| ≤ ε * dot f f := by
  rw [dot_expand, parseval_cube, mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  rw [diffOp_coeff, mul_left_comm, ← sq, abs_mul, abs_of_nonneg (sq_nonneg (coeff f x))]
  exact mul_le_mul_of_nonneg_right (h _ (wt_le x)) (sq_nonneg _)

/-- Lemma A.4, with operator norm written as a homogeneous bound on all vectors. -/
theorem operator_comparison (hη : 0 < η) (_hη' : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, η*n ≤ d → (d:ℝ)+1 ≤ (1-η)*n →
      ∀ f : Cube n → ℝ, rms (diffOp d f) ≤ C * logErr n * rms f ∧
        |dot f (diffOp d f)| ≤ C * logErr n * dot f f := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (large_n η hη)
  refine ⟨compareC η, compareC_pos _, N, ?_⟩
  intro n hn d hl hu f
  obtain ⟨hp,hlog,_⟩ := hN n hn
  have h := fun k (hk : k ≤ n) => eigen_comparison hη hp hlog hl hu hk
  exact ⟨rms_comparison (mul_nonneg (compareC_pos _).le (logErr_nonneg _)) h f,
    form_comparison h f⟩

end Sharp
end
end

/-! ## Sharp.Density -/

/-! # Density Frankl–Rödl with uniform error -/

section

noncomputable section
open Finset Real

namespace Sharp

variable {γ ρ : ℝ} {n : ℕ}

theorem noise_indicator (hr : |ρ| < 1) (B : Finset (Cube n)) :
    dens B ^ (2/(1-|ρ|)) ≤ dot (ind B) (noise ρ (ind B)) := by
  have h := reverse_hypercontractivity hr _ _ (ind_nonneg B) (ind_nonneg B)
  rw [pn_ind _ (sub_pos.mpr hr), ← Real.rpow_add_of_nonneg (dens_nn B)
    (by exact inv_nonneg.mpr (sub_pos.mpr hr).le) (by exact inv_nonneg.mpr (sub_pos.mpr hr).le), ← two_mul, ← div_eq_mul_inv] at h
  exact h

theorem form_id (d : ℕ) (B : Finset (Cube n)) :
    dot (ind B) (diffOp d (ind B)) = (edgeProb B d + edgeProb B (d+1))/2 -
      dot (ind B) (noise (rho n d) (ind B)) := by
  rw [← edge_id, ← edge_id]
  simp only [dot, avg, diffOp, mul_sub, ← mul_div_assoc, mul_add, sum_sub_distrib,
    sum_add_distrib, ← sum_div]
  ring


/-- Theorem 2.1 (proved in Appendix A), with the true cardinality of ordered pairs. -/
theorem density_Frankl_Rodl (hg : 0 < γ) (hg' : γ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, (d:ℝ) = (1-γ)*n → Even d →
      ∀ B : Finset (Cube n), 2 * (dens B/2) ^ (1/γ) - C * logErr n ≤ edgeProb B d := by
  obtain ⟨C,hC,N,hN⟩ := operator_comparison (half_pos hg) (by linarith)
  obtain ⟨M,hM⟩ := exists_nat_gt (2/γ)
  refine ⟨2*C,by positivity,max N M,?_⟩
  intro n hn d hd hev B
  have hbig : 2/γ < (n:ℝ) := hM.trans_le (by exact_mod_cast le_of_max_le_right hn)
  have hp : (0:ℝ) < n := lt_trans (by positivity) hbig
  have hlo : γ/2*n ≤ d := by nlinarith
  have hhi : (d:ℝ)+1 ≤ (1-γ/2)*n := by
    have := (div_lt_iff₀ hg).mp hbig
    linarith
  obtain ⟨E,he,hl,hh⟩ := parity_part B
  have hop := (hN n (le_of_max_le_left hn) d hlo hhi (ind E)).2
  have ho : Odd (d+1) := hev.add_one
  have ez : edgeProb E (d+1) = 0 := by simp [edgeProb, parity_avoid hh ho]
  rw [form_id, ez, add_zero, dot_ind, abs_le] at hop
  have hr : rho n d = 2*γ-1 := by rw [rho, hd]; field_simp; ring
  have ha : |rho n d| = 1-2*γ := by rw [hr,abs_of_neg (by linarith)]; ring
  have hb := noise_indicator (show |rho n d| < 1 by linarith) E
  rw [ha, show 2/(1-(1-2*γ)) = 1/γ by field_simp; ring] at hb
  have hpow := Real.rpow_le_rpow (div_nonneg (dens_nn B) (by norm_num)) hl (by positivity : 0 ≤ 1/γ)
  have hbound := mul_le_mul_of_nonneg_left (dens_le E) (mul_nonneg hC.le (logErr_nonneg n))
  linarith [edgeProb_mono he d]

end Sharp
end
end

/-! ## Sharp.Recurrence -/

/-! # Probability-preserving actions and exact recurrence predicates -/

section

noncomputable section
open MeasureTheory Filter

namespace Sharp

open scoped Filter

/-- Tail formulation; this requires hits outside every finite exceptional set. -/
def Returns {I : Type*} (R : Set I) (c : I → ℝ) (a : ℝ) : Prop :=
  ∀ u : ℝ, u < a → ∀ F : Set I, F.Finite → ∃ r ∈ R, r ∉ F ∧ u < c r

theorem returns_iff {I : Type*} (R : Set I) {c : I → ℝ} (a : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, c i ≤ 1) :
    Returns R c a ↔ (cofinite ⊓ 𝓟 R : Filter I).NeBot ∧ a ≤ limsup c (cofinite ⊓ 𝓟 R) := by
  have freq (u : ℝ) : (∃ᶠ i in cofinite ⊓ 𝓟 R, u < c i) ↔
      ∀ F : Set I, F.Finite → ∃ r ∈ R, r ∉ F ∧ u < c r := by
    rw [frequently_inf_principal, frequently_iff]
    constructor
    · intro h F hF
      obtain ⟨i,hi,hr,hu⟩ := h (U := Fᶜ) (by simpa using hF)
      exact ⟨i,hr,hi,hu⟩
    · intro h U hU
      obtain ⟨i,hr,hi,hu⟩ := h Uᶜ (mem_cofinite.mp hU)
      exact ⟨i,by simpa using hi,hr,hu⟩
  constructor
  · intro h
    have f (u) (hu : u < a) := (freq u).2 (h u hu)
    refine ⟨⟨fun h0 => ?_⟩,?_⟩
    · have hm := f (a-1) (by linarith)
      rw [h0] at hm
      exact frequently_bot hm
    exact le_of_forall_lt_imp_le_of_dense fun u hu =>
      le_limsup_of_frequently_le ((f u hu).mono fun _ h' => h'.le)
        (isBoundedUnder_of_eventually_le (Eventually.of_forall hc'))
  · rintro ⟨h,h'⟩ u hu
    exact (freq u).1 (frequently_lt_of_lt_limsup
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall hc)).isCoboundedUnder_le
      (hu.trans_le h'))

theorem Returns.mono {I : Type*} {R S : Set I} {c : I → ℝ} {a b : ℝ}
    (h : Returns R c a) (hrs : R ⊆ S) (hab : b ≤ a) : Returns S c b := by
  intro u hu F hf
  obtain ⟨r,hr,hf',e⟩ := h u (hu.trans_le hab) F hf
  exact ⟨r,hrs hr,hf',e⟩

variable {G : Type} [AddGroup G]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

def corr (μ : Measure X) (A : Set X) (T : X → X) : ℝ := μ.real (A ∩ T ⁻¹' A)

theorem prob_le_one [IsProbabilityMeasure μ] (A : Set X) : μ.real A ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- An action by measurable, probability-preserving maps; the inverse at g is the map at -g. -/
structure Action (G : Type) [AddGroup G] {X : Type*} [MeasurableSpace X] (μ : Measure X) where
  T : G → X → X
  zero : ∀ x, T 0 x = x
  add : ∀ g h x, T (g+h) x = T g (T h x)
  mp : ∀ g, MeasurePreserving (T g) μ μ

/-- Definition 1.1(iii). The same predicate is defined for all real exponents. -/
def Nice (R : Set ℕ) (s : ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    ∀ A : Set X, MeasurableSet A → 0 < μ.real A →
      Returns R (fun r => corr μ A ((T : X → X)^[r])) (μ.real A ^ s)

/-- Appendix B uses the cofinite filter on the discrete group, not an ordering. -/
def GroupNice (R : Set G) (s : ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : Action G μ)
    (A : Set X), MeasurableSet A → 0 < μ.real A →
      Returns R (fun r => corr μ A (T.T r)) (μ.real A ^ s)

theorem Nice.mono {R S : Set ℕ} {s t : ℝ} (h : Nice R s) (hr : R ⊆ S) (ht : s ≤ t) :
    Nice S t := by
  intro X m st μ pm T mp A ha hp
  exact (h μ T mp A ha hp).mono hr (Real.rpow_le_rpow_of_exponent_ge hp (prob_le_one _) ht)

theorem GroupNice.mono {R S : Set G} {s t : ℝ} (h : GroupNice R s) (hr : R ⊆ S) (ht : s ≤ t) :
    GroupNice S t := by
  intro X m st μ pm T A ha hp
  exact (h μ T A ha hp).mono hr (Real.rpow_le_rpow_of_exponent_ge hp (prob_le_one _) ht)

end Sharp
end
end

/-! ## Sharp.Incidence -/

/-! # Integrable incidence and edge averages -/

section

noncomputable section
open Finset MeasureTheory Real

namespace Sharp

open scoped Classical

variable {n : ℕ} {Ω : Type*}

def incidence (U : Cube n → Set Ω) (x : Ω) : Finset (Cube n) :=
  univ.filter fun v => x ∈ U v

@[simp] theorem mem_incidence {U : Cube n → Set Ω} {x : Ω} {v : Cube n} :
    v ∈ incidence U x ↔ x ∈ U v := by simp [incidence]

theorem incidence_id (U : Cube n → Set Ω) :
    (fun x => dens (incidence U x)) =
    fun x => (∑ v, (U v).indicator (fun _ => (1:ℝ)) x) / 2^n := by
  funext x
  simp [dens, incidence, Set.indicator]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem incidence_integral {U : Cube n → Set Ω} {a : ℝ}
    (hm : ∀ v, MeasurableSet (U v)) (ha : ∀ v, μ.real (U v) = a) :
    Integrable (fun x => dens (incidence U x)) μ ∧ (∫ x, dens (incidence U x) ∂μ) = a := by
  have hi : ∀ v ∈ (univ : Finset (Cube n)), Integrable ((U v).indicator (fun _ => (1:ℝ))) μ :=
    fun v _ => (integrable_const _).indicator (hm v)
  rw [incidence_id]
  refine ⟨(integrable_finsetSum _ hi).div_const _,?_⟩
  rw [integral_div, integral_finsetSum _ hi]
  simp_rw [fun i => integral_indicator_const (μ := μ) (1:ℝ) (hm i), ha, smul_eq_mul, mul_one]
  exact avg_const (n := n) _

theorem edge_integral {U : Cube n → Set Ω} {M : ℝ} {d : ℕ} (hd : d ≤ n)
    (hm : ∀ v, MeasurableSet (U v))
    (he : ∀ u v, distH u v = d → μ.real (U u ∩ U v) ≤ M) :
    Integrable (fun x => edgeProb (incidence U x) d) μ ∧
    (∫ x, edgeProb (incidence U x) d ∂μ) ≤ M := by
  let F := fun e : Cube n × Cube n => U e.1 ∩ U e.2
  have e : (fun x => edgeProb (incidence U x) d) =
      fun x => (∑ z ∈ edges n d, (F z).indicator (fun _ => (1:ℝ)) x) /
        (2^n*(n.choose d:ℝ)) := by
    funext x
    simp [edgeProb, within, F, Set.indicator]
  have hf (z) : MeasurableSet (F z) := (hm _).inter (hm _)
  have hi : ∀ z ∈ edges n d, Integrable ((F z).indicator (fun _ => (1:ℝ))) μ :=
    fun z _ => (integrable_const _).indicator (hf z)
  rw [e]
  refine ⟨(integrable_finsetSum _ hi).div_const _,?_⟩
  rw [integral_div, integral_finsetSum _ hi]
  simp_rw [fun i => integral_indicator_const (μ := μ) (1:ℝ) (hf i), smul_eq_mul, mul_one]
  have hc : (0:ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _ ∈ edges n d, M := by
      apply sum_le_sum
      rintro ⟨u,v⟩ h
      exact he u v (mem_edges.mp h)
    _ = _ := by rw [sum_const, ed_count, nsmul_eq_mul]; push_cast; ring

end Sharp
end
end

/-! ## Sharp.Block -/

/-! # Finite recurrence blocks -/

section

noncomputable section
open Finset Real Filter Topology

namespace Sharp

/-- A Hamming cube with an even distance, a precise exponent and an error allowance. -/
structure Block where
  n : ℕ
  d : ℕ
  p : ℝ
  err : ℝ
  dp : 0 < d
  dn : d < n
  ev : Even d
  big : 2 < p
  dist : (d:ℝ) = (1-1/p)*n
  error : 0 < err
  lower : ∀ B : Finset (Cube n), 2 ^ (1-p) * dens B ^ p - err ≤ edgeProb B d

namespace Block

variable (b : Block)

theorem dim : 0 < b.n := b.dp.trans b.dn

theorem pos : 0 < b.p := lt_trans (by norm_num) b.big

theorem ge_one : 1 ≤ b.p := le_trans (by norm_num) b.big.le

theorem above_half : (b.n:ℝ) < 2*b.d := by
  have h : (0:ℝ) < b.n := by exact_mod_cast b.dim
  have a := b.pos
  rw [b.dist]
  field_simp
  nlinarith [b.big]

theorem coef (p x : ℝ) (hx : 0 ≤ x) :
    (2:ℝ)^(1-p)*x^p = 2*(x/2)^p := by
  rw [Real.div_rpow hx (by norm_num), Real.rpow_sub (by norm_num : (0:ℝ)<2),
    Real.rpow_one]
  ring

end Block

theorem make_block (p ε : ℝ) (hp : 2 < p) (he : 0 < ε)
    (hq : ∃ A B : ℕ, 0 < B ∧ p = A / (B:ℝ)) (L : ℕ) :
    ∃ b : Block, b.p = p ∧ b.err = ε ∧ L ≤ b.n := by
  obtain ⟨A,B,hB,rfl⟩ := hq
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hba : B < A := by
    have h := (lt_div_iff₀ hb).mp hp
    exact_mod_cast (by linarith : (B:ℝ) < A)
  have ha : (0:ℝ) < A := by exact_mod_cast hB.trans hba
  have hsmall : 1/((A:ℝ)/B) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) hp
  obtain ⟨C,hC,N,hN⟩ := density_Frankl_Rodl (by positivity) hsmall
  have ht : Tendsto (fun n => C*logErr n) atTop (𝓝 0) := by simpa using logErr_tendsto.const_mul C
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds he))
  let r := M+N+L+1
  let n := 2*r*A
  let d := 2*r*(A-B)
  have hr : 0 < r := by unfold r; omega
  have hn : r ≤ n := by
    unfold n
    exact le_trans (by omega : r ≤ 2*r) (Nat.le_mul_of_pos_right _ (by omega))
  have hd : 0 < d := by unfold d; exact Nat.mul_pos (by omega) (by omega)
  have hdn : d < n := Nat.mul_lt_mul_of_pos_left (by omega : A-B < A) (by omega)
  have hev : Even d := by unfold d; rw [mul_assoc]; exact even_two_mul _
  have eq : (d:ℝ) = (1-1/((A:ℝ)/B))*n := by
    unfold d n
    rw [Nat.cast_mul, Nat.cast_sub hba.le]
    push_cast
    field_simp
  have herr : C * logErr n < ε := hM n (by unfold r at hn; omega)
  refine ⟨⟨n,d,_,ε,hd,hdn,hev,hp,eq,he,?_⟩,rfl,rfl,by change L ≤ n; unfold r at hn; omega⟩
  intro S
  rw [Block.coef _ _ (dens_nn S)]
  have h := hN n (by unfold r at hn; omega) d eq hev S
  rw [one_div_one_div] at h
  exact (sub_le_sub_left herr.le _).trans h

end Sharp
end
end

/-! ## Sharp.Tensor -/

/-! # Jensen and Cartesian powers, simultaneously for all ambient groups -/

section

noncomputable section
open Finset MeasureTheory Real

namespace Sharp

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem cartesian_events {I : Type*} {U : I → Set Ω} (hm : ∀ v, MeasurableSet (U v))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (k : ℕ) :
    ∃ (Y : Type u) (_m : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν)
      (V : I → Set Y), (∀ v, MeasurableSet (V v)) ∧
      (∀ v, ν.real (V v) = μ.real (U v) ^ k) ∧
      ∀ v w, ν.real (V v ∩ V w) = μ.real (U v ∩ U w) ^ k := by
  induction k with
  | zero => exact ⟨Ω,_,μ,inferInstance,fun _ => Set.univ,by simp⟩
  | succ k ih =>
    obtain ⟨Y,m,ν,hν,V,hv,hv',hv''⟩ := ih
    refine ⟨Y × Ω,_,ν.prod μ,inferInstance,fun v => V v ×ˢ U v,fun v => (hv v).prod (hm v),
      fun v => ?_,fun v w => ?_⟩
    · rw [measureReal_prod_prod,hv',pow_succ]
    · rw [Set.prod_inter_prod,measureReal_prod_prod,hv'',pow_succ]

theorem Block.test (b : Block) {U : Cube b.n → Set Ω} {a M : ℝ}
    (hm : ∀ v, MeasurableSet (U v)) (ha : ∀ v, μ.real (U v) = a)
    (he : ∀ u v, distH u v = b.d → μ.real (U u ∩ U v) ≤ M) :
    2 ^ (1-b.p) * a ^ b.p - b.err ≤ M := by
  let f := fun x => dens (incidence U x)
  obtain ⟨hf,heq⟩ := incidence_integral hm ha
  obtain ⟨hg,hg'⟩ := edge_integral b.dn.le hm he
  have hc : Continuous (fun x : ℝ => x^b.p) :=
    continuous_id.rpow_const (fun _ => Or.inr b.pos.le)
  have hi : Integrable (fun x => (f x)^b.p) μ := by
    apply (integrable_const (1:ℝ)).mono' (hc.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (dens_nn _) _)]
    exact Real.rpow_le_one (dens_nn _) (dens_le _) b.pos.le
  have hj : (∫ x, f x ∂μ) ^ b.p ≤ ∫ x, f x ^ b.p ∂μ :=
    (convexOn_rpow b.ge_one).map_integral_le hc.continuousOn isClosed_Ici
      (ae_of_all _ fun x => dens_nn _) hf hi
  change (∫ x, f x ∂μ) = a at heq
  rw [heq] at hj
  have h := integral_mono ((hi.const_mul ((2:ℝ)^(1-b.p))).sub (integrable_const b.err)) hg
    (show (fun x => (2:ℝ)^(1-b.p) * f x ^ b.p - b.err) ≤ _ from
      fun x => b.lower (incidence U x))
  simp only [Pi.sub_apply,integral_sub (hi.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at h
  exact (sub_le_sub (mul_le_mul_of_nonneg_left hj (by positivity)) le_rfl).trans (h.trans hg')

/-- The tensor estimate of Proposition 2.2 in event form. -/
theorem Block.tensor (b : Block) {U : Cube b.n → Set Ω} {a M : ℝ}
    (hm : ∀ v, MeasurableSet (U v)) (ha : ∀ v, μ.real (U v) = a)
    (he : ∀ u v, distH u v = b.d → μ.real (U u ∩ U v) ≤ M)
    (k : ℕ) :
    2 ^ (1-b.p) * a ^ ((k:ℝ)*b.p) - b.err ≤ M^k := by
  have ha' : 0 ≤ a := by rw [← ha 0]; exact measureReal_nonneg
  obtain ⟨Y,m,ν,hν,V,hv,hv',hv''⟩ := cartesian_events hm μ k
  rw [Real.rpow_natCast_mul ha']
  apply b.test (μ := ν) hv
  · intro v
    rw [hv', ha]
  · intro u v huv
    rw [hv'']
    exact pow_le_pow_left₀ measureReal_nonneg (he u v huv) _

end Sharp
end
end

/-! ## Sharp.Limit -/

/-! # Removing the constant at the endpoint exponent -/

section

noncomputable section
open Finset MeasureTheory Real Filter Topology

namespace Sharp

variable {s a : ℝ} {b : ℕ → Block} {M : ℕ → ℝ}

/-- A constant strictly greater than zero disappears on taking all Cartesian powers. -/
theorem tensor_eventually (ha : 0 < a)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (he : Tendsto (fun j => (b j).err) atTop (𝓝 0))
    (hm : ∀ j, 0 ≤ M j)
    (h : ∀ j k, 2 ^ (1-(b j).p) * a ^ ((k:ℕ)*(b j).p) - (b j).err ≤ M j ^ k)
    {u : ℝ} (hu : u < a ^ s) :
    ∀ᶠ j in atTop, u < M j := by
  by_cases hu' : u < 0
  · exact Eventually.of_forall fun j => hu'.trans_le (hm j)
  have hu0 := not_lt.mp hu'
  have ha' : 0 < a ^ s := Real.rpow_pos_of_pos ha _
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hu0 ha'.le)
    ((div_lt_one ha').mpr hu)
  obtain ⟨k,hk⟩ := (hlim.eventually_lt_const
    (show (0:ℝ) < 2 ^ (1-s) by positivity)).exists
  rw [div_pow, div_lt_iff₀ (by positivity), ← Real.rpow_mul_natCast ha.le, mul_comm s] at hk
  have t : Tendsto (fun j => (2:ℝ) ^ (1-(b j).p) * a ^ ((k:ℝ)*(b j).p) - (b j).err)
      atTop (𝓝 ((2:ℝ) ^ (1-s) * a^((k:ℝ)*s))) := by
    simpa only [sub_zero] using (((tendsto_const_nhds (x := (2:ℝ))).rpow
      (tendsto_const_nhds.sub hp) (Or.inl (by norm_num))).mul
      ((tendsto_const_nhds (x := a)).rpow (hp.const_mul (k:ℝ)) (Or.inl ha.ne'))).sub he
  filter_upwards [t.eventually_const_lt hk] with j hj
  by_contra! h'
  exact (hj.trans_le (h j k)).not_ge (pow_le_pow_left₀ (hm j) h' k)

/-- The liminf conclusion of Proposition 2.2, for an arbitrary sequence of admissible blocks. -/
theorem tensor_liminf (ha : 0 ≤ a) (hs : 0 < s)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (he : Tendsto (fun j => (b j).err) atTop (𝓝 0))
    (hm : ∀ j, 0 ≤ M j) (hm' : ∀ j, M j ≤ 1)
    (h : ∀ j k, 2 ^ (1-(b j).p) * a ^ ((k:ℕ)*(b j).p) - (b j).err ≤ M j ^ k) :
    a ^ s ≤ liminf M atTop := by
  have hub := (isBoundedUnder_of_eventually_le (Eventually.of_forall (f := atTop) hm')).isCoboundedUnder_ge
  rcases ha.eq_or_lt with h0|h0
  · rw [← h0, Real.zero_rpow hs.ne']
    exact le_liminf_of_le hub (Eventually.of_forall hm)
  · exact le_of_forall_lt_imp_le_of_dense fun u hu => le_liminf_of_le hub
      ((tensor_eventually h0 hp he hm h hu).mono fun _ h' => h'.le)

end Sharp
end
end

/-! ## Sharp.Catalogue -/

/-! # A universal countable list of labelled blocks for Section 5 -/

section

noncomputable section
open Finset Real Filter Topology

namespace Sharp

theorem positive_fraction {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ A B : ℕ, 0 < B ∧ a < A / (B:ℝ) ∧ (A:ℝ)/B < b := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hab
  rw [Rat.cast_def] at hq hq'
  have hd : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  have hnum : (0:ℝ) < q.num := (mul_pos ha hd).trans ((lt_div_iff₀ hd).mp hq)
  have hn : 0 < q.num := by exact_mod_cast hnum
  refine ⟨q.num.toNat,q.den,q.den_pos,?_⟩
  rw [show (q.num.toNat:ℝ) = q.num by exact_mod_cast Int.toNat_of_nonneg hn.le]
  exact ⟨hq,hq'⟩

def smallErr (j : ℕ) := 1/((j:ℝ)+1)

theorem smallErr_pos (j : ℕ) : 0 < smallErr j := by unfold smallErr; positivity

theorem smallErr_limit : Tendsto smallErr atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def tag (j : ℕ) : ℝ :=
  let q := ((j.unpair.1.unpair.1 : ℕ):ℝ) / j.unpair.1.unpair.2
  if 2 < q then q else 3

theorem tag_big (j : ℕ) : 2 < tag j := by
  unfold tag
  dsimp only
  split <;> first | assumption | norm_num

theorem tag_dense {s : ℝ} (hs : 2 < s) (j : ℕ) :
    ∃ i, j ≤ i ∧ s < tag i ∧ tag i < s + smallErr j := by
  obtain ⟨A,B,_,ha,hb⟩ := positive_fraction (by linarith : 0 < s)
    (lt_add_of_pos_right _ (smallErr_pos j))
  refine ⟨Nat.pair (Nat.pair A B) j, Nat.right_le_pair .., ?_⟩
  simp only [tag, Nat.unpair_pair, ite_eq_left (hs.trans ha)]
  exact ⟨ha,hb⟩


theorem exists_tag_block (i : ℕ) :
    ∃ b : Block, tag i < b.p ∧ b.p < tag i + smallErr i ∧ b.err = smallErr i ∧ i ≤ b.n := by
  have h := tag_big i
  obtain ⟨A,B,hB,ha,hb⟩ := positive_fraction (by linarith : 0 < tag i)
    (lt_add_of_pos_right _ (smallErr_pos i))
  obtain ⟨b,hp,he,hn⟩ := make_block _ _ (h.trans ha) (smallErr_pos i) ⟨A,B,hB,rfl⟩ i
  exact ⟨b,hp.symm ▸ ha,hp.symm ▸ hb,he,hn⟩

def blockAt (i : ℕ) : Block := (exists_tag_block i).choose

theorem blockAt_spec (i : ℕ) :
    tag i < (blockAt i).p ∧ (blockAt i).p < tag i + smallErr i ∧
    (blockAt i).err = smallErr i ∧ i ≤ (blockAt i).n :=
  (exists_tag_block i).choose_spec

/-- One list works simultaneously for the continuum of exponents. -/
theorem catalogue_limit {s : ℝ} (hs : 2 < s) :
    ∃ i : ℕ → ℕ, Tendsto i atTop atTop ∧ (∀ j, s < tag (i j)) ∧
      Tendsto (fun j => (blockAt (i j)).p) atTop (𝓝 s) ∧
      Tendsto (fun j => (blockAt (i j)).err) atTop (𝓝 0) := by
  choose i hi hl hu using tag_dense hs
  have ht : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  have he : Tendsto (fun j => smallErr (i j)) atTop (𝓝 0) := smallErr_limit.comp ht
  refine ⟨i,ht,hl,?_,by simp_rw [fun a => (blockAt_spec a).2.2.1]; exact he⟩
  have ht' : Tendsto (fun j => s + smallErr j + smallErr (i j)) atTop (𝓝 s) := by
    simpa only [add_zero] using ((tendsto_const_nhds (x := s)).add smallErr_limit).add he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun j => ((hl j).trans (blockAt_spec _).1).le) fun j =>
    (blockAt_spec _).2.1.le.trans (add_le_add_left (hu j).le _)

end Sharp
end
end

/-! ## Sharp.ReturnBlocks -/

/-! # From blocks to recurrence in probability spaces -/

section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem Block.max_edge (b : Block) (U : Cube b.n → Set X) (μ : Measure X) :
    ∃ x y, distH x y = b.d ∧
      ∀ u v, distH u v = b.d → μ.real (U u ∩ U v) ≤ μ.real (U x ∩ U y) := by
  have h : (edges b.n b.d).Nonempty :=
    card_pos.mp ((ed_count b.n b.d).symm ▸
      Nat.mul_pos (pow_pos (by decide) _) (Nat.choose_pos b.dn.le) : 0 < #(edges b.n b.d))
  obtain ⟨⟨x,y⟩,hxy,hmax⟩ := exists_max_image _ (fun z => μ.real (U z.1 ∩ U z.2)) h
  exact ⟨x,y,mem_edges.mp hxy,fun u v huv => hmax (u,v) (mem_edges.mpr huv)⟩

theorem returns_blocks {s a : ℝ} (hs : 2 < s) (ha : 0 < a)
    {I : Type*} {R : Set I} {c : I → ℝ}
    (U : ∀ i, Cube (blockAt i).n → Set X)
    (hm : ∀ i v, MeasurableSet (U i v))
    (hd : ∀ i v, μ.real (U i v) = a)
    (hesc : ∀ F : Set I, F.Finite → ∀ᶠ i in atTop, s < tag i →
      ∀ x y, distH x y = (blockAt i).d → ∃ r ∈ R, r ∉ F ∧
        c r = μ.real (U i x ∩ U i y)) :
    Returns R c (a^s) := by
  obtain ⟨i,hi,hl,hp,he⟩ := catalogue_limit hs
  choose x y hxy hmax using fun j => (blockAt (i j)).max_edge (U (i j)) μ
  let M := fun j => μ.real (U (i j) (x j) ∩ U (i j) (y j))
  intro u hu F hf
  have ht : ∀ᶠ j in atTop, u < M j :=
    tensor_eventually ha hp he (fun _ => measureReal_nonneg)
      (fun j => (blockAt (i j)).tensor (hm _) (hd _) (hmax j)) hu
  obtain ⟨j,hj,he'⟩ := (ht.and (hi.eventually (hesc F hf))).exists
  obtain ⟨r,hr,hf',e⟩ := he' (hl j) _ _ (hxy j)
  exact ⟨r,hr,hf',by rw [e]; exact hj⟩

end Sharp
end
end

/-! ## Sharp.Orbit -/

/-! # The orbit calculation, Proposition 2.2 and Section 5 -/

section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} {A : Set X}

def autocorr (μ : Measure X) (T : X → X) (A : Set X) (r : ℕ) := corr μ A (T^[r])

omit [IsProbabilityMeasure μ] in
theorem orbit_gap (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (m n : ℕ) :
    autocorr μ T A (Nat.dist m n) = μ.real (T^[m] ⁻¹' A ∩ T^[n] ⁻¹' A) := by
  have h (m n : ℕ) (hmn : m ≤ n) :
      autocorr μ T A (Nat.dist m n) = μ.real (T^[m] ⁻¹' A ∩ T^[n] ⁻¹' A) := by
    rw [Nat.dist_eq_sub_of_le hmn, autocorr, corr,
      ← (hT.iterate m).measureReal_preimage
        (hA.inter ((hT.iterate (n-m)).measurable hA)).nullMeasurableSet,
      Set.preimage_inter, ← Set.preimage_comp, ← Function.iterate_add, Nat.sub_add_cancel hmn]
  rcases le_total m n with hm|hm
  · exact h _ _ hm
  · rw [Nat.dist_comm, Set.inter_comm]; exact h _ _ hm

/-- The actual finite maximum over a block of times, not the average over cube edges. -/
def maxReturn (μ : Measure X) (T : X → X) (A : Set X) (D : Finset ℕ) (h : D.Nonempty) :=
  D.sup' h (autocorr μ T A)

theorem block_power (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (b : Block) (φ : Cube b.n → ℕ) (D : Finset ℕ) (hD : D.Nonempty)
    (he : ∀ x y, distH x y = b.d → Nat.dist (φ x) (φ y) ∈ D) (k : ℕ) :
    2 ^ (1-b.p) * μ.real A ^ ((k:ℝ)*b.p) - b.err ≤ maxReturn μ T A D hD ^ k := by
  apply b.tensor (U := fun x => T^[φ x] ⁻¹' A) (μ := μ)
  · exact fun x => (hT.iterate _).measurable hA
  · exact fun x => (hT.iterate _).measureReal_preimage hA.nullMeasurableSet
  · intro x y hxy
    rw [← orbit_gap hT hA]
    exact le_sup' (autocorr μ T A) (he x y hxy)

/-- The liminf estimate needs no separation assumption on scales. -/
theorem block_liminf (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    {s : ℝ} (hs : 0 < s) (b : ℕ → Block)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (he : Tendsto (fun j => (b j).err) atTop (𝓝 0))
    (φ : ∀ j, Cube (b j).n → ℕ) (D : ℕ → Finset ℕ) (hD : ∀ j, (D j).Nonempty)
    (hg : ∀ j x y, distH x y = (b j).d → Nat.dist (φ j x) (φ j y) ∈ D j) :
    μ.real A ^ s ≤ liminf (fun j => maxReturn μ T A (D j) (hD j)) atTop := by
  refine tensor_liminf measureReal_nonneg hs hp he ?_ ?_
    (fun j => block_power hT hA (b j) (φ j) (D j) (hD j) (hg j))
  · intro j
    obtain ⟨r,hr⟩ := hD j
    exact le_sup'_of_le _ hr measureReal_nonneg
  · intro j
    exact sup'_le _ _ fun r _ => prob_le_one _

theorem nice_of_layout {s : ℝ} (hs : 2 < s) {R : Set ℕ}
    (φ : ∀ i, Cube (blockAt i).n → ℕ)
    (h : ∀ i, s < tag i → ∀ x y, distH x y = (blockAt i).d →
      Nat.dist (φ i x) (φ i y) ∈ R ∧ i ≤ Nat.dist (φ i x) (φ i y)) :
    Nice R s := by
  intro X m st μ pm T hT A hA ha
  apply returns_blocks hs ha (μ := μ) (fun i x => (T : X → X)^[φ i x] ⁻¹' A)
    (fun i x => (hT.iterate _).measurable hA)
    (fun i x => (hT.iterate _).measureReal_preimage hA.nullMeasurableSet)
  intro F hf
  obtain ⟨N,hN⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop N] with i hi hi' x y hxy
  have e := h i hi' x y hxy
  exact ⟨_, e.1, fun hmem => (hi.trans_le e.2).not_ge (hN hmem), orbit_gap hT hA _ _⟩

end Sharp
end
end

/-! ## Sharp.FiniteLaw -/

/-! # Finite Gaussian laws under arbitrary index maps -/

section

noncomputable section
open MeasureTheory Matrix WithLp Module ProbabilityTheory

namespace Sharp

open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [Fintype J]

/-- Pulling back a vector along any index map, not necessarily injective. -/
def selectCLM (f : J → I) : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (𝕜 := ℝ) (f j))

omit [Fintype I] [Fintype J] in
@[simp] theorem selectCLM_apply (f : J → I) (x : EuclideanSpace ℝ I) (j : J) :
    selectCLM f x j = x (f j) := rfl

variable [DecidableEq I] [DecidableEq J]

/-- This extends the argument for `measurePreserving_restrict₂_multivariateGaussian`
in mathlib's Gaussian/Multivariate.lean (Rémy Degenne, Etienne Marion; Apache 2.0)
from nested finite sets to arbitrary finite reindexings. -/
theorem select_gaussian {S : Matrix I I ℝ} (hS : S.PosSemidef) (f : J → I) :
    MeasurePreserving (selectCLM f) (multivariateGaussian 0 S)
      (multivariateGaussian 0 (S.submatrix f f)) where
  measurable := by fun_prop
  map_eq := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian, map_zero]
      exact IsGaussian.integrable_id
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covariance_map]
    · have he (i : J) : (fun u => ⟪(EuclideanSpace.basisFun J ℝ).toBasis i, u⟫) ∘
          selectCLM f = fun u => u (f i) := by ext; simp [PiLp.inner_apply]
      simp_rw [he, covariance_eval_multivariateGaussian hS,
        covarianceBilin_multivariateGaussian (hS.submatrix _)]
      simp
    any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
    · fun_prop
    · exact IsGaussian.memLp_two_id

/-- Centered law on a finite product of real lines. -/
def normalLaw (S : Matrix I I ℝ) : ProbabilityMeasure (I → ℝ) :=
  ⟨(multivariateGaussian 0 S).map ofLp, inferInstance⟩

theorem select_law {S : Matrix I I ℝ} (hS : S.PosSemidef) (f : J → I) :
    MeasurePreserving (fun (x : I → ℝ) j => x (f j)) (normalLaw S : Measure (I → ℝ))
      (normalLaw (S.submatrix f f) : Measure (J → ℝ)) where
  measurable := by fun_prop
  map_eq := by
    change (((multivariateGaussian 0 S).map ofLp).map _) =
      (multivariateGaussian 0 (S.submatrix f f)).map ofLp
    rw [← (select_gaussian hS f).map_eq, Measure.map_map, Measure.map_map]
    · rfl
    all_goals fun_prop

theorem eval_law {S : Matrix I I ℝ} (hS : S.PosSemidef) (i : I) :
    MeasurePreserving (fun x : I → ℝ => x i) (normalLaw S : Measure (I → ℝ))
      (gaussianReal 0 (S i i).toNNReal) where
  measurable := measurable_pi_apply i
  map_eq := by
    change (((multivariateGaussian 0 S).map ofLp).map _) = _
    rw [Measure.map_map (measurable_pi_apply i) (by fun_prop)]
    exact (measurePreserving_eval_multivariateGaussian hS (i := i) (μ := 0)).map_eq

end Sharp
end
end

/-! ## Sharp.Extension -/

/-! # A countable extension theorem via compactness of couplings -/

section

noncomputable section
open MeasureTheory Set

namespace Sharp

open scoped ENNReal
variable {G : Type} [Countable G]

/-- Uniform tightness of every coupling of the prescribed one-dimensional law. -/
theorem tight_coordinates (m : Measure ℝ) [IsFiniteMeasure m] :
    IsTightMeasureSet {ν : Measure (G → ℝ) | ∀ g, ν.map (fun x => x g) = m} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' G
  have h (g : G) : ∃ K : Set ℝ, IsCompact K ∧ m Kᶜ ≤ δ g := by
    obtain ⟨K,hk,hk'⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := m)) (δ g) (by exact_mod_cast hδ g)
    exact ⟨K,hk,hk' m (mem_singleton _)⟩
  choose K hk hk' using h
  refine ⟨_,isCompact_pi_infinite (X := fun _ => ℝ) hk,?_⟩
  intro ν hν
  have hh : ({x : G → ℝ | ∀ g, x g ∈ K g}ᶜ : Set (G → ℝ)) =
      ⋃ g, (fun x : G → ℝ => x g) ⁻¹' (K g)ᶜ := by ext; simp
  rw [hh]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum ?_).trans hδ'.le)
  intro g
  rw [← Measure.map_apply (measurable_pi_apply g) (hk g).isClosed.measurableSet.compl, hν g]
  exact hk' g

theorem extend_marginals (m : Measure ℝ) [IsFiniteMeasure m]
    (P : ∀ J : Finset G, ProbabilityMeasure (J → ℝ))
    (h : ∀ I : Finset G, ∃ ν : ProbabilityMeasure (G → ℝ),
      (∀ g, (ν : Measure (G → ℝ)).map (fun x => x g) = m) ∧
      ∀ J ⊆ I, ν.map (J.restrict (π := fun _ => ℝ)) = P J) :
    ∃ ν : ProbabilityMeasure (G → ℝ), ∀ J : Finset G,
      ν.map (J.restrict (π := fun _ => ℝ)) = P J := by
  classical
  let S := {ν : ProbabilityMeasure (G → ℝ) |
    ∀ g, (ν : Measure (G → ℝ)).map (fun x => x g) = m}
  have hc : IsCompact (closure S) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply (tight_coordinates (G := G) m).subset
    rintro _ ⟨ν,hν,rfl⟩
    exact hν
  let C := fun J : Finset G => {ν : ProbabilityMeasure (G → ℝ) |
    ν.map (J.restrict (π := fun _ => ℝ)) = P J}
  have hcl (J : Finset G) : IsClosed (C J) :=
    isClosed_eq (ProbabilityMeasure.continuous_map (J.continuous_restrict (A := fun _ => ℝ)))
      continuous_const
  have hf (s : Finset (Finset G)) : (closure S ∩ ⋂ J ∈ s, C J).Nonempty := by
    obtain ⟨ν,hν,hν'⟩ := h (s.biUnion id)
    refine ⟨ν,subset_closure hν,mem_iInter₂.mpr fun J hJ => hν' _ ?_⟩
    exact fun g hg => Finset.mem_biUnion.mpr ⟨J,hJ,hg⟩
  obtain ⟨ν,_,hν⟩ := hc.inter_iInter_nonempty C hcl hf
  exact ⟨ν,fun J => mem_iInter.mp hν J⟩

end Sharp
end
end

/-! ## Sharp.Joint -/

/-! # Realizing arbitrary real positive-definite covariances -/

section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix

namespace Sharp

variable {G : Type} [AddGroup G]

def covMat {I : Type} (c : G → ℝ) (v : I → G) : Matrix I I ℝ :=
  Matrix.of fun i j => c (v i - v j)

@[simp] theorem covMat_apply {I : Type} (c : G → ℝ) (v : I → G) (i j : I) :
    covMat c v i j = c (v i - v j) := rfl

/-- Normalized even positive-definite function. All finite index lists are tested. -/
structure Covariance (c : G → ℝ) : Prop where
  norm : c 0 = 1
  even : ∀ g, c (-g) = c g
  psd : ∀ {I : Type} [Fintype I] (v : I → G), (covMat c v).PosSemidef

def Joint (c : G → ℝ) (μ : Measure (G → ℝ)) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (v : I → G),
    MeasurePreserving (fun (x : G → ℝ) i => x (v i)) μ
      (normalLaw (covMat c v) : Measure (I → ℝ))

variable {c : G → ℝ} {μ : Measure (G → ℝ)}

def finiteFamily (c : G → ℝ) (I : Finset G) : ProbabilityMeasure (I → ℝ) := by
  classical
  exact normalLaw (covMat c (fun i : I => (i:G)))

theorem Covariance.realize [Countable G] (hc : Covariance c) :
    ∃ ν : ProbabilityMeasure (G → ℝ), Joint c ν := by
  classical
  have h (I : Finset G) : ∃ ν : ProbabilityMeasure (G → ℝ),
      (∀ g, (ν : Measure (G → ℝ)).map (fun x => x g) = gaussianReal 0 1) ∧
      ∀ J ⊆ I, ν.map (J.restrict (π := fun _ => ℝ)) = finiteFamily c J := by
    let K := insert (0:G) I
    let f : G → K := fun g => if h : g ∈ K then ⟨g,h⟩ else ⟨0,Finset.mem_insert_self ..⟩
    let v : K → G := Subtype.val
    let L := normalLaw (covMat c v)
    let e := fun (x : K → ℝ) (g : G) => x (f g)
    have hme : Measurable e := Measurable.of_eval fun g => measurable_pi_apply (f g)
    refine ⟨L.map e,fun g => ?_,fun J hj => ?_⟩
    · rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (measurable_pi_apply _) hme]
      have h' := (eval_law (hc.psd v) (f g)).map_eq
      simp only [covMat_apply, sub_self, hc.norm, Real.toNNReal_one] at h'
      exact h'
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map (Finset.measurable_restrict _) hme]
      let w := fun j : J => f j
      have hw : (covMat c v).submatrix w w = covMat c (fun j : J => (j:G)) := by
        have he (j : J) : v (w j) = j := by
          have : (j:G) ∈ K := Finset.mem_insert_of_mem (hj j.2)
          simp [v,w,f,this]
        ext i j
        simp only [Matrix.submatrix_apply, covMat_apply, he]
      have h' := (select_law (hc.psd v) w).map_eq
      rw [hw] at h'
      exact h'
  obtain ⟨ν,hν⟩ := extend_marginals _ _ h
  refine ⟨ν,?_⟩
  intro I i di v
  let J := Finset.univ.image v
  let f := fun i => (⟨v i,Finset.mem_image_of_mem v (Finset.mem_univ i)⟩ : J)
  have hJ : MeasurePreserving (J.restrict (π := fun _ => ℝ)) (ν : Measure (G → ℝ))
      (finiteFamily c J : Measure (J → ℝ)) :=
    ⟨J.measurable_restrict,congrArg (fun P : ProbabilityMeasure (J → ℝ) => P.toMeasure) (hν J)⟩
  exact (select_law (hc.psd (fun j : J => (j:G))) f).comp hJ

end Sharp
end
end

/-! ## Sharp.Stationary -/

/-! # Stationarity without a commutativity assumption -/

section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace Sharp

variable {G : Type} [AddGroup G] {c : G → ℝ} {μ : Measure (G → ℝ)}

def shift (g : G) (x : G → ℝ) (h : G) := x (h+g)

theorem shift_measurable (g : G) : Measurable (shift g) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem Joint.stationary (hj : Joint c μ) (g : G) :
    MeasurePreserving (shift g) μ μ := by
  classical
  let P := fun I : Finset G => (finiteFamily c I : Measure (I → ℝ))
  have hμ : IsProjectiveLimit (α := fun _ => ℝ) μ P :=
    fun I => (hj (fun i : I => (i:G))).map_eq
  refine ⟨shift_measurable g, IsProjectiveLimit.unique (α := fun _ => ℝ) ?_ hμ⟩
  intro I
  rw [Measure.map_map I.measurable_restrict (shift_measurable g)]
  have h := (hj (fun i : I => (i:G)+g)).map_eq
  have e : covMat c (fun i : I => (i:G)+g) = covMat c (fun i : I => (i:G)) := by
    ext i j
    simp [add_sub_add_right_eq_sub]
  rw [e] at h
  exact h

def Joint.system (hj : Joint c μ) : Action G μ where
  T := shift
  zero x := by ext; simp [shift]
  add g h x := by ext; simp [shift,add_assoc]
  mp := hj.stationary

theorem Joint.coordinate (hj : Joint c μ) (hc : Covariance c) (g : G) :
    MeasurePreserving (fun x : G → ℝ => x g) μ (gaussianReal 0 1) := by
  let v := fun _ : Unit => g
  have h := (eval_law (hc.psd v) ()).comp (hj v)
  simp only [covMat_apply, sub_self, hc.norm, Real.toNNReal_one] at h
  exact h

end Sharp
end
end

/-! ## Sharp.NormalSum -/

/-! # Two-coordinate sum in a multivariate normal law -/

section

noncomputable section
open MeasureTheory Matrix WithLp Module ProbabilityTheory

namespace Sharp

open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]

theorem sum_law {S : Matrix I I ℝ} (hS : S.PosSemidef) (i j : I) :
    MeasurePreserving (fun x : I → ℝ => x i + x j) (normalLaw S : Measure (I → ℝ))
      (gaussianReal 0 (S i i + 2 * S i j + S j j).toNNReal) where
  measurable := by fun_prop
  map_eq := by
    change (((multivariateGaussian 0 S).map ofLp).map _) = _
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := I)
    change (multivariateGaussian 0 S).map (p i + p j) = _
    rw [IsGaussian.map_eq_gaussianReal, ContinuousLinearMap.integral_comp_id_comm,
      integral_id_multivariateGaussian, map_zero]
    · have hl (k : I) : MemLp (fun x : EuclideanSpace ℝ I => x k) 2
          (multivariateGaussian 0 S) :=
        (p k).comp_memLp' IsGaussian.memLp_two_id
      change gaussianReal 0 (Var[fun x => x i + x j; multivariateGaussian 0 S]).toNNReal = _
      rw [variance_fun_add (hl i) (hl j), variance_eval_multivariateGaussian hS,
        variance_eval_multivariateGaussian hS, covariance_eval_multivariateGaussian hS]
    · exact IsGaussian.integrable_id

end Sharp
end
end

/-! ## Sharp.Tail -/

/-! # Explicit one-dimensional Gaussian tail estimates -/

section

noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Topology

namespace Sharp

open scoped NNReal

def tailC : ℝ := exp (-3/2) / √(2*π)
def tailLower (u : ℝ) := tailC * u⁻¹ * exp (-u^2/2)
def tailUpper (q u : ℝ) := exp (-q*u^2/2)

theorem tailC_pos : 0 < tailC := by unfold tailC; positivity
theorem tailLower_pos {u : ℝ} (hu : 1 ≤ u) : 0 < tailLower u := by
  have : 0 < u := by linarith
  have := tailC_pos
  unfold tailLower
  positivity

theorem std_tail {u : ℝ} (hu : 1 ≤ u) :
    tailLower u ≤ (gaussianReal 0 1).real (Ioi u) := by
  have hup : 0 < u := by linarith
  have hu' := inv_pos.mpr hup
  let s := Ioc u (u+u⁻¹)
  let k := tailC * exp (-u^2/2)
  have hk (x : ℝ) (hx : x ∈ s) : k ≤ gaussianPDFReal 0 1 x := by
    have h : x^2 ≤ u^2 + 3 := by
      have h1 : x^2 ≤ (u+u⁻¹)^2 := pow_le_pow_left₀ (hup.trans hx.1).le hx.2 _
      have h2 : (u⁻¹)^2 ≤ 1 := pow_le_one₀ hu'.le (inv_le_one_of_one_le₀ hu)
      nlinarith [mul_inv_cancel₀ hup.ne']
    simp only [k,tailC,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero]
    rw [div_eq_mul_inv,mul_comm (exp _),mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  have hs : s ⊆ Ioi u := fun _ hx => hx.1
  apply le_trans _ (measureReal_mono (μ := gaussianReal 0 1) hs)
  rw [Measure.real,gaussianReal_apply_eq_integral 0 one_ne_zero,ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine le_trans ?_ (setIntegral_mono_on (integrableOn_const (by simp [s]) : IntegrableOn
    (fun _ => k) s volume) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc hk)
  rw [setIntegral_const, smul_eq_mul, show volume.real s = u⁻¹ by
    simp [s,Real.volume_real_Ioc,hu'.le]]
  unfold tailLower k
  exact le_of_eq (by ring)


theorem gaussian_chernoff (v : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    (gaussianReal 0 v).real (Ioi u) ≤ exp ((v:ℝ)*t^2/2 - t*u) := by
  have hi := integral_mono
    ((integrable_const (μ := gaussianReal 0 v) (exp (t*u))).indicator measurableSet_Ioi)
    (integrable_exp_mul_gaussianReal t)
    (show (Ioi u).indicator (fun _ => exp (t*u)) ≤ fun x => exp (t*x) from by
      intro x
      by_cases hx : x ∈ Ioi u
      · simpa [hx] using mul_le_mul_of_nonneg_left (le_of_lt hx) ht
      · simp [hx,(exp_pos _).le])
  rw [integral_indicator_const _ measurableSet_Ioi,smul_eq_mul] at hi
  change _ ≤ mgf id (gaussianReal 0 v) t at hi
  simp only [mgf_id_gaussianReal,zero_mul,zero_add] at hi
  rwa [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]

theorem sum_tail {u a : ℝ} (ha : a < 1) (hu : 1 ≤ u) :
    (gaussianReal 0 (Real.toNNReal (2*(1-a)))).real (Ioi (2*u)) ≤ tailUpper (2/(1-a)) u := by
  have h : 0 < 1-a := sub_pos.mpr ha
  have hp : 0 < u := by linarith
  refine (gaussian_chernoff _ (div_pos hp h).le _).trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 2*(1-a)), tailUpper]
  congr 1
  field_simp
  ring


theorem tail_ratio {t q : ℝ} (ht : t < q) :
    Tendsto (fun u => tailUpper q u / tailLower u ^ t) atTop (𝓝 0) := by
  have hC := tailC_pos
  have h : 0 < (q-t)/2 := by linarith
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero t _ h).div_const (tailC^t)
  rw [zero_div] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop 1] with u hu
    exact div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (tailLower_pos hu).le _)
  · filter_upwards [eventually_ge_atTop 1] with u hu
    have hp : 0 < u := by linarith
    have hq : tailUpper q u / tailLower u ^ t =
        u^t * exp (-((q-t)/2)*u^2) / tailC^t := by
      rw [tailLower, tailUpper, mul_rpow (by positivity) (by positivity),
        mul_rpow hC.le (by positivity), inv_rpow hp.le, ← exp_mul,
        show -((q-t)/2)*u^2 = -q*u^2/2 - (-u^2/2)*t by ring, Real.exp_sub]
      field_simp
    rw [hq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by nlinarith : u ≤ u^2)
        (neg_nonpos.mpr h.le))) (by positivity)

end Sharp
end
end

/-! ## Sharp.GaussianEvents -/

/-! # Gaussian exceedances and the uniform ratio limit -/

section

noncomputable section
open Real MeasureTheory ProbabilityTheory Set Filter Topology

namespace Sharp

variable {G : Type} [AddGroup G] {c : G → ℝ} {μ : Measure (G → ℝ)}
  {a u : ℝ}

def exceed (u : ℝ) : Set (G → ℝ) := (fun x => x 0) ⁻¹' Ioi u

theorem measurable_exceed (u : ℝ) : MeasurableSet (exceed (G := G) u) :=
  (measurable_pi_apply _) measurableSet_Ioi

theorem Joint.exceed_lower (hj : Joint c μ) (hc : Covariance c) (hu : 1 ≤ u) :
    tailLower u ≤ μ.real (exceed u) := by
  rw [exceed, (hj.coordinate hc 0).measureReal_preimage measurableSet_Ioi.nullMeasurableSet]
  exact std_tail hu

theorem Joint.pair_sum (hj : Joint c μ) (hc : Covariance c) {r : G} (hr : c r = -a) :
    MeasurePreserving (fun x : G → ℝ => x r + x 0) μ
      (gaussianReal 0 (Real.toNNReal (2*(1-a)))) := by
  let v : Bool → G := fun b => if b then r else 0
  have h := (sum_law (hc.psd v) true false).comp (hj v)
  have he : covMat c v true true + 2 * covMat c v true false + covMat c v false false =
      2*(1-a) := by simp [v,hc.norm,hr]; ring
  rw [he] at h
  exact h

theorem Joint.exceed_upper [IsProbabilityMeasure μ] (hj : Joint c μ)
    (hc : Covariance c) {r : G} (hr : c r = -a) (ha : a < 1) (hu : 1 ≤ u) :
    corr μ (exceed u) (shift r) ≤ tailUpper (2/(1-a)) u := by
  have h : exceed u ∩ shift r ⁻¹' exceed u ⊆ (fun x : G → ℝ => x r + x 0) ⁻¹' Ioi (2*u) := by
    intro x hx
    change u < x 0 ∧ u < x (0+r) at hx
    rw [zero_add] at hx
    change 2*u < x r + x 0
    linarith
  refine (measureReal_mono (μ := μ) h).trans ?_
  rw [(hj.pair_sum hc hr).measureReal_preimage measurableSet_Ioi.nullMeasurableSet]
  exact sum_tail ha hu

variable {I : Type*} {E : Set I} {q t : ℝ}

theorem tail_sup_limit (hE : E.Nonempty)
    (m : ℝ → ℝ) (p : ℝ → I → ℝ) (hm : ∀ u ≥ 1, tailLower u ≤ m u)
    (hp : ∀ u ≥ 1, ∀ r ∈ E, 0 ≤ p u r ∧ p u r ≤ tailUpper q u)
    (ht : 0 ≤ t) (ht' : t < q) :
    Tendsto (fun u => sSup ((fun r => p u r / m u ^ t) '' E)) atTop (𝓝 0) := by
  have he : ∀ᶠ u : ℝ in atTop,
      0 ≤ sSup ((fun r => p u r / m u ^ t) '' E) ∧
      sSup ((fun r => p u r / m u ^ t) '' E) ≤ tailUpper q u / tailLower u ^ t := by
    filter_upwards [eventually_ge_atTop 1] with u hu
    have hl := tailLower_pos hu
    have hm' := hl.trans_le (hm u hu)
    have hu' : tailUpper q u / tailLower u ^ t ∈
        upperBounds ((fun r => p u r / m u ^ t) '' E) := by
      rintro _ ⟨r,hr,rfl⟩
      exact (div_le_div_of_nonneg_right (hp u hu r hr).2 (by positivity : 0 ≤ m u ^ t)).trans
        (div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
          (Real.rpow_le_rpow hl.le (hm u hu) ht))
    obtain ⟨r,hr⟩ := hE
    exact ⟨le_csSup_of_le ⟨_,hu'⟩ (mem_image_of_mem _ hr)
      (div_nonneg (hp u hu r hr).1 (by positivity)),
      csSup_le ⟨_,mem_image_of_mem _ hr⟩ hu'⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tail_ratio ht') (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

end Sharp
end
end

/-! ## Sharp.TimeChange -/

/-! # From natural-number recurrence to integer actions -/

section

noncomputable section
open MeasureTheory

namespace Sharp

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : Type} [AddGroup G]

def Action.equiv (S : Action G μ) (g : G) : X ≃ᵐ X where
  toFun := S.T g
  invFun := S.T (-g)
  left_inv x := by rw [← S.add, neg_add_cancel,S.zero]
  right_inv x := by rw [← S.add, add_neg_cancel,S.zero]
  measurable_toFun := (S.mp g).measurable
  measurable_invFun := (S.mp _).measurable

theorem Action.iter (S : Action ℤ μ) (n : ℕ) : (S.T 1)^[n] = S.T (n:ℤ) := by
  induction n with
  | zero => ext; simp [S.zero]
  | succ n ih =>
    ext x
    rw [Function.iterate_succ_apply, ih, Nat.cast_succ,S.add]

def times (R : Set ℕ) : Set ℤ := (fun n : ℕ => (n:ℤ)) '' R

theorem Nice.integer {R : Set ℕ} {s : ℝ} (h : Nice R s) : GroupNice (times R) s := by
  intro X m st μ pm S A ha hp u hu F hf
  have hF := hf.preimage (f := fun n : ℕ => (n:ℤ)) (by
    intro n _ k _ hn
    change (n:ℤ) = (k:ℤ) at hn
    exact_mod_cast hn)
  obtain ⟨r,hr,hr',e⟩ := h μ (S.equiv 1) (S.mp 1) A ha hp u hu _ hF
  refine ⟨r,⟨r,hr,rfl⟩,hr',?_⟩
  change u < corr μ A (S.T (r:ℤ))
  rw [← S.iter]
  exact e

end Sharp
end
end

/-! ## Sharp.Obstruction -/

/-! # Proposition 4.1 and its countable group extension -/

section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Sharp

variable {G : Type} [AddGroup G] [Countable G] {c : G → ℝ}
  {E : Set G} {a t : ℝ}

set_option maxHeartbeats 650000 in
theorem obstruction_not_nice (hc : Covariance c) (hr : ∀ r ∈ E, c r = -a)
    (ha : a < 1) (ht : 0 ≤ t) (ht' : t < 2/(1-a)) :
    ¬ GroupNice E t := by
  intro h
  obtain ⟨ν,hν⟩ := hc.realize
  obtain ⟨u,hu,hle⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tail_ratio ht').eventually_lt_const zero_lt_one)).exists
  have hl := hν.exceed_lower hc hu
  have hp := tailLower_pos hu
  have hlt := ((div_lt_one (Real.rpow_pos_of_pos hp t)).mp hle).trans_le
    (Real.rpow_le_rpow hp.le hl ht)
  obtain ⟨r,hr',_,hgt⟩ := h (X := G → ℝ) ν.toMeasure hν.system (exceed (G := G) u) (measurable_exceed u)
    (hp.trans_le hl) (tailUpper (2/(1-a)) u) hlt ∅ finite_empty
  exact hgt.not_ge (hν.exceed_upper hc (hr r hr') ha hu)

set_option maxHeartbeats 650000 in
/-- The countable group version mentioned in the last remark of Appendix B. -/
theorem gaussian_group (hE : E.Nonempty) (hc : Covariance c) (hr : ∀ r ∈ E, c r = -a)
    (_ha₀ : 0 ≤ a) (ha : a < 1) :
    (∃ (ν : ProbabilityMeasure (G → ℝ)) (S : Action G ν.toMeasure) (A : ℝ → Set (G → ℝ)),
      (∀ u, MeasurableSet (A u)) ∧
      (∀ u ≥ 1, tailLower u ≤ ν.toMeasure.real (A u) ∧
        ∀ r ∈ E, corr ν.toMeasure (A u) (S.T r) ≤ tailUpper (2/(1-a)) u) ∧
      ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) →
        Tendsto (fun u => sSup ((fun r => corr ν.toMeasure (A u) (S.T r) /
          ν.toMeasure.real (A u) ^ t) '' E)) atTop (𝓝 0)) ∧
    ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) → ¬ GroupNice E t := by
  obtain ⟨ν,hν⟩ := hc.realize
  refine ⟨⟨ν,hν.system,exceed,measurable_exceed,fun u hu =>
    ⟨hν.exceed_lower hc hu,fun r h => hν.exceed_upper hc (hr r h) ha hu⟩,?_⟩,
    fun t ht hq => obstruction_not_nice hc hr ha (by linarith : 0 ≤ t) hq⟩
  intro t ht hq
  exact tail_sup_limit (q := 2/(1-a)) (t := t) hE (fun u => ν.toMeasure.real (exceed u))
    (fun u r => corr ν.toMeasure (exceed u) (hν.system.T r)) (fun _ hu => hν.exceed_lower hc hu)
    (fun _ hu r h => ⟨measureReal_nonneg,hν.exceed_upper hc (hr r h) ha hu⟩)
    (by linarith) hq

set_option maxHeartbeats 650000 in
/-- Proposition 4.1 with a single invertible transformation for the entire family of events. -/
theorem gaussian_obstruction {R : Set ℕ} {c : ℤ → ℝ} (hR : R.Nonempty) (hc : Covariance c)
    (hr : ∀ r ∈ R, c r = -a) (_ha₀ : 0 ≤ a) (ha : a < 1) :
    (∃ (ν : ProbabilityMeasure (ℤ → ℝ)) (T : (ℤ → ℝ) ≃ᵐ (ℤ → ℝ)) (A : ℝ → Set (ℤ → ℝ)),
      MeasurePreserving T ν.toMeasure ν.toMeasure ∧ (∀ u, MeasurableSet (A u)) ∧
      (∀ u ≥ 1, tailLower u ≤ ν.toMeasure.real (A u) ∧
        ∀ r ∈ R, corr ν.toMeasure (A u) ((T : _ → _)^[r]) ≤ tailUpper (2/(1-a)) u) ∧
      ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) →
        Tendsto (fun u => sSup ((fun r => corr ν.toMeasure (A u) ((T : _ → _)^[r]) /
          ν.toMeasure.real (A u) ^ t) '' R)) atTop (𝓝 0)) ∧
    ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) → ¬ Nice R t := by
  obtain ⟨ν,hν⟩ := hc.realize
  let T := hν.system
  have he (u) (hu : 1 ≤ u) (r) (h : r ∈ R) :
      corr ν.toMeasure (exceed u) ((T.T 1)^[r]) ≤ tailUpper (2/(1-a)) u := by
    rw [T.iter]
    exact hν.exceed_upper hc (hr r h) ha hu
  refine ⟨⟨ν,T.equiv 1,exceed,T.mp 1,measurable_exceed,
    fun u hu => ⟨hν.exceed_lower hc hu,he u hu⟩,?_⟩,?_⟩
  · intro t ht hq
    exact tail_sup_limit (q := 2/(1-a)) (t := t) hR (fun u => ν.toMeasure.real (exceed u))
      (fun u r => corr ν.toMeasure (exceed u) ((T.T 1)^[r])) (fun _ hu => hν.exceed_lower hc hu)
      (fun _ hu r h => ⟨measureReal_nonneg,he _ hu r h⟩) (by linarith) hq
  · intro t ht hq h
    refine obstruction_not_nice hc ?_ ha (by linarith : 0 ≤ t) hq h.integer
    rintro _ ⟨r,hr',rfl⟩
    exact hr r hr'

end Sharp
end
end

/-! ## Sharp.Parameters -/

/-! # Exact spectral parameters -/

section

noncomputable section
open Finset Real

namespace Sharp

def alpha (s : ℝ) := 1-2/s
def beta (s : ℝ) := (s-2)/(2*(s-1))

variable {s t : ℝ}

theorem alpha_pos (hs : 2 < s) : 0 < alpha s :=
  sub_pos.mpr ((div_lt_one (by linarith : 0 < s)).mpr hs)

theorem alpha_lt (hs : 2 < s) : alpha s < 1 :=
  sub_lt_self _ (div_pos (by norm_num) (by linarith))

theorem alpha_mono (ht : 2 < t) (h : t ≤ s) : alpha t ≤ alpha s := by
  unfold alpha
  exact sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (by linarith) h) _

theorem beta_pos (hs : 2 < s) : 0 < beta s :=
  div_pos (sub_pos.mpr hs) (by linarith)

theorem beta_lt (hs : 2 < s) : beta s < 1/2 := by
  unfold beta
  have : 0 < s - 1 := by linarith
  field_simp
  linarith

theorem beta_form (hs : 2 < s) : beta s = alpha s / (1 + alpha s) := by
  have h := alpha_pos hs
  have h' : 0 < s-1 := by linarith
  have hp : 0 < s := by linarith
  rw [eq_div_iff (by positivity)]
  unfold beta alpha
  field_simp
  ring

theorem beta_compl (hs : 2 < s) : beta s / (1-beta s) = alpha s := by
  have h := alpha_pos hs
  rw [beta_form hs]
  field_simp
  ring

theorem alpha_exp (hs : 2 < s) : 2/(1-alpha s) = s := by
  have hp : 0 < s := by linarith
  unfold alpha
  field_simp
  ring

theorem beta_strict (ht : 2 < t) (h : t < s) : beta t < beta s := by
  have a : 0 < t-1 := by linarith
  have b : 0 < s-1 := by linarith
  unfold beta
  field_simp
  linarith

end Sharp
end
end

/-! ## Sharp.Circle -/

/-! # The circle, characters and the measure convention of Definition 1.1 -/

section

noncomputable section
open Real MeasureTheory

namespace Sharp

open scoped ComplexConjugate

abbrev Torus := AddCircle (1:ℝ)

def charT (k : ℤ) (x : Torus) : ℂ := fourier k x

@[fun_prop] theorem charT_cont (k : ℤ) : Continuous (charT k) := (fourier k).continuous

@[simp] theorem charT_zero (x : Torus) : charT 0 x = 1 := fourier_zero
@[simp] theorem charT_at_zero (k : ℤ) : charT k 0 = 1 := fourier_eval_zero k
@[simp] theorem norm_charT (k : ℤ) (x : Torus) : ‖charT k x‖ = 1 := Circle.norm_coe _

theorem charT_neg (k : ℤ) (x : Torus) : charT (-k) x = conj (charT k x) := fourier_neg

theorem charT_plus (k l : ℤ) (x : Torus) :
    charT (k+l) x = charT k x * charT l x := fourier_add

theorem charT_sub (k l : ℤ) (x : Torus) :
    charT (k-l) x = charT k x * conj (charT l x) := by
  rw [sub_eq_add_neg,charT_plus,charT_neg]

theorem charT_mul (k l : ℤ) (x : Torus) : charT (k*l) x = charT k (l • x) := by
  simp only [charT,fourier_apply,mul_smul]

theorem charT_neg_arg (k : ℤ) (x : Torus) : charT k (-x) = charT (-k) x := by
  simp only [charT,fourier_apply,neg_smul,smul_neg]

theorem charT_add_arg (k : ℤ) (x y : Torus) : charT k (x+y) = charT k x * charT k y := by
  simp only [charT,fourier_apply,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem charT_real (k : ℤ) (t : ℝ) :
    (charT k (t : Torus)).re = Real.cos (2 * π * k * t) := by
  rw [charT, fourier_coe_apply]
  have he : (2 * π * Complex.I * k * t / (1:ℝ) : ℂ) = ((2 * π * k * t : ℝ):ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I_re]

abbrev haarT : Measure Torus := AddCircle.haarAddCircle

theorem haar_char (k : ℤ) :
    (∫ x, charT k x ∂haarT) = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
  change (∫ x : Torus, fourier (-0) x • fourier k x ∂haarT) = _ at h
  simp only [neg_zero,fourier_zero,one_smul] at h
  by_cases hk : k = 0
  · subst k
    simp
  · rw [ite_eq_right hk]
    exact h.trans (Pi.single_eq_of_ne (Ne.symm hk) _)

def hat (μ : Measure Torus) (k : ℤ) : ℂ := ∫ x, charT (-k) x ∂μ

def SymmetricLaw (μ : Measure Torus) : Prop := μ.map (fun x => -x) = μ

def VdC (R : Set ℕ) : Prop :=
  ∀ μ : Measure Torus, IsProbabilityMeasure μ → (∀ r ∈ R, hat μ r = 0) → μ.real {0} = 0

end Sharp
end
end

/-! ## Sharp.Kernel -/

/-! # The sharp upper bound for dominated constant kernels -/

section

noncomputable section
open Finset Matrix

namespace Sharp

variable {G : Type} [AddGroup G]

/-- A kernel whose Gram form dominates the constant kernel B. -/
structure Dominates (f : G → ℝ) (B : ℝ) : Prop where
  norm : f 0 = 1
  even : ∀ g, f (-g) = f g
  lower : ∀ {I : Type} [Fintype I] (v : I → G) (a : I → ℝ),
    B * (∑ i, a i)^2 ≤ ∑ i, ∑ j, a i * a j * f (v i - v j)

variable {f : G → ℝ} {B b s t : ℝ} {E : Set G}

def remainder (f : G → ℝ) (b : ℝ) (g : G) := (f g - b)/(1-b)

theorem Dominates.residual (h : Dominates f B) (hb : b ≤ B) (hb' : b < 1) :
    Covariance (remainder f b) := by
  have hp := sub_pos.mpr hb'
  refine ⟨by rw [remainder,h.norm,div_self hp.ne'],fun g => by rw [remainder,h.even]; rfl,?_⟩
  intro I fi v
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial,covMat_apply,covMat_apply,remainder,← neg_sub (v i) (v j),h.even]
    rfl
  intro a

  have he : star a ⬝ᵥ covMat (remainder f b) v *ᵥ a =
      ((∑ i, ∑ j, a i * a j * f (v i - v j)) - b * (∑ i, a i)^2) / (1-b) := by
    have hsq : b * (∑ i, a i)^2 = ∑ i, ∑ j, b * a i * a j := by
      rw [sq, ← mul_assoc]
      simp only [← mul_sum, ← sum_mul]
    rw [hsq]
    simp only [dotProduct, mulVec, Pi.star_apply,star_trivial, covMat_apply, mul_sum,
      ← sum_sub_distrib, sum_div]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold remainder
    ring
  rw [he]
  exact div_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans
    (h.lower v a))) hp.le

theorem Dominates.obstruct [Countable G] (h : Dominates f B) (hz : ∀ r ∈ E, f r = 0)
    (hs : 2 < s) (hb : beta s ≤ B) {t : ℝ} (ht : t < s) : ¬ GroupNice E t := by
  have hc := h.residual hb (by linarith [beta_lt hs])
  have hr (r : G) (h' : r ∈ E) : remainder f (beta s) r = -alpha s := by
    rw [remainder,hz r h', zero_sub, neg_div,beta_compl hs]
  have hm : max t 2 < s := max_lt ht hs
  rw [← alpha_exp hs] at hm
  exact fun hn => obstruction_not_nice hc hr (alpha_lt hs) (by linarith [le_max_right t (2:ℝ)] : 0 ≤ max t 2) hm
    (hn.mono (Set.Subset.refl _) (le_max_left t 2))

/-- Any positive atom *larger* than the bound contains a strictly smaller mass b below 1/2.
Removing only b avoids a singular endpoint, even when the full atom has mass 1/2. -/
theorem Dominates.optimal [Countable G] (h : Dominates f B) (hz : ∀ r ∈ E, f r = 0)
    (hs : 2 < s) (hn : GroupNice E s) : B ≤ beta s := by
  by_contra! hbad
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hbad (beta_lt hs))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hb'
  have h1 : 0 < 1-b := by linarith
  have hc := h.residual hl.le (by linarith)
  have hr (r : G) (h' : r ∈ E) : remainder f b r = -(b/(1-b)) := by
    rw [remainder,hz r h', zero_sub, neg_div]
  have hlt : b/(1-b) < 1 := (div_lt_one h1).mpr (by linarith)
  have he : s < 2/(1-b/(1-b)) := by
    rw [lt_div_iff₀ (sub_pos.mpr hlt)]
    have h2 : 0 < s-1 := by linarith
    unfold beta at hb
    field_simp at hb ⊢
    linarith
  exact obstruction_not_nice hc hr hlt (by linarith) he hn

end Sharp
end
end

/-! ## Sharp.Gram -/

/-! # The integrated Gram form and its mean lower bound -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {I : Type} [Fintype I]

def linComb (a : I → ℝ) (Y : I → X → ℂ) (x : X) := ∑ i, (a i:ℂ) * Y i x

theorem linComb_mem (a : I → ℝ) (Y : I → X → ℂ) (hy : ∀ i, MemLp (Y i) 2 μ) :
    MemLp (linComb a Y) 2 μ :=
  memLp_finsetSum _ fun i _ => (hy i).const_mul (a i)

omit [MeasurableSpace X] in
theorem linComb_sq (a : I → ℝ) (Y : I → X → ℂ) (x : X) :
    ‖linComb a Y x‖^2 =
      ∑ i, ∑ j, a i * a j * (Y i x * conj (Y j x)).re := by
  have hc : linComb a Y x * conj (linComb a Y x) =
      ∑ i, ∑ j, (a i:ℂ) * a j * (Y i x * conj (Y j x)) := by
    unfold linComb
    rw [map_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul, Complex.conj_ofReal]
    ring
  rw [Complex.mul_conj] at hc
  have h := congrArg Complex.re hc
  have e (r : ℝ) (w : ℂ) : ((r:ℂ)*w).re = r*w.re := by simp
  simpa only [Complex.normSq_eq_norm_sq,Complex.ofReal_re,Complex.re_sum,← Complex.ofReal_mul,
    e] using h

theorem integrated_gram (a : I → ℝ) (Y : I → X → ℂ) (hy : ∀ i, MemLp (Y i) 2 μ) :
    (∫ x, ‖linComb a Y x‖^2 ∂μ) =
      ∑ i, ∑ j, a i * a j * (∫ x, Y i x * conj (Y j x) ∂μ).re := by
  have h (i j) : Integrable (fun x => Y i x * conj (Y j x)) μ :=
    (hy i).integrable_mul (hy j).star
  have hh (i j) : Integrable (fun x => a i * a j * (Y i x * conj (Y j x)).re) μ :=
    (h i j).re.const_mul _
  simp_rw [linComb_sq]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hh i j)]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul]
  exact congrArg (a i * a j * ·) (integral_re (h i j))

theorem mean_sq [IsProbabilityMeasure μ] {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖^2 ≤ ∫ x, ‖f x‖^2 ∂μ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm f) 2).trans ?_
  have h2 : MemLp f (↑(2:ℕ)) μ := by simpa using hf
  exact (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (by fun_prop) isClosed_Ici
    (ae_of_all _ fun x => norm_nonneg _) ((hf.integrable (by norm_num)).norm)
    h2.integrable_norm_pow'

end Sharp
end
end

/-! ## Sharp.Phases -/

/-! # Sharp atom bound for characters on any dual parameter space -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate
variable {G : Type} [AddGroup G] {X : Type*} [MeasurableSpace X]

/-- A measurable family of unitary characters, in Fourier-transform sign convention. -/
structure Phases (Z : G → X → ℂ) : Prop where
  meas : ∀ g, Measurable (Z g)
  unit : ∀ g x, ‖Z g x‖ = 1
  zero : ∀ x, Z 0 x = 1
  diff : ∀ g h x, Z (g-h) x = Z g x * conj (Z h x)

variable {Z : G → X → ℂ} {μ : Measure X} [IsProbabilityMeasure μ]
  {A : Set X} {E : Set G} {s : ℝ}

def transReal (Z : G → X → ℂ) (μ : Measure X) (g : G) := (∫ x, Z g x ∂μ).re

theorem Phases.L2 (h : Phases Z) (g : G) : MemLp (Z g) 2 μ :=
  (memLp_const (1:ℂ)).mono (h.meas g).aestronglyMeasurable
    (ae_of_all _ (fun x => by simp [h.unit]))

theorem Phases.dom (h : Phases Z) (hA : MeasurableSet A) (he : ∀ x ∈ A, ∀ g, Z g x = 1) :
    Dominates (transReal Z μ) (μ.real A) := by
  constructor
  · simp [transReal,h.zero]
  · intro g
    have hneg (x) : Z (-g) x = conj (Z g x) := by
      simpa [h.zero] using h.diff 0 g x
    simp [transReal, hneg, integral_conj]
  intro I fi v a
  let Y := fun i => Z (v i)
  have hy (i) : MemLp (Y i) 2 μ := h.L2 _
  have hid (i j) : transReal Z μ (v i - v j) = (∫ x, Y i x * conj (Y j x) ∂μ).re := by
    simp only [transReal,h.diff,Y]
  simp_rw [hid]
  rw [← integrated_gram a Y hy]
  have hm : MemLp (linComb a Y) (↑(2:ℕ)) μ := by simpa using linComb_mem a Y hy
  have e : μ.real A * (∑ i, a i)^2 =
      ∫ x, A.indicator (fun _ => (∑ i, a i)^2) x ∂μ := by
    rw [integral_indicator_const _ hA, smul_eq_mul]
  rw [e]
  apply integral_mono ((integrable_const _).indicator hA) hm.integrable_norm_pow'
  intro x
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, linComb, Y, he x hx, mul_one, ← Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,le_refl]
  · rw [Set.indicator_of_notMem hx]
    exact sq_nonneg _

theorem Phases.optimal [Countable G] (h : Phases Z) (hA : MeasurableSet A)
    (he : ∀ x ∈ A, ∀ g, Z g x = 1) (hz : ∀ r ∈ E, (∫ x, Z r x ∂μ) = 0)
    (hs : 2 < s) (hn : GroupNice E s) : μ.real A ≤ beta s :=
  (h.dom hA he).optimal (fun g hg => by rw [transReal,hz _ hg,Complex.zero_re]) hs hn

end Sharp
end
end

/-! ## Sharp.Optimal -/

/-! # Optimality for the circle and strictness below the endpoint -/

section

noncomputable section
open MeasureTheory

namespace Sharp

theorem circle_phases : Phases (fun k : ℤ => charT (-k)) := by
  refine ⟨fun k => (charT_cont _).measurable,fun k => norm_charT _,by simp,?_⟩
  intro g h x
  rw [show -(g-h) = -g - -h by omega, charT_sub]

theorem circle_dom (μ : Measure Torus) [IsProbabilityMeasure μ] :
    Dominates (fun k => (hat μ k).re) (μ.real {0}) :=
  circle_phases.dom (measurableSet_singleton _) (by rintro _ rfl; simp)

theorem vanish_on_cast {R : Set ℕ} {μ : Measure Torus}
    (h : ∀ r ∈ R, hat μ r = 0) :
    ∀ g ∈ times R, (hat μ g).re = 0 := by
  rintro _ ⟨r,hr,rfl⟩
  rw [h r hr,Complex.zero_re]

/-- Theorem 1.3. No symmetry of the measure is assumed. -/
theorem optimal_atom {s : ℝ} (hs : 2 < s) {R : Set ℕ} (hn : Nice R s)
    (μ : Measure Torus) [IsProbabilityMeasure μ] (hz : ∀ r ∈ R, hat μ r = 0) :
    μ.real {0} ≤ beta s :=
  (circle_dom μ).optimal (vanish_on_cast hz) hs hn.integer

/-- Corollary 4.2 in a form applicable to any extremal witness. -/
theorem sharp_exponent {s : ℝ} (hs : 2 < s) {R : Set ℕ}
    (μ : Measure Torus) [IsProbabilityMeasure μ] (hz : ∀ r ∈ R, hat μ r = 0)
    (ha : beta s ≤ μ.real {0}) :
    (∀ t : ℝ, t < s → ¬ Nice R t) ∧ ¬ VdC R := by
  constructor
  · intro t ht hn
    exact (circle_dom μ).obstruct (vanish_on_cast hz) hs ha ht hn.integer
  · intro hv
    exact ((beta_pos hs).trans_le ha).ne' (hv μ inferInstance hz)

end Sharp
end
end

/-! ## Sharp.Moduli -/

/-! # An exact Chinese remainder embedding of the Hamming cube -/

section

noncomputable section
open Finset

namespace Sharp

open scoped Function

structure Moduli (n : ℕ) where
  q : Fin n → ℕ
  prime : ∀ i, Nat.Prime (q i)
  big : ∀ i, 2 < q i
  inj : Function.Injective q

variable {n : ℕ}

theorem moduli_large (n N : ℕ) : ∃ m : Moduli n, ∀ i, N ≤ m.q i := by
  have h (k : ℕ) : ∃ p > k, 2 < p ∧ N ≤ p ∧ Nat.Prime p := by
    obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (k+N+3)
    exact ⟨p,by omega,by omega,by omega,hp'⟩
  obtain ⟨f,hf,hf'⟩ := Nat.exists_strictMono_subsequence h
  exact ⟨⟨fun i => f i,fun i => (hf' i).2.2,fun i => (hf' i).1,
    hf.injective.comp Fin.val_injective⟩,fun i => (hf' i).2.1⟩

namespace Moduli

variable (m : Moduli n)

def Q := ∏ i, m.q i

theorem cop : (↑(univ : Finset (Fin n)) : Set (Fin n)).Pairwise (Nat.Coprime on m.q) :=
  fun i _ j _ hij => (Nat.coprime_primes (m.prime i) (m.prime j)).mpr (m.inj.ne hij)

theorem nz (i : Fin n) (_ : i ∈ (univ : Finset _)) : m.q i ≠ 0 :=
  (m.prime i).ne_zero

def φ (x : Cube n) : ℕ :=
  Nat.chineseRemainderOfFinset (fun i => (x i).val) m.q univ m.nz m.cop

theorem φ_lt (x : Cube n) : m.φ x < m.Q :=
  Nat.chineseRemainderOfFinset_lt_prod _ _ m.nz m.cop

theorem φ_mod (x : Cube n) (i : Fin n) : m.φ x ≡ (x i).val [MOD m.q i] :=
  (Nat.chineseRemainderOfFinset (fun i => (x i).val) m.q univ m.nz m.cop).2 i (mem_univ i)

theorem φ_equal (x y : Cube n) (i : Fin n) :
    m.φ x ≡ m.φ y [MOD m.q i] ↔ x i = y i := by
  constructor
  · intro he
    exact ZMod.val_injective 2 (((m.φ_mod x i).symm.trans (he.trans (m.φ_mod y i))).eq_of_lt_of_lt
      ((x i).val_lt.trans (m.big i)) ((y i).val_lt.trans (m.big i)))
  · intro he
    exact (m.φ_mod x i).trans (he.symm ▸ (m.φ_mod y i).symm)

theorem φ_inj : Function.Injective m.φ :=
  fun x y he => funext fun i => (m.φ_equal x y i).mp (by rw [he])

end Moduli


def smallRes (q : ℕ) (r : ℤ) := r ≡ 0 [ZMOD q] ∨ r ≡ 1 [ZMOD q] ∨ r ≡ -1 [ZMOD q]

namespace Moduli

variable (m : Moduli n)

def diff (x y : Cube n) := (m.φ x:ℤ) - m.φ y

theorem diff_res (x y : Cube n) (i : Fin n) : smallRes (m.q i) (m.diff x y) := by
  have h := (Int.natCast_modEq_iff.mpr (m.φ_mod x i)).sub
    (Int.natCast_modEq_iff.mpr (m.φ_mod y i))
  unfold smallRes diff
  rcases cases_bit (x i) with a|a <;> rcases cases_bit (y i) with b|b <;>
    simp [a,b] at h <;> tauto

theorem diff_zero (x y : Cube n) (i : Fin n) :
    m.diff x y ≡ 0 [ZMOD m.q i] ↔ x i = y i := by
  rw [← m.φ_equal, ← Int.natCast_modEq_iff, diff, Int.modEq_zero_iff_dvd]
  exact (Int.modEq_iff_dvd (a := (m.φ y:ℤ)) (b := m.φ x)).symm.trans ⟨Int.ModEq.symm,Int.ModEq.symm⟩

def D (d : ℕ) : Set ℕ :=
  {r | 0 < r ∧ r < m.Q ∧ (∀ i, smallRes (m.q i) r) ∧
    #{i | ¬(r:ℤ) ≡ 0 [ZMOD m.q i]} = d}

theorem diff_mem {x y : Cube n} (h : m.φ y < m.φ x) :
    m.φ x - m.φ y ∈ m.D (distH x y) := by
  have h' : ((m.φ x - m.φ y:ℕ) : ℤ) = m.diff x y := Nat.cast_sub h.le
  refine ⟨by omega,(Nat.sub_le _ _).trans_lt (m.φ_lt _),?_,?_⟩
  · intro i; rw [h']; exact m.diff_res x y i
  · rw [distH_eq]
    simp only [h',m.diff_zero]

theorem edge {x y : Cube n} {d : ℕ} (hd : 0 < d) (h : distH x y = d) :
    Nat.dist (m.φ x) (m.φ y) ∈ m.D d := by
  rcases lt_trichotomy (m.φ x) (m.φ y) with h'|h'|h'
  · have he : distH y x = d := by rw [← h,distH,distH,add_comm]
    rw [Nat.dist_eq_sub_of_le h'.le,← he]
    exact m.diff_mem h'
  · have := m.φ_inj h'
    simp [distH,this,wt_eq_zero.mpr rfl] at h
    omega
  · rw [Nat.dist_eq_sub_of_le_right h'.le,← h]
    exact m.diff_mem h'

end Moduli

end Sharp
end
end

/-! ## Sharp.Trig -/

/-! # Finite real, even trigonometric polynomials -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate

def band (m : ℕ) := Finset.Icc (-(m:ℤ)) (m:ℤ)

@[simp] theorem in_band {k : ℤ} {m : ℕ} : k ∈ band m ↔ k.natAbs ≤ m := by
  rw [band,mem_Icc]
  omega

@[simp] theorem band_neg {k : ℤ} {m : ℕ} : -k ∈ band m ↔ k ∈ band m := by simp

@[simp] theorem zero_in_band (m : ℕ) : (0:ℤ) ∈ band m := by simp

theorem band_card (m : ℕ) : #(band m) = 2*m+1 := by rw [band,Int.card_Icc]; omega

theorem band_sum_neg {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℤ → M) :
    (∑ k ∈ band m, f (-k)) = ∑ k ∈ band m, f k :=
  sum_nbij' (fun i => -i) (fun i => -i) (fun _ h => band_neg.mpr h)
    (fun _ h => band_neg.mpr h) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _) (fun _ _ => rfl)

def series (L : ℕ) (a : ℤ → ℝ) (x : Torus) := ∑ k ∈ band L, (a k:ℂ)*charT k x
def synth (L : ℕ) (a : ℤ → ℝ) (x : Torus) := (series L a x).re

@[fun_prop] theorem series_cont (L : ℕ) (a : ℤ → ℝ) : Continuous (series L a) := by
  unfold series; fun_prop

@[fun_prop] theorem synth_cont (L : ℕ) (a : ℤ → ℝ) : Continuous (synth L a) :=
  Complex.continuous_re.comp (series_cont L a)

theorem synth_even (L : ℕ) (a : ℤ → ℝ) (x : Torus) : synth L a (-x) = synth L a x := by
  simp only [synth, series, charT_neg_arg, charT_neg,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero,Complex.conj_re]

theorem synth_eq (L : ℕ) {a : ℤ → ℝ} (ha : ∀ k, a (-k) = a k) (x : Torus) :
    (synth L a x:ℂ) = series L a x := by
  apply Complex.conj_eq_iff_re.mp
  unfold series
  rw [map_sum,← band_sum_neg L (fun k => (a k:ℂ)*charT k x)]
  apply sum_congr rfl
  intro k _
  rw [map_mul,Complex.conj_ofReal, ha,charT_neg]

def flat (m Q : ℕ) (k : ℤ) : ℝ :=
  (∑ i ∈ band m, if k-i ∈ band (m+Q) then (1:ℝ) else 0) / #(band m)

theorem flat_even (m Q : ℕ) (k : ℤ) : flat m Q (-k) = flat m Q k := by
  unfold flat
  rw [← band_sum_neg m (fun i => if k-i ∈ band (m+Q) then (1:ℝ) else 0)]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [show -k-i = -(k- -i) by omega,band_neg]

theorem flat_one (m Q : ℕ) (k : ℤ) (hk : k.natAbs ≤ Q) : flat m Q k = 1 := by
  have h (i : ℤ) (hi : i ∈ band m) : k-i ∈ band (m+Q) := by
    rw [in_band] at hi ⊢; omega
  unfold flat
  rw [sum_congr rfl (fun i hi => ite_eq_left (h i hi) (e := (0:ℝ)) (t := 1))]
  rw [sum_const,nsmul_eq_mul,mul_one,div_self]
  rw [band_card]; positivity


def wave (m : ℕ) (x : Torus) := ∑ i ∈ band m, charT i x

theorem wave_real (m : ℕ) (x : Torus) : ↑(wave m x).re = wave m x := by
  apply Complex.conj_eq_iff_re.mp
  unfold wave
  rw [map_sum]
  simp_rw [← charT_neg]
  exact band_sum_neg m (fun k => charT k x)

theorem flat_expand (m Q : ℕ) (x : Torus) :
    series (2*m+Q) (flat m Q) x = wave m x * wave (m+Q) x / #(band m) := by
  unfold series flat wave
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, apply_ite
    Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,div_mul_eq_mul_div, sum_mul, ite_mul,
    one_mul,zero_mul,← sum_div]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,mul_sum]
  rw [in_band] at hi
  apply sum_nbij' (fun k => k-i) (fun j => i+j)
  · intro k hk; exact (mem_filter.mp hk).2
  · intro j hj
    simp only [mem_filter,in_band] at hj ⊢
    omega
  · intro k _; omega
  · intro j _; omega
  · intro k _
    rw [← charT_plus,show i+(k-i) = k by omega]


theorem wave_change (m Q : ℕ) (x : Torus) :
    |(wave (m+Q) x).re - (wave m x).re| ≤ 2*(Q:ℝ) := by
  have hs : band m ⊆ band (m+Q) :=
    fun i hi => in_band.mpr ((in_band.mp hi).trans (by omega))
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  unfold wave
  rw [← sum_sdiff hs, add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  simp only [norm_charT, sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset hs, band_card]
  exact_mod_cast (by omega : 2*(m+Q)+1 - (2*m+1) ≤ 2*Q)

theorem flat_lower (m Q : ℕ) (x : Torus) :
    -((Q:ℝ)^2 / (2*m+1)) ≤ synth (2*m+Q) (flat m Q) x := by
  have h := wave_change m Q x
  have h2 : ((wave (m+Q) x).re - (wave m x).re)^2 ≤ (2*(Q:ℝ))^2 := by
    rw [← sq_abs (_-_)]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have e : synth (2*m+Q) (flat m Q) x =
      (wave m x).re * (wave (m+Q) x).re / #(band m) := by
    apply Complex.ofReal_injective
    rw [synth_eq _ (flat_even _ _),flat_expand]
    push_cast
    rw [wave_real,wave_real]
  rw [e, band_card, Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,← neg_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg ((wave (m+Q) x).re + (wave m x).re)]

theorem synth_translate (L : ℕ) (a : ℤ → ℝ) (t x : Torus) :
    synth L (fun k => a k * (charT k t).re) x =
      (synth L a (x+t) + synth L a (x+ -t))/2 := by
  have h (k : ℤ) :
      ((a k * (charT k t).re : ℝ):ℂ) * charT k x =
      (a k * charT k (x+t) + a k * charT k (x+ -t)) / 2 := by
    simp only [charT_add_arg, charT_neg_arg,charT_neg,Complex.ofReal_mul]
    have h' := Complex.add_conj (charT k t)
    push_cast at h'
    linear_combination -(a k:ℂ) * charT k x / 2 * h'
  simp only [synth,series,h,← sum_div,sum_add_distrib,Complex.div_ofNat_re,Complex.add_re]

end Sharp
end
end

/-! ## Sharp.Factor -/

/-! # Real, even, normalized positive factors -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate
variable {I : Type} [Fintype I]

def unitFreq (k : ℤ) : ℝ := if k = 0 then 1 else 0

@[simp] theorem synth_unit (L : ℕ) (x : Torus) : synth L unitFreq x = 1 := by
  simp [synth,series,unitFreq,ite_mul]

theorem synth_add (L : ℕ) (a b : ℤ → ℝ) (x : Torus) :
    synth L (fun k => a k + b k) x = synth L a x + synth L b x := by
  simp only [synth,series,Complex.ofReal_add,add_mul,sum_add_distrib,Complex.add_re]

theorem synth_scale (L : ℕ) (r : ℝ) (a : ℤ → ℝ) (x : Torus) :
    synth L (fun k => r * a k) x = r * synth L a x := by
  simp [synth,series, mul_assoc,← mul_sum]

theorem synth_sum (L : ℕ) (a : I → ℤ → ℝ) (x : Torus) :
    synth L (fun k => ∑ i, a i k) x = ∑ i, synth L (a i) x := by
  simp only [synth, series, Complex.ofReal_sum,sum_mul,Complex.re_sum]
  rw [sum_comm]

structure Factor (L : ℕ) (a : ℤ → ℝ) : Prop where
  even : ∀ k, a (-k) = a k
  init : a 0 = 1
  pos : ∀ x, 0 < synth L a x

def adjust (r : ℝ) (a : ℤ → ℝ) (k : ℤ) := (1-r)*unitFreq k + r*a k

theorem Factor.adjusted {L : ℕ} {a : ℤ → ℝ} (h : Factor L a)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : Factor L (adjust r a) := by
  constructor
  · intro k; simp [adjust,unitFreq,h.even]
  · simp [adjust,h.init,unitFreq]
  · intro x
    unfold adjust
    rw [synth_add, synth_scale, synth_scale,synth_unit]
    rcases hr.eq_or_lt with h0|h0
    · simp [← h0]
    exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h0 (h.pos x))

theorem flat_choice (Q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, (Q:ℝ)^2/(2*m+1) < ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((Q:ℝ)^2/ε)
  rw [div_lt_iff₀ hε] at hm
  exact ⟨m,(div_lt_iff₀ (by positivity)).mpr (by nlinarith [(Nat.cast_nonneg (α := ℝ) m)])⟩


/-- Finite Fourier synthesis. The product of two Dirichlet kernels has a flat band;
the small negative part fits inside the spare constant coefficient. -/
theorem build_factor (Q : ℕ) (D : Set ℕ)
    (hD : ∀ r ∈ D, 0 < r ∧ r ≤ Q)
    (t : I → Torus) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {a d : ℝ} (ha : 0 < a) (hW : (1+a)*(∑ i, w i) < d)
    (hc : ∀ r ∈ D, (∑ i, w i * (charT r (t i)).re) = (∑ i, w i) - d) :
    ∃ L ≥ Q, ∃ b : ℤ → ℝ, Factor L b ∧ ∀ r ∈ D, b r = -a := by
  let W := ∑ i, w i
  have hw' : 0 ≤ W := sum_nonneg fun i _ => hw i
  change (1+a)*W < d at hW
  have hd : 0 < d-W := by nlinarith
  let c := a/(d-W)
  have hcp := div_pos ha hd
  have hε : 0 < 1-c*W := by
    unfold c
    field_simp
    linarith
  obtain ⟨m,hm⟩ := flat_choice Q hε
  let g := fun i (k : ℤ) => w i * (flat m Q k * (charT k (t i)).re)
  let b := fun k => (1-c*W)*unitFreq k + c*(∑ i, g i k)
  refine ⟨2*m+Q,by omega,b,⟨?_,?_,?_⟩,?_⟩
  · intro k
    simp only [b,unitFreq,g,neg_eq_zero,flat_even,charT_neg,Complex.conj_re]
  · have h0 : flat m Q 0 = 1 := flat_one _ _ _ (by simp)
    simp [b,unitFreq,g,h0,W]
  · intro x
    unfold b
    rw [synth_add,synth_scale,synth_scale,synth_unit,synth_sum _ g]
    have h (i : I) : w i * (-(1-c*W)) ≤ synth (2*m+Q) (g i) x := by
      unfold g
      rw [synth_scale, synth_translate]
      refine mul_le_mul_of_nonneg_left ?_ (hw i)
      linarith [flat_lower m Q (x+t i), flat_lower m Q (x + -t i)]
    have he := sum_le_sum (s := univ) fun i _ => h i
    rw [← sum_mul] at he
    have hl := mul_le_mul_of_nonneg_left he hcp.le
    change c * (W * -(1-c*W)) ≤ _ at hl
    nlinarith only [hl,sq_pos_of_pos hε]
  · intro r hr
    obtain ⟨hr₀,hrQ⟩ := hD r hr
    have h0 : (r:ℤ) ≠ 0 := by omega
    have he : flat m Q r = 1 := flat_one _ _ _ (by simpa using hrQ)
    simp only [b,unitFreq,g,ite_eq_right h0,mul_zero,zero_add,he,one_mul,hc r hr]
    change a/(d-W)*(W-d) = -a
    field_simp
    ring

end Sharp
end
end

/-! ## Sharp.Cosine -/

/-! # Exact residues and the quadratic CRT approximation -/

section

noncomputable section
open Finset Real Filter Topology

namespace Sharp

open scoped Real
def coord (q : ℕ) := ((q:ℝ)-1)/(2*q)
def weight (q : ℕ) := 1/(1+Real.cos (π/q))

theorem weight_limit : Tendsto weight atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun q : ℕ => π/(q:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have e : Tendsto (fun q : ℕ => 1 + Real.cos (π/q)) atTop (𝓝 (2:ℝ)) := by
    simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1:ℝ))).add
      ((continuous_cos.tendsto _).comp h)
  exact tendsto_const_nhds.div e (by norm_num)

theorem weight_pos {q : ℕ} (hq : 2 < q) : 0 < weight q := by
  have hp : (2:ℝ) < q := by exact_mod_cast hq
  have hq' : (0:ℝ) < q := by linarith
  have hn : -(π/2) < 0 := by have := Real.pi_pos; linarith
  have h := Real.cos_pos_of_mem_Ioo (x := π/q) ⟨hn.trans (by positivity),
    div_lt_div_of_pos_left pi_pos (by norm_num) hp⟩
  unfold weight
  positivity

theorem coord_period {q : ℕ} (hq : Odd q) {r s : ℤ} (h : r ≡ s [ZMOD q]) :
    Real.cos (2 * π * r * coord q) = Real.cos (2 * π * s * coord q) := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h.symm
  obtain ⟨m,em⟩ := hq
  have he : (r:ℝ) = s + q * (k:ℝ) := by exact_mod_cast (show r = s + q*k by omega)
  have e : (q:ℝ)=2*m+1 := by exact_mod_cast em
  have hp : (0:ℝ) < q := by rw [e]; positivity
  rw [show 2 * π * r * coord q = 2 * π * s * coord q + ((m:ℤ)*k:ℤ) * (2*π) by
    rw [he,coord]
    push_cast
    field_simp
    rw [e]
    ring]
  exact Real.cos_add_int_mul_two_pi _ _


theorem coord_value {q : ℕ} (hq : Odd q) (hp : 2 < q) {r : ℤ} (hr : smallRes q r) :
    (charT r (coord q : Torus)).re =
      if r ≡ 0 [ZMOD q] then 1 else -Real.cos (π/q) := by
  rw [charT_real]
  have h1 : Real.cos (2*π* (1:ℤ) * coord q) = -Real.cos (π/q) := by
    have : 0 < q := by omega
    rw [← Real.cos_pi_sub]
    congr 1
    unfold coord
    push_cast
    field_simp
  split
  next hz => rw [coord_period hq hz]; simp
  next hz =>
    rcases hr.resolve_left hz with h|h
    · exact (coord_period hq h).trans h1
    · rw [coord_period hq h]
      simpa using h1

namespace Moduli

variable {n : ℕ} (m : Moduli n)

theorem odd (i : Fin n) : Odd (m.q i) :=
  (m.prime i).odd_of_ne_two (m.big i).ne'

theorem coord_formula (x y : Cube n) (i : Fin n) :
    Real.cos (2*π*m.diff x y*coord (m.q i)) =
      if x i = y i then 1 else -Real.cos (π / m.q i) := by
  rw [← charT_real,coord_value (m.odd i) (m.big i) (m.diff_res x y i)]
  simp only [m.diff_zero]

/-- Remark B.2. Exact support and the error for every ordered pair, for every prime. -/
theorem coord_error (x y : Cube n) (i : Fin n) :
    |Real.cos (2*π*m.diff x y*coord (m.q i)) -
      (-1:ℝ)^((x i).val + (y i).val)| ≤ π^2/(2*(m.q i:ℝ)^2) := by
  have h : (-1:ℝ)^((x i).val + (y i).val) = if x i = y i then 1 else -1 := by
    rcases cases_bit (x i) with h|h <;> rcases cases_bit (y i) with e|e <;> norm_num [h,e, show (1:Bit).val = 1 by decide]
  rw [m.coord_formula,h]
  split
  · rw [sub_self,abs_zero]; positivity
  · rw [abs_of_nonneg (by linarith [Real.cos_le_one (π/m.q i)])]
    have e := Real.one_sub_sq_div_two_le_cos (x := π/m.q i)
    rw [div_pow] at e
    rw [mul_comm (2:ℝ),← div_div]
    linarith

theorem weight_value {r : ℤ} (i : Fin n) (hr : smallRes (m.q i) r) :
    weight (m.q i) * (charT r (coord (m.q i) : Torus)).re =
      weight (m.q i) - (if ¬ r ≡ 0 [ZMOD m.q i] then 1 else 0) := by
  rw [coord_value (m.odd i) (m.big i) hr]
  by_cases hz : r ≡ 0 [ZMOD m.q i]
  · simp [hz]
  · have hp := weight_pos (m.big i)
    have hn : 1 + Real.cos (π/m.q i) ≠ 0 := by
      intro h
      simp [weight,h] at hp
    simp only [hz,not_false_eq_true,ite_true,ite_false,weight]
    field_simp
    ring

end Moduli

end Sharp
end
end

/-! ## Sharp.Local -/

/-! # Prime selection and positive local polynomials -/

section

noncomputable section
open Finset Real Filter Topology

namespace Sharp

namespace Moduli
variable {n : ℕ} (m : Moduli n)

def W := ∑ i, weight (m.q i)

theorem finite_Fourier {d r : ℕ} (hr : r ∈ m.D d) :
    (∑ i, weight (m.q i) * (charT r (coord (m.q i) : Torus)).re) = m.W - d := by
  simp_rw [fun i => m.weight_value i (hr.2.2.1 i)]
  rw [sum_sub_distrib, ← sum_filter, sum_const,hr.2.2.2,nsmul_eq_mul,mul_one]
  rfl

theorem exists_choice {a d : ℝ} (ha : 0 < a) (hn : 0 < n) (h : (1+a)*n < 2*d) :
    ∃ m : Moduli n, (1+a)*m.W < d := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 1/2 < (d/(1+a))/n := by
    field_simp
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (weight_limit.eventually_lt_const hl)
  obtain ⟨m,hm⟩ := moduli_large n N
  refine ⟨m,?_⟩
  rw [mul_comm,← lt_div_iff₀ (by positivity)]
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  calc
    m.W < ∑ _ : Fin n, d/(1+a)/n :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hN (m.q i) (hm i))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp

end Moduli


structure LocalData (b : Block) (s : ℝ) where
  m : Moduli b.n
  L : ℕ
  hL : m.Q ≤ L
  coeffs : ℤ → ℝ
  factor : Factor L coeffs
  values : ∀ r ∈ m.D b.d, coeffs r = -alpha s

/-- Lemma 3.1, with the moduli chosen at the same time and no dependence on the scales. -/
theorem local_polynomial (b : Block) {s : ℝ} (hs : 2 < s) (hsp : s < b.p) :
    Nonempty (LocalData b s) := by
  have hp : 0 < s := by linarith
  have hn : (0:ℝ) < b.n := by exact_mod_cast b.dim
  have h : (1+alpha s)*b.n < 2*b.d := by
    rw [b.dist, alpha]
    have := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 1) hp hsp
    rw [show (2:ℝ) / s = 2 * (1/s) by ring]
    nlinarith
  obtain ⟨m,hm⟩ := Moduli.exists_choice (alpha_pos hs) b.dim h
  obtain ⟨L,hL,c,hc,hv⟩ := build_factor m.Q (m.D b.d) (fun _ h => ⟨h.1,h.2.1.le⟩)
    (fun i => (coord (m.q i) : Torus)) (fun i => weight (m.q i))
    (fun i => (weight_pos (m.big i)).le) (alpha_pos hs) hm (fun _ h => m.finite_Fourier h)
  exact ⟨⟨m,L,hL,c,hc,hv⟩⟩

def localAt (i : ℕ) := Classical.choice (local_polynomial (blockAt i) (tag_big i) (blockAt_spec i).1)

end Sharp
end
end

/-! ## Sharp.Weak -/

/-! # Probability measures on the circle are determined, topologically, by their Fourier coefficients -/

section

noncomputable section
open MeasureTheory Filter Topology

namespace Sharp

def intCLM (μ : ProbabilityMeasure Torus) : C(Torus,ℂ) →L[ℂ] ℂ := by
  have hi (f : C(Torus,ℂ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(Torus,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun a f => integral_const_mul a _ }
  refine L.mkContinuous 1 ?_
  intro f
  change ‖∫ x, f x ∂μ‖ ≤ _
  simpa using norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
    (ae_of_all _ (fun x => f.norm_coe_le_norm x))

def allHat (μ : ProbabilityMeasure Torus) := hat μ.toMeasure

theorem allHat_injective : Function.Injective allHat := by
  intro μ ν h
  have hd : Dense (Submodule.span ℂ (Set.range (@fourier 1)) : Set C(Torus,ℂ)) := by
    rw [dense_iff_closure_eq]
    change ((Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure :
      Set C(Torus,ℂ)) = _
    rw [span_fourier_closure_eq_top]
    rfl
  have he : intCLM μ = intCLM ν := by
    apply ContinuousLinearMap.ext_on hd
    rintro _ ⟨k,rfl⟩
    have hh := congrFun h (-k)
    simp only [allHat,hat,neg_neg] at hh
    exact hh
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Torus,ℂ) := ⟨fun x => f x, by fun_prop⟩
  have hh := DFunLike.congr_fun he g
  change (∫ x, (f x:ℂ) ∂μ) = ∫ x, (f x:ℂ) ∂ν at hh
  simpa only [integral_complex_ofReal, Complex.ofReal_inj] using hh

theorem allHat_cont : Continuous allHat := by
  apply continuous_pi
  intro k
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_id (x := 𝓝 μ)) (BoundedContinuousFunction.mkOfCompact (fourier (-k)))

theorem weak_limit {P : ℕ → ProbabilityMeasure Torus} {F : ℤ → ℂ}
    (h : ∀ k, Tendsto (fun j => hat (P j) k) atTop (𝓝 (F k))) :
    ∃ μ : ProbabilityMeasure Torus, Tendsto P atTop (𝓝 μ) ∧ allHat μ = F := by
  have he := allHat_cont.isClosedEmbedding allHat_injective
  have ht : Tendsto (allHat ∘ P) atTop (𝓝 F) := tendsto_pi_nhds.mpr h
  obtain ⟨μ,hμ⟩ := he.isClosed_range.mem_of_tendsto ht (Eventually.of_forall
    (fun i => ⟨P i,rfl⟩))
  exact ⟨μ,he.isEmbedding.tendsto_nhds_iff.mpr (by rwa [hμ]),hμ⟩

end Sharp
end
end

/-! ## Sharp.Digits -/

/-! # Dissociation and unique bounded digits -/

section

noncomputable section
open Finset

namespace Sharp

def width (L H : ℕ → ℕ) (m : ℕ) := ∑ i ∈ range m, L i * H i

def Separated (L H : ℕ → ℕ) := ∀ m, 3*width L H m < H m

def scales (L : ℕ → ℕ) : ℕ → ℕ := Nat.rec 1 (fun i h => (1 + 3*L i)*h)

def value (H : ℕ → ℕ) (m : ℕ) (e : ℕ → ℤ) : ℤ := ∑ i ∈ range m, e i * H i

def BoundedDigits (L : ℕ → ℕ) (e : ℕ → ℤ) := ∀ i, (e i).natAbs ≤ L i
def Stops (e : ℕ → ℤ) (m : ℕ) := ∀ i, m ≤ i → e i = 0

def Spells (L H : ℕ → ℕ) (r : ℤ) (e : ℕ → ℤ) :=
  BoundedDigits L e ∧ ∃ m, Stops e m ∧ value H m e = r

variable {L H : ℕ → ℕ} {e f : ℕ → ℤ} {m n : ℕ} {r : ℤ}

@[simp] theorem width_succ (L H : ℕ → ℕ) (m : ℕ) :
    width L H (m+1) = width L H m + L m * H m := sum_range_succ _ _

theorem scales_eq (L : ℕ → ℕ) (m : ℕ) : scales L m = 1 + 3*width L (scales L) m := by
  induction m with
  | zero => simp [scales,width]
  | succ m ih =>
    rw [width_succ]
    change (1+3*L m)*scales L m = _
    linear_combination (norm := ring) ih

theorem scales_sep (L : ℕ → ℕ) : Separated L (scales L) :=
  fun m => by have := scales_eq L m; omega

theorem Separated.pos (h : Separated L H) (m : ℕ) : 0 < H m := by
  have := h m
  omega

theorem Separated.large (h : Separated L H) (hp : ∀ i, 0 < L i) (m : ℕ) : m < H m := by
  have he : m ≤ width L H m := by
    calc
      m = ∑ _ ∈ range m, (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.mul_pos (hp i) (h.pos i)
  have := h m
  omega

@[simp] theorem value_succ (H : ℕ → ℕ) (m : ℕ) (e : ℕ → ℤ) :
    value H (m+1) e = value H m e + e m * H m := sum_range_succ _ _

theorem value_bound (H : ℕ → ℕ) (m : ℕ) (he : BoundedDigits L e) :
    |value H m e| ≤ (width L H m:ℤ) := by
  unfold value width
  push_cast
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ H i), ← Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he i) (by positivity)

theorem value_extend (H : ℕ → ℕ) (ha : Stops e m) (hm : m ≤ n) : value H n e = value H m e := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [value_succ, ha n hn,zero_mul,add_zero,ih]

theorem last_digit (h : Separated L H) (he : BoundedDigits L e) (hf : BoundedDigits L f)
    (heq : value H (m+1) e = value H (m+1) f) : e m = f m := by
  rw [value_succ,value_succ] at heq
  have hs : 3*(width L H m:ℤ) < (H m:ℤ) := by exact_mod_cast h m
  have he' := abs_le.mp (value_bound H m he)
  have hf' := abs_le.mp (value_bound H m hf)
  have hp : (0:ℤ) ≤ H m := by positivity
  rcases lt_trichotomy (e m) (f m) with h'|h'|h'
  · have h'' : e m+1 ≤ f m := by omega
    nlinarith [mul_le_mul_of_nonneg_right h'' hp]
  · exact h'
  · have h'' : f m+1 ≤ e m := by omega
    nlinarith [mul_le_mul_of_nonneg_right h'' hp]


theorem digit_inj (h : Separated L H) (he : BoundedDigits L e) (hf : BoundedDigits L f)
    (heq : value H m e = value H m f) : ∀ i < m, e i = f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := last_digit h he hf heq
    rw [value_succ,value_succ,hh] at heq
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|hi
    · exact ih (add_right_cancel heq) i hi
    · exact hi.symm ▸ hh

theorem Separated.unique (h : Separated L H) (he : Spells L H r e) (hf : Spells L H r f) :
    e = f := by
  obtain ⟨he,m,ha,hm⟩ := he
  obtain ⟨hf,n,hb,hn⟩ := hf
  have hx : value H (max m n) e = value H (max m n) f := by
    rw [value_extend H ha (le_max_left _ _),value_extend H hb (le_max_right _ _),hm,hn]
  ext i
  rcases lt_or_ge i (max m n) with hi|hi
  · exact digit_inj h he hf hx i hi
  · rw [ha i (by omega),hb i (by omega)]

theorem digit_update {i : ℕ} (he : BoundedDigits L e) {k : ℤ}
    (hk : k ∈ band (L i)) : BoundedDigits L (Function.update e i k) := by
  intro j
  by_cases h : j = i
  · subst j; rw [Function.update_self]; exact in_band.mp hk
  · rw [Function.update_of_ne h]; exact he j

theorem value_update (H : ℕ → ℕ) (m : ℕ) (e : ℕ → ℤ) (k : ℤ) :
    value H m (Function.update e m k) = value H m e := by
  apply sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (mem_range.mp hi).ne]

theorem finite_spells (he : BoundedDigits L e) (H : ℕ → ℕ) (m : ℕ) :
    ∃ f, Spells L H (value H m e) f := by
  let f := fun i => if i < m then e i else 0
  refine ⟨f, ?_, m, ?_, ?_⟩
  · intro i; unfold f; split
    · exact he i
    · simp
  · intro i hi; simp [f,not_lt.mpr hi]
  · apply sum_congr rfl
    intro i hi; simp [f,mem_range.mp hi]

end Sharp
end
end

/-! ## Sharp.Product -/

/-! # Finite Riesz products and their Fourier recursion -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate

def polyHat (f : Torus → ℝ) (r : ℤ) := ∫ x, charT (-r) x * (f x:ℂ) ∂haarT

theorem poly_step {L : ℕ} {a : ℤ → ℝ} (ha : Factor L a) {f : Torus → ℝ}
    (hf : Continuous f) (H r : ℤ) :
    polyHat (fun x => f x * synth L a (H • x)) r =
      ∑ k ∈ band L, (a k:ℂ) * polyHat f (r-k*H) := by
  have e (x : Torus) : charT (-r) x * ((f x * synth L a (H • x) : ℝ):ℂ) =
      ∑ k ∈ band L, (a k:ℂ) * (charT (-(r-k*H)) x * (f x:ℂ)) := by
    rw [Complex.ofReal_mul,synth_eq _ ha.even,series,mul_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    rw [show -(r-k*H) = -r+k*H by ring, charT_plus,charT_mul]
    ring
  simp only [polyHat,e]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun _ _ => integral_const_mul _ _
  · intro k _
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    exact HasCompactSupport.of_compactSpace _

theorem polyHat_one (r : ℤ) : polyHat (fun _ => 1) r = if r = 0 then 1 else 0 := by
  simp only [polyHat,Complex.ofReal_one,mul_one,haar_char,neg_eq_zero]

theorem Factor.fourier {L : ℕ} {a : ℤ → ℝ} (ha : Factor L a) (r : ℤ) :
    polyHat (synth L a) r = if r ∈ band L then (a r:ℂ) else 0 := by
  have h := poly_step ha (f := fun _ => 1) continuous_const 1 r
  simpa only [one_zsmul,one_mul,mul_one,polyHat_one,sub_eq_zero,mul_ite,mul_zero,
    sum_ite_eq] using h

def partialProd (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ) (m : ℕ) (x : Torus) :=
  ∏ i ∈ range m, synth (L i) (a i) ((H i:ℤ) • x)

@[fun_prop] theorem partialProd_cont (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ) (m : ℕ) :
    Continuous (partialProd L H a m) := by unfold partialProd; fun_prop

variable {L H : ℕ → ℕ} {a : ℕ → ℤ → ℝ}

theorem partialProd_pos (ha : ∀ i, Factor (L i) (a i)) (H : ℕ → ℕ) (m : ℕ) (x : Torus) :
    0 < partialProd L H a m x := prod_pos fun i _ => (ha i).pos _

theorem partialProd_even (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ) (m : ℕ) (x : Torus) :
    partialProd L H a m (-x) = partialProd L H a m x := by simp only [partialProd,smul_neg,synth_even]

theorem partialProd_rec (ha : ∀ i, Factor (L i) (a i)) (H : ℕ → ℕ) (m : ℕ) (r : ℤ) :
    polyHat (partialProd L H a (m+1)) r =
      ∑ k ∈ band (L m), (a m k:ℂ) * polyHat (partialProd L H a m) (r-k*H m) := by
  rw [← poly_step (ha m) (partialProd_cont ..)]
  congr 1
  ext x
  simp only [partialProd,prod_range_succ]


theorem partialProd_support (ha : ∀ i, Factor (L i) (a i)) (H : ℕ → ℕ) (m : ℕ) (r : ℤ)
    (hr : polyHat (partialProd L H a m) r ≠ 0) :
    ∃ e, BoundedDigits L e ∧ value H m e = r := by
  induction m generalizing r with
  | zero =>
    have e : r = 0 := by
      by_contra hn
      rw [show partialProd L H a 0 = fun _ => 1 by ext; simp [partialProd],
        polyHat_one, ite_eq_right hn] at hr
      exact hr rfl
    exact ⟨fun _ => 0,by intro i; simp,by simp [value,e]⟩
  | succ m ih =>
    rw [partialProd_rec ha] at hr
    obtain ⟨k,hk,he⟩ := exists_ne_zero_of_sum_ne_zero hr
    obtain ⟨e,hb,hv⟩ := ih _ (right_ne_zero_of_mul he)
    exact ⟨Function.update e m k,digit_update hb hk,by
      rw [value_succ,value_update,Function.update_self,hv]; ring⟩

def coeffProd (a : ℕ → ℤ → ℝ) (e : ℕ → ℤ) (m : ℕ) : ℂ := ∏ i ∈ range m, (a i (e i):ℂ)

theorem partialProd_eval (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H)
    {e : ℕ → ℤ} (he : BoundedDigits L e) (m : ℕ) :
    polyHat (partialProd L H a m) (value H m e) = coeffProd a e m := by
  induction m with
  | zero =>
    rw [show partialProd L H a 0 = fun _ => 1 by ext; simp [partialProd], polyHat_one]
    simp [value,coeffProd]
  | succ m ih =>
    rw [partialProd_rec ha, sum_eq_single_of_mem (e m) (in_band.mpr (he m))]
    · rw [value_succ,add_sub_cancel_right,ih]
      unfold coeffProd
      rw [prod_range_succ,mul_comm]
    intro k hk hne
    by_contra hn
    obtain ⟨f,hf,hv⟩ := partialProd_support ha H m _ (right_ne_zero_of_mul hn)
    have hv' : value H (m+1) (Function.update f m k) = value H (m+1) e := by
      rw [value_succ, value_update, Function.update_self,hv,sub_add_cancel]
    have h' := last_digit h (digit_update hf hk) he hv'
    rw [Function.update_self] at h'
    exact hne h'

theorem partialProd_init (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H) (m : ℕ) :
    polyHat (partialProd L H a m) 0 = 1 := by
  have he : BoundedDigits L (fun _ => 0) := by intro i; simp
  simpa [value,coeffProd,fun i => (ha i).init] using partialProd_eval ha h he m

end Sharp
end
end

/-! ## Sharp.Weighted -/

/-! # Positive densities and stabilized coefficients -/

section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

variable {L H : ℕ → ℕ} {a : ℕ → ℤ → ℝ}

def weightedHaar (f : Torus → ℝ) := haarT.withDensity (fun x => ENNReal.ofReal (f x))

theorem weightedHaar_prob {f : Torus → ℝ} (hc : Continuous f)
    (hp : ∀ x, 0 < f x) (h : polyHat f 0 = 1) :
    IsProbabilityMeasure (weightedHaar f) := by
  have h' : (∫ x, f x ∂haarT) = 1 := by
    apply Complex.ofReal_injective
    simpa only [polyHat, neg_zero, charT_zero, one_mul, integral_complex_ofReal,
      Complex.ofReal_one] using h
  constructor
  rw [weightedHaar,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun x => (hp x).le),h',ENNReal.ofReal_one]

theorem weightedHaar_hat {f : Torus → ℝ} (hc : Continuous f) (hp : ∀ x, 0 < f x) (k : ℤ) :
    hat (weightedHaar f) k = polyHat f k := by
  rw [hat,weightedHaar,integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold polyHat
  simp only [ENNReal.toReal_ofReal (hp _).le, Complex.real_smul,mul_comm]

def rieszStage (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H) (m : ℕ) :
    ProbabilityMeasure Torus :=
  ⟨weightedHaar (partialProd L H a m), weightedHaar_prob (partialProd_cont ..)
    (partialProd_pos ha H m) (partialProd_init ha h m)⟩

theorem stage_hat (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H) (m : ℕ) (k : ℤ) :
    hat (rieszStage ha h m) k = polyHat (partialProd L H a m) k :=
  weightedHaar_hat (partialProd_cont ..) (partialProd_pos ha H m) _

theorem stable_coeff (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H)
    {e : ℕ → ℤ} (hb : BoundedDigits L e) {m : ℕ} (hs : Stops e m) :
    ∀ᶠ n in atTop, hat (rieszStage ha h n) (value H m e) = coeffProd a e m := by
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [stage_hat,← value_extend H hs hn,partialProd_eval ha h hb]
  symm
  apply prod_subset (range_mono hn)
  intro i _ hi
  rw [hs i (by simpa using hi),(ha i).init, Complex.ofReal_one]

theorem absent_coeff (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H)
    {k : ℤ} (hk : ¬ ∃ e, Spells L H k e) (m : ℕ) :
    hat (rieszStage ha h m) k = 0 := by
  rw [stage_hat]
  by_contra hne
  obtain ⟨e,he,rfl⟩ := partialProd_support ha H m k hne
  exact hk (finite_spells he H m)

end Sharp
end
end

/-! ## Sharp.Riesz -/

/-! # The complete separated product formula -/

section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

open scoped ComplexConjugate

theorem symmetric_of_real (μ : ProbabilityMeasure Torus) (h : ∀ k, conj (hat μ k) = hat μ k) :
    SymmetricLaw μ.toMeasure := by
  have he : μ.map (fun x => -x) = μ := by
    apply allHat_injective
    funext k
    change (∫ x, charT (-k) x ∂(μ.toMeasure.map (fun x => -x))) = hat μ k
    rw [integral_map (measurable_neg.aemeasurable) (charT_cont _).aestronglyMeasurable]
    simp_rw [charT_neg_arg, charT_neg (-k), integral_conj]
    exact h k
  exact congrArg (fun ν : ProbabilityMeasure Torus => ν.toMeasure) he

variable {L H : ℕ → ℕ} {a : ℕ → ℤ → ℝ}

structure ProductFormula (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ) (ν : Measure Torus) : Prop where
  unique : ∀ r e f, Spells L H r e → Spells L H r f → e = f
  represented : ∀ e, BoundedDigits L e → ∀ m, Stops e m →
    hat ν (value H m e) = coeffProd a e m
  absent : ∀ k, (¬ ∃ e, Spells L H k e) → hat ν k = 0

theorem ProductFormula.one_digit {ν : Measure Torus} (hf : ProductFormula L H a ν)
    (ha : ∀ i, Factor (L i) (a i)) (j : ℕ) (r : ℤ) (hr : r ∈ band (L j)) :
    hat ν (H j * r) = a j r := by
  let e := Function.update (fun _ => (0:ℤ)) j r
  have hb : BoundedDigits L e := digit_update (by intro i; simp) hr
  have hs : Stops e (j+1) := fun i hi => Function.update_of_ne (by omega : i ≠ j) _ _
  have h := hf.represented e hb _ hs
  have he : value H (j+1) e = H j * r := by
    unfold e
    rw [value_succ,value_update,Function.update_self,mul_comm]
    simp [value]
  rw [he] at h
  refine h.trans ?_
  rw [coeffProd, prod_eq_single_of_mem j (mem_range.mpr (by omega : j < j+1))]
  · simp [e]
  · intro i _ hi; simp [e,hi,(ha i).init]

theorem ProductFormula.real {ν : Measure Torus} (hf : ProductFormula L H a ν)
    (k : ℤ) : conj (hat ν k) = hat ν k := by
  by_cases hk : ∃ e, Spells L H k e
  · obtain ⟨e,he,m,hm,rfl⟩ := hk
    rw [hf.represented e he m hm]
    simp [coeffProd]
  · rw [hf.absent k hk,map_zero]


/-- Lemma 3.2. Weak convergence, symmetry, uniqueness and the coefficients at all frequencies. -/
theorem riesz_product (ha : ∀ i, Factor (L i) (a i)) (h : Separated L H) :
    ∃ ν : ProbabilityMeasure Torus, Tendsto (rieszStage ha h) atTop (𝓝 ν) ∧
      SymmetricLaw ν.toMeasure ∧ ProductFormula L H a ν.toMeasure ∧
      ∀ j r, r ∈ band (L j) → hat ν (H j * r) = a j r := by
  have he (k : ℤ) : ∃ c, ∀ᶠ m in atTop, hat (rieszStage ha h m) k = c := by
    by_cases hk : ∃ e, Spells L H k e
    · obtain ⟨e,hb,m,hs,rfl⟩ := hk
      exact ⟨_,stable_coeff ha h hb hs⟩
    · exact ⟨0,Eventually.of_forall (absent_coeff ha h hk)⟩
  choose F hF using he
  have hlim (k) : Tendsto (fun m => hat (rieszStage ha h m) k) atTop (𝓝 (F k)) :=
    tendsto_const_nhds.congr' ((hF k).mono fun _ h' => h'.symm)
  obtain ⟨ν,hν,hν'⟩ := weak_limit hlim
  have hf : ProductFormula L H a ν.toMeasure := by
    constructor
    · exact fun _ _ _ => h.unique
    · intro e hb m hs
      obtain ⟨n,hn,hn'⟩ := ((hF _).and (stable_coeff ha h hb hs)).exists
      exact (congrFun hν' _).trans (hn.symm.trans hn')
    · intro k hk
      obtain ⟨n,hn⟩ := (hF k).exists
      exact (congrFun hν' k).trans (hn.symm.trans (absent_coeff ha h hk n))
  exact ⟨ν,hν,symmetric_of_real ν hf.real,hf,hf.one_digit ha⟩

end Sharp
end
end

/-! ## Sharp.Mixture -/

/-! # Adding the optimal atom -/

section

noncomputable section
open MeasureTheory

namespace Sharp

open scoped ENNReal

def addAtom (b : ℝ) (ν : Measure Torus) : Measure Torus :=
  ENNReal.ofReal b • Measure.dirac 0 + ENNReal.ofReal (1-b) • ν

variable {b s : ℝ} {ν : Measure Torus} [IsProbabilityMeasure ν]

theorem addAtom_prob (hb : 0 ≤ b) (hb' : b ≤ 1) : IsProbabilityMeasure (addAtom b ν) := by
  constructor
  rw [addAtom,Measure.add_apply, Measure.smul_apply, Measure.smul_apply,measure_univ,measure_univ]
  simp only [smul_eq_mul,mul_one,← ENNReal.ofReal_add hb (sub_nonneg.mpr hb'),
    add_sub_cancel,ENNReal.ofReal_one]

theorem addAtom_mass (hb : 0 ≤ b) (hb' : b ≤ 1) : b ≤ (addAtom b ν).real {0} := by
  have := addAtom_prob (ν := ν) hb hb'
  have h : ENNReal.ofReal b ≤ addAtom b ν {0} := by
    simp only [addAtom,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_singleton _), smul_eq_mul, mul_one]
    exact le_add_right le_rfl
  simpa only [Measure.real, ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono (measure_ne_top _ _) h

omit [IsProbabilityMeasure ν] in
theorem addAtom_symm (b : ℝ) (hν : SymmetricLaw ν) : SymmetricLaw (addAtom b ν) := by
  unfold SymmetricLaw at *
  unfold addAtom
  rw [Measure.map_add _ _ measurable_neg,Measure.map_smul _ measurable_neg.aemeasurable,
    Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_dirac,neg_zero,hν]

theorem hat_addAtom (hb : 0 ≤ b) (hb' : b ≤ 1) (k : ℤ) :
    hat (addAtom b ν) k = b + ((1-b : ℝ):ℂ) * hat ν k := by
  have hi (μ : Measure Torus) [IsFiniteMeasure μ] : Integrable (charT (-k)) μ :=
    (charT_cont _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold hat addAtom
  rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal hb,ENNReal.toReal_ofReal (sub_nonneg.mpr hb'),integral_dirac,
    charT_at_zero,Complex.real_smul,mul_one,Complex.real_smul]

theorem addAtom_zero (hs : 2 < s) {k : ℤ} (hk : hat ν k = -(alpha s:ℂ)) :
    hat (addAtom (beta s) ν) k = 0 := by
  have hb : beta s < 1 := by linarith [beta_lt hs]
  rw [hat_addAtom (beta_pos hs).le hb.le,hk,← beta_compl hs]
  have hn : ((1 - beta s:ℝ):ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hb).ne'
  rw [Complex.ofReal_div]
  field_simp
  ring

def Extremal (R : Set ℕ) (s : ℝ) : Prop :=
  (∀ t : ℝ, Nice R t ↔ s ≤ t) ∧ ¬ VdC R ∧
    ∃ μ : ProbabilityMeasure Torus, SymmetricLaw μ.toMeasure ∧
      (∀ r ∈ R, hat μ r = 0) ∧ μ.toMeasure.real {0} = beta s

theorem extremal_of_negative {R : Set ℕ} (hs : 2 < s) (hn : Nice R s)
    (hν : SymmetricLaw ν) (h : ∀ r ∈ R, hat ν r = -(alpha s:ℂ)) :
    Extremal R s := by
  have hb := (beta_pos hs).le
  have hb' : beta s ≤ 1 := by linarith [beta_lt hs]
  let μ : ProbabilityMeasure Torus := ⟨addAtom (beta s) ν, addAtom_prob hb hb'⟩
  have hz (r) (hr : r ∈ R) : hat μ r = 0 := addAtom_zero hs (h r hr)
  have hmass : beta s ≤ μ.toMeasure.real {0} := addAtom_mass hb hb'
  have ho := optimal_atom hs hn μ hz
  obtain ⟨ht,hv⟩ := sharp_exponent hs μ hz hmass
  exact ⟨fun t => ⟨fun e => le_of_not_gt fun h' => ht t h' e,hn.mono (Set.Subset.refl _)⟩,
    hv,μ,addAtom_symm _ hν,hz,le_antisymm ho hmass⟩

end Sharp
end
end

/-! ## Sharp.Nested -/

/-! # The simultaneous nested construction for all real exponents -/

section

noncomputable section
open MeasureTheory

namespace Sharp

def lengths (i : ℕ) := (localAt i).L
def H := scales lengths

theorem lengths_pos (i : ℕ) : 0 < lengths i :=
  (Nat.zero_le _).trans_lt (((localAt i).m.φ_lt 0).trans_le (localAt i).hL)

theorem H_sep : Separated lengths H := scales_sep lengths
theorem H_large (i : ℕ) : i < H i := H_sep.large lengths_pos i

def blockTimes (i : ℕ) := (localAt i).m.D (blockAt i).d

def family (s : ℝ) : Set ℕ :=
  {r | ∃ i, s ≤ tag i ∧ ∃ u ∈ blockTimes i, r = H i * u}

theorem family_positive (s : ℝ) : 0 ∉ family s := by
  rintro ⟨i,_,u,hu,he⟩
  exact (Nat.mul_pos (H_sep.pos i) hu.1).ne he

theorem family_antitone : Antitone family := by
  rintro t s h r ⟨i,hi,u,hu,he⟩
  exact ⟨i,h.trans hi,u,hu,he⟩

variable {s t : ℝ}

theorem family_nice (hs : 2 < s) : Nice (family s) s := by
  apply nice_of_layout hs (fun i v => H i * (localAt i).m.φ v)
  intro i hi x y hxy
  rw [Nat.dist_mul_left]
  have he := (localAt i).m.edge (blockAt i).dp hxy
  exact ⟨⟨i,hi.le,_,he,rfl⟩,(H_large i).le.trans (Nat.le_mul_of_pos_right _ he.1)⟩

def ratio (s : ℝ) (i : ℕ) := if s ≤ tag i then alpha s / alpha (tag i) else 0
def adapted (s : ℝ) (i : ℕ) := adjust (ratio s i) (localAt i).coeffs

theorem adapted_factor (hs : 2 < s) (i : ℕ) : Factor (lengths i) (adapted s i) := by
  have hp := alpha_pos hs
  have hq := alpha_pos (tag_big i)
  apply (localAt i).factor.adjusted
  · unfold ratio; split <;> positivity
  · unfold ratio
    split
    next h => exact (div_le_one hq).mpr (alpha_mono hs h)
    next => norm_num

theorem adapted_value (i : ℕ) (hi : s ≤ tag i) {r : ℕ} (hr : r ∈ blockTimes i) :
    adapted s i r = -alpha s := by
  have hne : (r:ℤ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have hq := alpha_pos (tag_big i)
  rw [adapted,adjust,ratio,ite_eq_left hi,unitFreq,ite_eq_right hne,
    mul_zero,zero_add,(localAt i).values _ hr]
  field_simp

theorem family_negative (hs : 2 < s) :
    ∃ ν : ProbabilityMeasure Torus, SymmetricLaw ν.toMeasure ∧
      ∀ r ∈ family s, hat ν r = -(alpha s:ℂ) := by
  obtain ⟨ν,_,hν,_,he⟩ := riesz_product (adapted_factor hs) H_sep
  refine ⟨ν,hν,?_⟩
  rintro _ ⟨i,hi,r,hr,rfl⟩
  have hk : (r:ℤ) ∈ band (lengths i) :=
    in_band.mpr (by simpa [lengths] using hr.2.1.le.trans (localAt i).hL)
  rw [Nat.cast_mul,he i _ hk,adapted_value i hi hr,Complex.ofReal_neg]

theorem family_extremal (hs : 2 < s) : Extremal (family s) s := by
  obtain ⟨ν,hν,he⟩ := family_negative hs
  exact extremal_of_negative hs (family_nice hs) hν he

theorem family_strict (ht : 2 < t) (h : t < s) : family s ⊂ family t := by
  refine ⟨family_antitone h.le,?_⟩
  intro he
  have hn : Nice (family s) t := Nice.mono (family_nice ht) he le_rfl
  exact h.not_ge (((family_extremal (ht.trans h)).1 t).mp hn)

/-- Section 5: one family, simultaneously for every real s>2. -/
theorem nested_main :
    ∃ R : ℝ → Set ℕ, (∀ s, 2 < s → 0 ∉ R s ∧ Extremal (R s) s) ∧
      ∀ s t, 2 < t → t < s → R s ⊂ R t :=
  ⟨family,fun s hs => ⟨family_positive s,family_extremal hs⟩,
    fun _ _ ht h => family_strict ht h⟩

/-- Theorem 1.2. -/
theorem sharp_nice (hs : 2 < s) : ∃ R : Set ℕ, 0 ∉ R ∧ Extremal R s :=
  ⟨family s,family_positive s,family_extremal hs⟩

end Sharp
end
end

/-! ## Sharp.Wrap -/

/-! # The exact CRT difference set, including the wraparound representative -/

section

noncomputable section
open Finset

namespace Sharp

namespace Moduli
variable {n d r : ℕ} (m : Moduli n)

theorem D_finite (d : ℕ) : (m.D d).Finite :=
  (Set.finite_Iio m.Q).subset (fun _ h => h.2.1)

theorem D_nonempty (hd : 0 < d) (hdn : d ≤ n) : (m.D d).Nonempty := by
  obtain ⟨x,hx⟩ := realize_wt hdn
  exact ⟨_, m.edge (x := x) (y := 0) hd (by rw [distH, add_zero, hx])⟩

theorem Q_mod (i : Fin n) : (m.Q:ℤ) ≡ 0 [ZMOD m.q i] := by
  rw [Int.modEq_zero_iff_dvd]
  exact_mod_cast (dvd_prod_of_mem m.q (mem_univ i))

theorem D_wrap (hr : r ∈ m.D d) : m.Q - r ∈ m.D d := by
  obtain ⟨hp,hq,hc,hd⟩ := hr
  have he (i) : ((m.Q-r:ℕ):ℤ) ≡ -(r:ℤ) [ZMOD m.q i] := by
    rw [Nat.cast_sub hq.le]
    simpa using (m.Q_mod i).sub (Int.ModEq.refl (r:ℤ))
  refine ⟨by omega,by omega,?_,?_⟩
  · intro i
    rcases hc i with h|h|h
    · exact Or.inl ((he i).trans (by simpa using h.neg))
    · exact Or.inr (Or.inr ((he i).trans h.neg))
    · exact Or.inr (Or.inl ((he i).trans (by simpa using h.neg)))
  · have h (i) : ((m.Q-r:ℕ):ℤ) ≡ 0 [ZMOD m.q i] ↔ (r:ℤ) ≡ 0 [ZMOD m.q i] :=
      ⟨fun e => by simpa using ((he i).symm.trans e).neg,
        fun e => (he i).trans (by simpa using e.neg)⟩
    simp only [h,hd]

/-- At each of n-d zero coordinates a distinct positive prime divides r.
Even the crude count of possible divisors suffices for escape at all scales. -/
theorem D_large (hr : r ∈ m.D d) : n ≤ d + r + 1 := by
  let P := fun i => ¬ (r:ℤ) ≡ 0 [ZMOD m.q i]
  let J := univ.filter (fun i => ¬ P i)
  have he : d + #J = n := by
    rw [← hr.2.2.2]
    simpa only [J, P, card_univ,Fintype.card_fin] using
      card_filter_add_card_filter_not (s := univ) P
  have hsub : J.image m.q ⊆ range (r+1) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    have hi' : (r:ℤ) ≡ 0 [ZMOD m.q i] := not_not.mp (mem_filter.mp hi).2
    have hd : m.q i ∣ r := by exact_mod_cast Int.modEq_zero_iff_dvd.mp hi'
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hr.1 hd))
  have h := card_le_card hsub
  rw [card_image_of_injective _ m.inj,card_range] at h
  omega

end Moduli

end Sharp
end
end

/-! ## Sharp.AnyScales -/

/-! # The recurrence argument needs no lacunarity of the dilations -/

section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

theorem Block.gap_identity (b : Block) : b.p * ((b.n : ℝ) - b.d) = b.n := by
  have hp := b.pos
  rw [b.dist]
  field_simp
  ring

variable {s : ℝ} {b : ℕ → Block}

theorem crt_escape (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (hn : Tendsto (fun j => (b j).n) atTop atTop)
    (m : ∀ j, Moduli (b j).n) (N : ℕ) :
    ∀ᶠ j in atTop, ∀ r ∈ (m j).D (b j).d, N < r := by
  have hnr : Tendsto (fun j => ((b j).n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hp.eventually_lt_const (lt_add_one s),
    hnr.eventually (eventually_gt_atTop ((s+1)*(N+1)))] with j hj hj'
  intro r hr
  by_contra! h
  have hc : (b j).n ≤ (b j).d + N + 1 := by have := (m j).D_large hr; omega
  have hc' : ((b j).n:ℝ) ≤ (b j).d + (N:ℝ) + 1 := by exact_mod_cast hc
  exact hj'.not_ge (calc
    ((b j).n:ℝ) = (b j).p * (((b j).n:ℝ) - (b j).d) := (b j).gap_identity.symm
    _ ≤ (b j).p * (N+1) := mul_le_mul_of_nonneg_left (by linarith) (b j).pos.le
    _ ≤ (s+1)*(N+1) := mul_le_mul_of_nonneg_right hj.le (by positivity))

/-- The observation after (2.7): the recurrence property is independent of scale growth. -/
theorem nice_arbitrary_scales (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (hn : Tendsto (fun j => (b j).n) atTop atTop)
    (he : Tendsto (fun j => (b j).err) atTop (𝓝 0))
    (m : ∀ j, Moduli (b j).n) (D : ℕ → ℕ) (hd : ∀ j, 0 < D j) :
    Nice {r | ∃ j, ∃ w ∈ (m j).D (b j).d, r = D j * w} s := by
  intro X _ _ μ _ T hT A hA ha u hu F hf
  let φ := fun j x => D j * (m j).φ x
  let U := fun j x => (T : X → X)^[φ j x] ⁻¹' A
  choose x y hxy hmax using fun j => (b j).max_edge (U j) μ
  let M := fun j => μ.real (U j (x j) ∩ U j (y j))
  have ht : ∀ᶠ j in atTop, u < M j := tensor_eventually ha hp he
    (fun _ => measureReal_nonneg) (fun j => (b j).tensor
      (fun v => (hT.iterate (φ j v)).measurable hA)
      (fun v => (hT.iterate (φ j v)).measureReal_preimage hA.nullMeasurableSet) (hmax j)) hu
  obtain ⟨N,hN⟩ := hf.bddAbove
  obtain ⟨j,hj,hlarge⟩ := (ht.and (crt_escape hp hn m N)).exists
  have h := (m j).edge (b j).dp (hxy j)
  have eq : Nat.dist (φ j (x j)) (φ j (y j)) =
      D j * Nat.dist ((m j).φ (x j)) ((m j).φ (y j)) := Nat.dist_mul_left ..
  refine ⟨_,⟨j,_,h,eq⟩,fun e => ?_,?_⟩
  · exact (hlarge _ h).not_ge ((Nat.le_mul_of_pos_left _ (hd j)).trans (eq ▸ hN e))
  · exact hj.trans_eq (orbit_gap hT hA _ _).symm

end Sharp
end
end

/-! ## Sharp.BlockStatements -/

/-! # Fixed-modulus and exact maximum forms of the finite-block statements -/

section

noncomputable section
open Finset MeasureTheory Filter Topology

namespace Sharp

variable {n d : ℕ}

/-- Lemma 3.1 at *any* fixed prime moduli satisfying the strict weight condition.
The Fourier claims here use Haar integrals, not just the coefficient array. -/
theorem Moduli.local_polynomial (m : Moduli n) {s : ℝ} (hs : 2 < s)
    (hw : m.W < (d:ℝ)/(1+alpha s)) :
    ∃ L ≥ m.Q, ∃ a : ℤ → ℝ, Factor L a ∧ Continuous (synth L a) ∧
      (∀ x, synth L a (-x) = synth L a x) ∧
      polyHat (synth L a) 0 = 1 ∧ (∀ r ∈ m.D d, polyHat (synth L a) r = -(alpha s:ℂ)) ∧
      ∀ k : ℤ, L < k.natAbs → polyHat (synth L a) k = 0 := by
  have hp := alpha_pos hs
  rw [lt_div_iff₀ (by positivity),mul_comm] at hw
  obtain ⟨L,hL,a,ha,hv⟩ := build_factor m.Q (m.D d) (fun _ h => ⟨h.1,h.2.1.le⟩)
    (fun i => (coord (m.q i) : Torus)) (fun i => weight (m.q i))
    (fun i => (weight_pos (m.big i)).le) hp hw (fun _ h => m.finite_Fourier h)
  refine ⟨L,hL,a,ha,synth_cont _ _,synth_even _ _,?_,?_,?_⟩
  · rw [ha.fourier,ite_eq_left (zero_in_band L),ha.init, Complex.ofReal_one]
  · intro r hr
    have hk : (r:ℤ) ∈ band L := in_band.mpr (by simpa using hr.2.1.le.trans hL)
    rw [ha.fourier,ite_eq_left hk,hv r hr,Complex.ofReal_neg]
  · intro k hk
    rw [ha.fourier,ite_eq_right (fun e => hk.not_ge (in_band.mp e))]

namespace Block

def times (b : Block) (m : Moduli b.n) (h : ℕ) : Finset ℕ :=
  ((m.D_finite b.d).toFinset).image fun r => h*r

theorem inhabited_times (b : Block) (m : Moduli b.n) (h : ℕ) : (b.times m h).Nonempty :=
  (((m.D_finite b.d).toFinset_nonempty).mpr (m.D_nonempty b.dp b.dn.le)).image _

theorem times_edge (b : Block) (m : Moduli b.n) (h : ℕ) (x y : Cube b.n)
    (he : distH x y = b.d) : Nat.dist (h*m.φ x) (h*m.φ y) ∈ b.times m h := by
  rw [Nat.dist_mul_left]
  exact mem_image_of_mem _ ((m.D_finite b.d).mem_toFinset.mpr (m.edge b.dp he))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {A : Set X}

def maximum (b : Block) (m : Moduli b.n) (h : ℕ) (μ : Measure X) (T : X → X) (A : Set X) :=
  maxReturn μ T A (b.times m h) (b.inhabited_times m h)

theorem maximum_power (b : Block) (m : Moduli b.n) (h : ℕ) (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (k : ℕ) :
    2 ^ (1-b.p) * μ.real A ^ ((k:ℝ)*b.p) - b.err ≤ b.maximum m h μ T A ^ k :=
  block_power hT hA b (fun x => h * m.φ x) _ (b.inhabited_times m h) (b.times_edge m h) k

theorem maximum_liminf (b : ℕ → Block) (m : ∀ i, Moduli (b i).n) (h : ℕ → ℕ)
    {s : ℝ} (hs : 0 < s) (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (he : Tendsto (fun j => (b j).err) atTop (𝓝 0))
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    μ.real A ^ s ≤ liminf (fun j => (b j).maximum (m j) (h j) μ T A) atTop :=
  block_liminf hT hA hs b hp he (fun j x => h j * (m j).φ x) _
    (fun j => (b j).inhabited_times (m j) (h j)) (fun j => (b j).times_edge (m j) (h j))

end Block

end Sharp
end
end

/-! ## Sharp.Limsup -/

/-! # The limsup over forward images in Definition 1.1 -/

section

noncomputable section
open MeasureTheory Filter

namespace Sharp

open scoped Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem forward_corr (T : X ≃ᵐ X) (h : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (r : ℕ) :
    corr μ A ((T : X → X)^[r]) = μ.real (A ∩ (T : X → X)^[r] '' A) := by
  have hm : MeasurableSet ((T : X → X)^[r] '' A) := by
    induction r with
    | zero => simpa
    | succ n ih =>
      rw [Function.iterate_succ', Set.image_comp]
      exact T.measurableSet_image.mpr ih
  rw [← (h.iterate r).measureReal_preimage (hA.inter hm).nullMeasurableSet,
    Set.preimage_inter,(T.injective.iterate r).preimage_image,Set.inter_comm]
  rfl

def forwardLimsup (R : Set ℕ) (μ : Measure X) (T : X ≃ᵐ X) (A : Set X) :=
  limsup (fun r => μ.real (A ∩ (T : X → X)^[r] '' A)) (atTop ⊓ 𝓟 R)

def ImageNice (R : Set ℕ) (s : ℝ) : Prop :=
  R.Infinite ∧
    ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
      (ν : Measure Y) [IsProbabilityMeasure ν] (T : Y ≃ᵐ Y), MeasurePreserving T ν ν →
        ∀ A : Set Y, MeasurableSet A → 0 < ν.real A →
          ν.real A ^ s ≤ forwardLimsup R ν T A

variable {R : Set ℕ} {s : ℝ}

theorem Nice.infinite (hn : Nice R s) : R.Infinite := by
  let ν := Measure.dirac (0:ℝ)
  have : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hm : MeasurePreserving (MeasurableEquiv.refl ℝ) ν ν := MeasurePreserving.id ν
  have h := hn ν (MeasurableEquiv.refl ℝ) hm Set.univ MeasurableSet.univ (by simp)
  intro hf
  obtain ⟨r,hr,e,_⟩ := h 0 (by simp) R hf
  exact e hr

theorem nice_iff_image : Nice R s ↔ ImageNice R s := by
  constructor
  · intro h
    refine ⟨Nice.infinite h,?_⟩
    intro Y m b ν p T hT A hA ha
    have he := (returns_iff R _ (fun _ => measureReal_nonneg)
      (fun _ => prob_le_one _)).mp (h ν T hT A hA ha)
    simpa only [show ∀ r : ℕ, ν.real (A ∩ (T : Y → Y)^[r] ⁻¹' A) =
      ν.real (A ∩ (T : Y → Y)^[r] '' A) from forward_corr T hT hA,Nat.cofinite_eq_atTop,forwardLimsup] using he.2
  · rintro ⟨hi,h⟩ Y m b ν p T hT A hA ha
    apply (returns_iff R _ (fun _ => measureReal_nonneg) (fun _ => prob_le_one _)).mpr
    refine ⟨hi.cofinite_inf_principal_neBot,?_⟩
    simp only [show ∀ r : ℕ, ν.real (A ∩ (T : Y → Y)^[r] ⁻¹' A) =
      ν.real (A ∩ (T : Y → Y)^[r] '' A) from forward_corr T hT hA,Nat.cofinite_eq_atTop]
    exact h ν T hT A hA ha

end Sharp
end
end

/-! ## Sharp.Consequences -/

/-! # Consequences in the introduction and the forward-image formulation -/

section

noncomputable section
open MeasureTheory

namespace Sharp

def Strong (R : Set ℕ) : Prop :=
  R.Infinite ∧
    ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
      (ν : Measure Y) [IsProbabilityMeasure ν] (T : Y ≃ᵐ Y), MeasurePreserving T ν ν →
        ∀ A : Set Y, MeasurableSet A → 0 < ν.real A → 0 < forwardLimsup R ν T A

theorem Nice.strong {R : Set ℕ} {s : ℝ} (h : Nice R s) : Strong R := by
  refine ⟨Nice.infinite h,?_⟩
  intro _ _ _ μ _ T hT A hA hp
  exact (Real.rpow_pos_of_pos hp s).trans_le ((nice_iff_image.mp h).2 μ T hT A hA hp)

theorem beta_alt {s : ℝ} (hs : 2 < s) :
    beta s = 1/2 - 1/(2*(s-1)) := by
  have hn : 0 < s-1 := by linarith
  unfold beta
  field_simp
  ring

theorem forrest {η : ℝ} (hη : 0 < η) :
    ∃ R : Set ℕ, 0 ∉ R ∧ ImageNice R (2+η) ∧ ¬ ImageNice R 2 ∧ ¬ VdC R := by
  have h : 2 < 2 + η := lt_add_of_pos_right _ hη
  obtain ⟨R,hR,ht,hv,_⟩ := sharp_nice h
  exact ⟨R,hR,nice_iff_image.mp ((ht _).mpr le_rfl),
    fun h' => h.not_ge ((ht _).mp (nice_iff_image.mpr h')),hv⟩

theorem mountakis {b : ℝ} (hb : b < 1/2) :
    ∃ R : Set ℕ, 0 ∉ R ∧ Strong R ∧ ∃ μ : ProbabilityMeasure Torus,
      SymmetricLaw μ.toMeasure ∧ (∀ r ∈ R, hat μ r = 0) ∧ b < μ.toMeasure.real {0} := by
  have hd : 0 < 1 - 2*b := by linarith
  let s := 2 + 1/(1-2*b)
  have hs : 2 < s := lt_add_of_pos_right _ (by positivity)
  obtain ⟨R,hR,ht,_,μ,hsym,hz,hm⟩ := sharp_nice hs
  refine ⟨R,hR,Nice.strong ((ht _).mpr le_rfl),μ,hsym,hz,?_⟩
  rw [hm,beta,lt_div_iff₀ (by linarith : 0 < 2*(s-1))]
  have e : (1-2*b) * (s-2) = 1 := by
    unfold s
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hd.ne']
  nlinarith

theorem nested_image :
    ∃ R : ℝ → Set ℕ, (∀ s, 2 < s → 0 ∉ R s ∧ (∀ t : ℝ, ImageNice (R s) t ↔ s ≤ t) ∧
      ¬ VdC (R s) ∧ ∃ σ : ProbabilityMeasure Torus, SymmetricLaw σ.toMeasure ∧
        (∀ r ∈ R s, hat σ r = 0) ∧ σ.toMeasure.real {0} = (s-2)/(2*(s-1))) ∧
      ∀ s t, 2 < t → t < s → R s ⊂ R t := by
  obtain ⟨R,hR,h⟩ := nested_main
  refine ⟨R,?_,h⟩
  intro s hs
  obtain ⟨hz,ht,hv,he⟩ := hR s hs
  exact ⟨hz,fun t => nice_iff_image.symm.trans (ht t),hv,he⟩

end Sharp
end
end

/-! ## Sharp.BooleanBlocks -/

/-! # Disjoint Hamming blocks and cofinite recurrence in the Boolean group -/

section

noncomputable section
open Finset Filter MeasureTheory

namespace Sharp

/-- The countably infinite direct sum, *not* the compact product. -/
abbrev BoolGroup := ℕ →₀ Bit

def insertBlock (i : ℕ) (x : Cube (blockAt i).n) : BoolGroup :=
  ∑ j : Fin (blockAt i).n, Finsupp.single (Nat.pair i j) (x j)

theorem insertBlock_apply (i : ℕ) (x : Cube (blockAt i).n) (j : Fin (blockAt i).n) :
    insertBlock i x (Nat.pair i j) = x j := by
  simp [insertBlock, Finsupp.finsetSum_apply, Finsupp.single_apply, Nat.pair_eq_pair, Fin.val_inj]

theorem insertBlock_add (i : ℕ) (x y : Cube (blockAt i).n) :
    insertBlock i (x+y) = insertBlock i x + insertBlock i y := by
  simp [insertBlock, Finsupp.single_add, sum_add_distrib]

def boolFamily (s : ℝ) : Set BoolGroup :=
  {g | ∃ i, s ≤ tag i ∧ ∃ x, wt x = (blockAt i).d ∧ g = insertBlock i x}

theorem block_nonzero {i : ℕ} {x : Cube (blockAt i).n} (hx : wt x = (blockAt i).d) :
    x ≠ 0 := fun e => (blockAt i).dp.ne' (hx.symm.trans (wt_eq_zero.mpr e))

theorem bool_zero (s : ℝ) : 0 ∉ boolFamily s := by
  rintro ⟨i, -, x, hx, e⟩
  exact block_nonzero hx (funext fun j => by rw [← insertBlock_apply i x j, ← e]; rfl)

theorem boolean_escape (F : Set BoolGroup) (hf : F.Finite) :
    ∀ᶠ i in atTop, ∀ x : Cube (blockAt i).n, wt x = (blockAt i).d → insertBlock i x ∉ F := by
  obtain ⟨N,hN⟩ := (hf.image (fun g => g.support.sup id)).bddAbove
  filter_upwards [eventually_gt_atTop N] with i hi
  intro x hx hg
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (block_nonzero hx)
  have hm : Nat.pair i j ∈ (insertBlock i x).support :=
    Finsupp.mem_support_iff.mpr (by rw [insertBlock_apply]; exact hj)
  exact hi.not_ge ((Nat.left_le_pair i j).trans
    ((Finset.le_sup (f := id) hm).trans (hN ⟨_, hg, rfl⟩)))

theorem boolean_nice {s : ℝ} (hs : 2 < s) : GroupNice (boolFamily s) s := by
  intro X m st μ pm S A hA hpos
  let U := fun i x => S.T (insertBlock i x) ⁻¹' A
  refine returns_blocks (μ := μ) hs hpos U
    (fun _ _ => (S.mp _).measurable hA)
    (fun _ _ => (S.mp _).measureReal_preimage hA.nullMeasurableSet) ?_
  intro F hf
  filter_upwards [boolean_escape F hf] with i hi
  intro htag x y hxy
  let g := insertBlock i (x+y)
  refine ⟨g, ⟨i, htag.le, x+y, hxy, rfl⟩, hi _ hxy, ?_⟩
  have eq : S.T g ∘ S.T (insertBlock i x) = S.T (insertBlock i y) := by
    ext z
    rw [Function.comp_apply, ← S.add, show g + insertBlock i x = insertBlock i y by
      unfold g
      rw [← insertBlock_add, add_right_comm, cube_double, zero_add]]
  change corr μ A (S.T g) = _
  rw [corr, ← (S.mp (insertBlock i x)).measureReal_preimage
    (hA.inter ((S.mp g).measurable hA)).nullMeasurableSet,
    Set.preimage_inter, ← Set.preimage_comp, eq]

end Sharp
end
end

/-! ## Sharp.BooleanLaw -/

/-! # Finite Walsh probability laws -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ENNReal
variable {X : Type} [MeasurableSpace X] [Fintype X]

def flatLaw (X : Type) [MeasurableSpace X] [Fintype X] : Measure X :=
  (Fintype.card X : ℝ≥0∞)⁻¹ • Measure.count

instance flatLaw_prob [Nonempty X] : IsProbabilityMeasure (flatLaw X) := by
  have h : (Fintype.card X : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  simp [flatLaw, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _)]

theorem flatLaw_integral [MeasurableSingletonClass X] (f : X → ℝ) :
    ∫ x, f x ∂flatLaw X = (∑ x, f x) / Fintype.card X := by
  simp [flatLaw, integral_smul_measure, integral_count, div_eq_mul_inv, mul_comm]

variable {n : ℕ}
theorem wal_single (x : Cube n) (j : Fin n) : wal x (Pi.single j 1) = sgn (x j) := by
  unfold wal
  rw [prod_eq_single j]
  · simp
  · intro i _ h
    simp [h]
  · simp

theorem degree_one_sum (x : Cube n) : (∑ j, sgn (x j)) = n - 2*(wt x:ℝ) := by
  have e (j : Fin n) : sgn (x j) = 1 - (if x j ≠ 0 then 2 else 0) := by
    rcases cases_bit (x j) with h|h <;> norm_num [h]
  simp only [e,sum_sub_distrib,← sum_filter,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,wt]
  ring

def degreeLaw (b : Block) : Measure (Cube b.n) :=
  (flatLaw (Fin b.n)).map (fun j => Pi.single j 1)

instance degreeLaw_prob (b : Block) : IsProbabilityMeasure (degreeLaw b) := by
  let : Nonempty (Fin b.n) := ⟨⟨0,b.dim⟩⟩
  unfold degreeLaw
  constructor
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]

theorem degree_one (b : Block) (x : Cube b.n) (hx : wt x = b.d) :
    (∫ y, wal x y ∂degreeLaw b) = -alpha b.p := by
  have hn : (b.n:ℝ) ≠ 0 := by exact_mod_cast b.dim.ne'
  have hp := b.pos
  rw [degreeLaw,integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable,flatLaw_integral]
  simp only [wal_single,degree_one_sum,hx,b.dist,Fintype.card_fin,alpha]
  field_simp
  ring

end Sharp
end
end

/-! ## Sharp.WalshMixture -/

/-! # Tuning a character law at every Hamming radius -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ENNReal

section
variable {X : Type} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def mix (t : ℝ) : Measure X := ENNReal.ofReal t • μ + ENNReal.ofReal (1-t) • ν

theorem mix_prob {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsProbabilityMeasure (mix μ ν t) := by
  constructor
  rw [mix,Measure.add_apply, Measure.smul_apply, Measure.smul_apply,measure_univ,measure_univ]
  simp only [smul_eq_mul,mul_one,← ENNReal.ofReal_add ht (sub_nonneg.mpr ht'),
    add_sub_cancel,ENNReal.ofReal_one]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem mix_integral {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {f : X → ℝ} (h₁ : Integrable f μ) (h₂ : Integrable f ν) :
    (∫ x, f x ∂mix μ ν t) = t * (∫ x, f x ∂μ) + (1-t)*(∫ x, f x ∂ν) := by
  rw [mix, integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
    (h₂.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ht,ENNReal.toReal_ofReal (sub_nonneg.mpr ht'),smul_eq_mul,smul_eq_mul]
end

def walLaw (s : ℝ) (b : Block) : Measure (Cube b.n) :=
  if s ≤ b.p then mix (degreeLaw b) (flatLaw (Cube b.n)) (alpha s / alpha b.p)
  else flatLaw (Cube b.n)

theorem walLaw_prob {s : ℝ} (hs : 2 < s) (b : Block) : IsProbabilityMeasure (walLaw s b) := by
  unfold walLaw
  split
  next h =>
    exact mix_prob (degreeLaw b) (flatLaw (Cube b.n)) (div_nonneg (alpha_pos hs).le (alpha_pos b.big).le)
      ((div_le_one (alpha_pos b.big)).mpr (alpha_mono hs h))
  next => infer_instance

theorem walLaw_integral {s : ℝ} (hs : 2 < s) {b : Block} (h : s ≤ b.p) (x : Cube b.n)
    (hx : wt x = b.d) : (∫ y, wal x y ∂walLaw s b) = -alpha s := by
  have hne : x ≠ 0 := fun e => b.dp.ne' (hx.symm.trans (wt_eq_zero.mpr e))
  have hp := alpha_pos b.big
  rw [walLaw, ite_eq_left h, mix_integral _ _ (div_nonneg (alpha_pos hs).le hp.le)
    ((div_le_one hp).mpr (alpha_mono hs h)) Integrable.of_finite Integrable.of_finite,
    degree_one _ _ hx,flatLaw_integral,wal_sum,ite_eq_right hne,zero_div,mul_zero,add_zero,
    mul_neg,div_mul_cancel₀ _ hp.ne']

end Sharp
end
end

/-! ## Sharp.BooleanDual -/

/-! # All sign characters of the Boolean group and the optimal atom bound -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate

/-- The Pontryagin dual in coordinates. -/
abbrev BoolDual := ℕ → Bit

def pairBit (g : BoolGroup) (ω : BoolDual) : Bit :=
  g.sum fun j a => a * ω j

def chi (g : BoolGroup) (ω : BoolDual) : ℝ := sgn (pairBit g ω)

@[simp] theorem pairBit_zero (ω : BoolDual) : pairBit 0 ω = 0 :=
  Finsupp.sum_zero_index

theorem pairBit_add (g h : BoolGroup) (ω : BoolDual) :
    pairBit (g+h) ω = pairBit g ω + pairBit h ω :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

theorem pairBit_meas (g : BoolGroup) : Measurable (pairBit g) := by
  unfold pairBit Finsupp.sum
  exact Finset.measurable_sum _ (fun i _ => (Measurable.of_discrete (f := fun b => g i * b)).comp (measurable_pi_apply i))

theorem chi_meas (g : BoolGroup) : Measurable (chi g) :=
  (Measurable.of_discrete (f := sgn)).comp (pairBit_meas g)

theorem chi_add (g h : BoolGroup) (ω : BoolDual) :
    chi (g+h) ω = chi g ω * chi h ω := by
  rw [chi, pairBit_add, sgn_add]; rfl

theorem bool_neg (g : BoolGroup) : -g = g := by
  exact neg_eq_iff_add_eq_zero.mpr (by ext j; simp)

theorem boolean_phases : Phases (fun g ω => (chi g ω : ℂ)) where
  meas := fun g => Complex.continuous_ofReal.measurable.comp (chi_meas g)
  unit := fun g ω => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_sgn _
  zero := fun ω => by simp [chi]
  diff := fun g h ω => by
    rw [sub_eq_add_neg, bool_neg, chi_add, Complex.ofReal_mul, Complex.conj_ofReal]

theorem chi_trivial (g : BoolGroup) : chi g 0 = 1 := by
  simp [chi,pairBit,Finsupp.sum]

theorem sgn_sum {ι : Type*} (S : Finset ι) (f : ι → Bit) :
    sgn (∑ j ∈ S, f j) = ∏ j ∈ S, sgn (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]

theorem chi_block (i : ℕ) (x : Cube (blockAt i).n) (ω : BoolDual) :
    chi (insertBlock i x) ω = wal x (fun j => ω (Nat.pair i j)) := by
  unfold chi pairBit insertBlock wal
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul ..), sgn_sum]
  exact prod_congr rfl (fun j _ => congrArg sgn (Finsupp.sum_single_index (zero_mul _)))

/-- The atom part of Remark B.3; every probability law on the character product is allowed. -/
theorem boolean_atom_optimal {s : ℝ} {R : Set BoolGroup} (hs : 2 < s)
    (hn : GroupNice R s) (ν : Measure BoolDual) [IsProbabilityMeasure ν]
    (hz : ∀ r ∈ R, (∫ ω, chi r ω ∂ν) = 0) :
    ν.real {0} ≤ beta s := by
  apply boolean_phases.optimal (measurableSet_singleton 0) _ _ hs hn
  · rintro ω rfl g
    simp [chi_trivial]
  · intro r hr
    rw [integral_complex_ofReal, hz _ hr, Complex.ofReal_zero]

end Sharp
end
end

/-! ## Sharp.BooleanProduct -/

/-! # Combining the finite character laws without losing their marginals -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

abbrev CharacterBlocks := (i : ℕ) → Cube (blockAt i).n

def joinBlocks (ω : CharacterBlocks) (k : ℕ) : Bit :=
  if h : k.unpair.2 < (blockAt k.unpair.1).n then ω k.unpair.1 ⟨k.unpair.2,h⟩ else 0

theorem joinBlocks_meas : Measurable joinBlocks := by
  apply Measurable.of_eval
  intro k
  unfold joinBlocks
  by_cases h : k.unpair.2 < (blockAt k.unpair.1).n
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · simp only [dite_eq_right h]
    exact measurable_const

theorem joinBlocks_pair (ω : CharacterBlocks) (i : ℕ) (j : Fin (blockAt i).n) :
    joinBlocks ω (Nat.pair i j) = ω i j := by
  let pick (p : ℕ × ℕ) := if h : p.2 < (blockAt p.1).n then ω p.1 ⟨p.2,h⟩ else 0
  change pick (Nat.unpair (Nat.pair i j)) = _
  rw [Nat.unpair_pair]
  simp [pick]

theorem joinBlocks_wal (ω : CharacterBlocks) (i : ℕ) (x : Cube (blockAt i).n) :
    chi (insertBlock i x) (joinBlocks ω) = wal x (ω i) := by
  rw [chi_block]
  exact congrArg (wal x) (funext fun j => joinBlocks_pair ω i j)

theorem negative_boolean {s : ℝ} (hs : 2 < s) :
    ∃ ν : Measure BoolDual, IsProbabilityMeasure ν ∧
      ∀ g ∈ boolFamily s, (∫ ω, chi g ω ∂ν) = -alpha s := by
  let ρ := fun i => walLaw s (blockAt i)
  have : ∀ i, IsProbabilityMeasure (ρ i) := fun i => walLaw_prob hs (blockAt i)
  let μ := Measure.infinitePi ρ
  refine ⟨μ.map joinBlocks, ⟨?_⟩, ?_⟩
  · rw [Measure.map_apply joinBlocks_meas MeasurableSet.univ, Set.preimage_univ,measure_univ]
  · rintro g ⟨i,htag,x,hx,rfl⟩
    rw [integral_map joinBlocks_meas.aemeasurable (chi_meas _).aestronglyMeasurable]
    simp only [joinBlocks_wal]
    have h : Measurable (fun ω : CharacterBlocks => ω i) := measurable_pi_apply i
    rw [← integral_map (μ := μ) (f := wal x) h.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
    unfold μ
    rw [Measure.infinitePi_map_eval]
    exact walLaw_integral hs (htag.trans (blockAt_spec i).1.le) x hx

end Sharp
end
end

/-! ## Sharp.BooleanSkew -/

/-! # The probability-preserving sign extension -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

theorem flatBit_shift (a : Bit) (U : Set Bit) :
    flatLaw Bit ((fun b => b + a) ⁻¹' U) = flatLaw Bit U := by
  have hf : Function.Bijective (fun b => b + a) :=
    (Equiv.addRight a).bijective
  unfold flatLaw
  rw [Measure.smul_apply,Measure.smul_apply,Measure.count_apply (Set.toFinite _).measurableSet,
    Measure.count_apply (Set.toFinite _).measurableSet, Set.encard_preimage_of_bijective hf]

abbrev SignSpace := BoolDual × Bit

def signStep (g : BoolGroup) (z : SignSpace) : SignSpace :=
  (z.1, z.2 + pairBit g z.1)

theorem signStep_meas (g : BoolGroup) : Measurable (signStep g) :=
  measurable_fst.prodMk ((Measurable.of_discrete (f := fun b : Bit × Bit => b.1 + b.2)).comp
    (measurable_snd.prodMk ((pairBit_meas g).comp measurable_fst)))

def signLaw (ν : Measure BoolDual) : Measure SignSpace := ν.prod (flatLaw Bit)

variable (ν : Measure BoolDual)

instance signLaw_prob [IsProbabilityMeasure ν] : IsProbabilityMeasure (signLaw ν) := by
  unfold signLaw; infer_instance

theorem signStep_mp (g : BoolGroup) : MeasurePreserving (signStep g) (signLaw ν) (signLaw ν) := by
  refine ⟨signStep_meas g, ?_⟩
  ext U hU
  rw [Measure.map_apply (signStep_meas g) hU,signLaw,
    Measure.prod_apply (hU.preimage (signStep_meas g)), Measure.prod_apply hU]
  exact congrArg (fun f => ∫⁻ ω, f ω ∂ν)
    (funext fun ω => flatBit_shift (pairBit g ω) (Prod.mk ω ⁻¹' U))

def signAction : Action BoolGroup (signLaw ν) where
  T := signStep
  zero := fun x => by simp [signStep]
  add := fun g h x => by
    simp only [signStep,pairBit_add,Prod.mk.injEq,true_and]
    abel
  mp := signStep_mp ν

def spin (z : SignSpace) := sgn z.2

theorem spin_meas : Measurable spin :=
  (Measurable.of_discrete (f := sgn)).comp measurable_snd

theorem spin_square (x : SignSpace) : spin x * spin x = 1 := by
  rw [spin,← sgn_add,bit_double,sgn_zero]

theorem spin_product (g : BoolGroup) (x : SignSpace) :
    spin (signStep g x) * spin x = chi g x.1 := by
  have step : spin (signStep g x) = spin x * chi g x.1 := sgn_add _ _
  rw [step,mul_right_comm,spin_square,one_mul]

variable [IsProbabilityMeasure ν]

theorem spin_mean : (∫ z, spin z ∂signLaw ν) = 0 := by
  unfold signLaw spin
  rw [integral_fun_snd,flatLaw_integral,sum_bit]
  simp

theorem spin_corr (g : BoolGroup) :
    (∫ z, spin (signStep g z) * spin z ∂signLaw ν) = ∫ ω, chi g ω ∂ν := by
  simp only [spin_product,signLaw]
  rw [integral_fun_fst]
  simp

end Sharp
end
end

/-! ## Sharp.Observable -/

/-! # Optimizing the integral of an observable -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

open scoped ComplexConjugate
variable {G : Type} [AddGroup G] {X : Type*} [MeasurableSpace X] {μ : Measure X}

def autoReal (S : Action G μ) (f : X → ℂ) (g : G) :=
  (∫ x, f (S.T g x) * conj (f x) ∂μ).re

theorem Action.integral (S : Action G μ) (g : G) (f : X → ℂ) :
    (∫ x, f (S.T g x) ∂μ) = ∫ x, f x ∂μ :=
  MeasurePreserving.integral_comp' (f := S.equiv g) (S.mp g) f

theorem autoReal_diff (S : Action G μ) (f : X → ℂ) (g h : G) :
    autoReal S f (g-h) = (∫ x, f (S.T g x) * conj (f (S.T h x)) ∂μ).re := by
  rw [autoReal, ← S.integral h (fun x => f (S.T (g-h) x) * conj (f x))]
  simp only [← S.add, sub_add_cancel]

variable [IsProbabilityMeasure μ]

theorem observable_dom (S : Action G μ) {f : X → ℂ} (hf : MemLp f 2 μ)
    (h1 : (∫ x, ‖f x‖^2 ∂μ) = 1) : Dominates (autoReal S f) (‖∫ x, f x ∂μ‖^2) := by
  constructor
  · simp only [autoReal,S.zero,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      integral_complex_ofReal,h1,Complex.ofReal_re]
  · intro g
    have h := autoReal_diff S f 0 g
    rw [zero_sub] at h
    rw [h,autoReal]
    have e (x : X) : f (S.T 0 x) * conj (f (S.T g x)) =
        conj (f (S.T g x) * conj (f x)) := by simp [S.zero,mul_comm]
    simp only [e, integral_conj, Complex.conj_re]
  intro I fi v a
  let Y := fun i x => f (S.T (v i) x)
  have hy (i) : MemLp (Y i) 2 μ := hf.comp_measurePreserving (S.mp _)
  simp_rw [autoReal_diff]
  rw [← integrated_gram a Y hy]
  apply le_trans _ (mean_sq (linComb_mem a Y hy))
  have e : (∫ x, linComb a Y x ∂μ) = ((∑ i, a i):ℝ) * (∫ x, f x ∂μ) := by
    unfold linComb
    rw [integral_finsetSum _ (fun i _ => ((hy i).const_mul (a i)).integrable (by norm_num))]
    simp only [Y,integral_const_mul,S.integral,Complex.ofReal_sum,sum_mul]
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,mul_comm]

theorem observable_optimal [Countable G] {R : Set G} {s : ℝ} (hs : 2 < s)
    (hn : GroupNice R s) (S : Action G μ) {f : X → ℂ} (hf : MemLp f 2 μ)
    (h1 : (∫ x, ‖f x‖^2 ∂μ) = 1)
    (hz : ∀ r ∈ R, (∫ x, f (S.T r x) * conj (f x) ∂μ) = 0) :
    ‖∫ x, f x ∂μ‖ ≤ Real.sqrt (beta s) :=
  Real.le_sqrt_of_sq_le ((observable_dom S hf h1).optimal
    (fun r hr => by rw [autoReal, hz r hr, Complex.zero_re]) hs hn)

end Sharp
end
end

/-! ## Sharp.SpinObservable -/

/-! # A bounded real observable with the optimal mean -/

section

noncomputable section
open Real MeasureTheory

namespace Sharp

open scoped ENNReal

def spinFunc (s : ℝ) (z : SignSpace) : ℝ :=
  (√(alpha s) + spin z) / √(1 + alpha s)

theorem spinFunc_meas (s : ℝ) : Measurable (spinFunc s) :=
  (measurable_const.add spin_meas).div_const _

theorem spinFunc_bound (s : ℝ) (z : SignSpace) :
    ‖spinFunc s z‖ ≤ (√(alpha s)+1) / √(1+alpha s) := by
  unfold spinFunc
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg (1 + alpha s))]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  simpa only [spin,abs_of_nonneg (sqrt_nonneg _),abs_sgn] using
    abs_add_le (√(alpha s)) (spin z)

variable (ν : Measure BoolDual) [IsProbabilityMeasure ν] {s : ℝ}

theorem spinFunc_lp (s : ℝ) (p : ℝ≥0∞) : MemLp (spinFunc s) p (signLaw ν) :=
  MemLp.of_bound (spinFunc_meas s).aestronglyMeasurable _
    (Filter.Eventually.of_forall (spinFunc_bound s))

theorem spin_int : Integrable spin (signLaw ν) :=
  Integrable.of_bound spin_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs,spin,abs_sgn])

theorem spinFunc_mean (hs : 2 < s) :
    (∫ z, spinFunc s z ∂signLaw ν) = √(beta s) := by
  rw [beta_form hs,sqrt_div (alpha_pos hs).le]
  unfold spinFunc
  rw [integral_div, integral_add (integrable_const _) (spin_int ν),spin_mean]
  simp

theorem spinFunc_corr (hs : 2 < s) (g : BoolGroup) :
    (∫ z, spinFunc s ((signAction ν).T g z) * spinFunc s z ∂signLaw ν) =
      (alpha s + (∫ ω, chi g ω ∂ν)) / (1 + alpha s) := by
  let μ := signLaw ν
  let S := signAction ν
  let v := fun z => spin (S.T g z)
  have hv : Integrable v μ := by
    apply Integrable.of_bound (spin_meas.comp (S.mp g).measurable).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact (abs_sgn _).le
  have hv0 : (∫ z, v z ∂μ) = 0 := by
    exact (MeasurePreserving.integral_comp' (f := S.equiv g) (S.mp g) spin).trans (spin_mean ν)
  have hi : Integrable (fun z => v z * spin z) μ := by
    apply Integrable.of_bound (hv.aestronglyMeasurable.mul (spin_int ν).aestronglyMeasurable) 1
    exact Filter.Eventually.of_forall fun z => by
      simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, v, spin, abs_sgn,one_mul,le_refl]
  have ha := alpha_pos hs
  have e (z : SignSpace) :
      spinFunc s (S.T g z) * spinFunc s z =
        (alpha s + √(alpha s) * (v z + spin z) + v z * spin z) / (1+alpha s) := by
    change (√(alpha s) + v z) / _ * ((√(alpha s) + spin z) / _) = _
    rw [div_mul_div_comm,← sq,Real.sq_sqrt (by positivity : 0 ≤ 1 + alpha s)]
    congr 1
    nlinarith [Real.sq_sqrt ha.le]
  change (∫ z, spinFunc s (S.T g z) * spinFunc s z ∂μ) = _
  simp only [e]
  have hj : Integrable (fun z => √(alpha s) * (v z + spin z)) μ :=
    (hv.add (spin_int ν)).const_mul _
  have hk : Integrable (fun z => alpha s + √(alpha s) * (v z + spin z)) μ :=
    (integrable_const _).add hj
  have hc : (∫ z, v z * spin z ∂μ) = ∫ ω, chi g ω ∂ν := spin_corr ν g
  have hm : (∫ z, spin z ∂μ) = 0 := spin_mean ν
  rw [integral_div,integral_add hk hi,hc,integral_add (integrable_const _) hj,
    integral_const_mul,integral_add hv (spin_int ν),hv0,hm,integral_const]
  simp [μ]

end Sharp
end
end

/-! ## Sharp.GroupWitness -/

/-! # Dynamical vdC witnesses and comparison with the general mean bound -/

section

noncomputable section
open Real MeasureTheory

namespace Sharp

open scoped ComplexConjugate ENNReal

variable {G : Type} [AddGroup G] {R : Set G} {s t : ℝ}

/-- Appendix B, dynamical formulation with bounded complex observables. -/
def GroupVdC (R : Set G) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (S : Action G μ)
    (f : X → ℂ), MemLp f ∞ μ →
    (∀ r ∈ R, (∫ x, f (S.T r x) * conj (f x) ∂μ) = 0) → (∫ x, f x ∂μ) = 0

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Action G μ} {f : X → ℝ}

structure RealWitness (R : Set G) (s : ℝ) (S : Action G μ) (f : X → ℝ) : Prop where
  bounded : MemLp f ∞ μ
  L2 : MemLp f 2 μ
  unit : (∫ x, f x ^ 2 ∂μ) = 1
  mean : (∫ x, f x ∂μ) = √(beta s)
  pos : 0 < (∫ x, f x ∂μ)
  vanish : ∀ r ∈ R, (∫ x, f (S.T r x) * f x ∂μ) = 0

theorem RealWitness.norm (hw : RealWitness R s S f) : eLpNorm f 2 μ = 1 := by
  rw [hw.L2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num [Real.norm_eq_abs, Real.rpow_two, sq_abs,hw.unit]

theorem real_as_complex (S : Action G μ) (f : X → ℝ) (r : G) :
    (∫ x, (f (S.T r x) : ℂ) * conj (f x : ℂ) ∂μ) =
      Complex.ofReal (∫ x, f (S.T r x) * f x ∂μ) := by
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul,integral_complex_ofReal]

theorem RealWitness.not_vdc {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {A : Action G ν} {v : Y → ℝ}
    (hw : RealWitness R s A v) : ¬ GroupVdC R := by
  intro h
  have he := h ν A (fun x => (v x:ℂ)) hw.bounded.ofReal
    (fun r hr => by rw [real_as_complex,hw.vanish r hr, Complex.ofReal_zero])
  rw [integral_complex_ofReal,Complex.ofReal_eq_zero] at he
  exact hw.pos.ne' he

variable [IsProbabilityMeasure μ] [Countable G]

theorem real_observable_optimal (hs : 2 < s) (hn : GroupNice R s) (S : Action G μ)
    (hf : MemLp f 2 μ) (h1 : (∫ x, f x^2 ∂μ) = 1)
    (hz : ∀ r ∈ R, (∫ x, f (S.T r x) * f x ∂μ) = 0) :
    |∫ x, f x ∂μ| ≤ √(beta s) := by
  have h := observable_optimal hs hn S (f := fun x => (f x:ℂ)) hf.ofReal
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using h1)
    (fun r hr => by rw [real_as_complex,hz r hr,Complex.ofReal_zero])
  rwa [integral_complex_ofReal, Complex.norm_real,Real.norm_eq_abs] at h

theorem RealWitness.obstruct (hw : RealWitness R s S f) (hs : 2 < s) (ht : t < s) :
    ¬ GroupNice R t := by
  have hd := observable_dom S (f := fun x => (f x : ℂ)) hw.L2.ofReal
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hw.unit)
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    hw.mean,Real.sq_sqrt (beta_pos hs).le] at hd
  apply hd.obstruct _ hs le_rfl ht
  intro r hr
  rw [autoReal,real_as_complex,hw.vanish r hr,Complex.ofReal_zero,Complex.zero_re]

end Sharp
end
end

/-! ## Sharp.BooleanMain -/

/-! # Appendix B: the full result for the countably infinite Boolean group -/

section

noncomputable section
open Real MeasureTheory

namespace Sharp

variable {s t : ℝ}

theorem spin_witness (hs : 2 < s) (ν : Measure BoolDual) [IsProbabilityMeasure ν]
    (hn : ∀ g ∈ boolFamily s, (∫ ω, chi g ω ∂ν) = -alpha s) :
    RealWitness (boolFamily s) s (signAction ν) (spinFunc s) where
  bounded := spinFunc_lp _ _ _
  L2 := spinFunc_lp _ _ _
  unit := by
    have he := spinFunc_corr ν hs 0
    have ha : 0 < 1 + alpha s := by linarith [alpha_pos hs]
    rw [show chi 0 = fun _ => 1 by funext; simp [chi],integral_const,
      probReal_univ,one_smul,add_comm (alpha s),div_self ha.ne'] at he
    simpa only [Action.zero,sq] using he
  mean := spinFunc_mean ν hs
  pos := by rw [spinFunc_mean ν hs]; exact sqrt_pos.mpr (beta_pos hs)
  vanish := fun g hg => by rw [spinFunc_corr ν hs,hn g hg,add_neg_cancel,zero_div]

def BooleanExtremal (R : Set BoolGroup) (s : ℝ) : Prop :=
  (∀ t : ℝ, GroupNice R t ↔ s ≤ t) ∧ ¬ GroupVdC R ∧
    ∃ (μ : Measure SignSpace) (_ : IsProbabilityMeasure μ)
      (S : Action BoolGroup μ) (f : SignSpace → ℝ), RealWitness R s S f

theorem boolean_extremal (hs : 2 < s) : BooleanExtremal (boolFamily s) s := by
  obtain ⟨ν,hν,hχ⟩ := negative_boolean hs
  have hw := spin_witness hs ν hχ
  exact ⟨fun _ => ⟨fun e => le_of_not_gt fun h => hw.obstruct hs h e,
    GroupNice.mono (boolean_nice hs) (Set.Subset.refl _)⟩,hw.not_vdc,
    signLaw ν, inferInstance, signAction ν, spinFunc s, hw⟩

/-- Theorem B.1, including the explicit measure-preserving action and real witness. -/
theorem boolean_main (hs : 2 < s) :
    ∃ R : Set BoolGroup, 0 ∉ R ∧ BooleanExtremal R s :=
  ⟨boolFamily s, bool_zero s, boolean_extremal hs⟩

theorem boolean_strict (ht : 2 < t) (h : t < s) : boolFamily s ⊂ boolFamily t := by
  constructor
  · rintro g ⟨i,hi,hg⟩
    exact ⟨i,h.le.trans hi,hg⟩
  · intro e
    have hn : GroupNice (boolFamily s) t := GroupNice.mono (boolean_nice ht) e le_rfl
    exact h.not_ge (((boolean_extremal (ht.trans h)).1 t).mp hn)

theorem boolean_nested :
    ∃ R : ℝ → Set BoolGroup, (∀ s, 2 < s → 0 ∉ R s ∧ BooleanExtremal (R s) s) ∧
      ∀ s t, 2 < t → t < s → R s ⊂ R t :=
  ⟨boolFamily, fun s hs => ⟨bool_zero s,boolean_extremal hs⟩,fun _ _ ht h => boolean_strict ht h⟩

end Sharp
end
end

/-! ## Sharp.BooleanAtom -/

/-! # Attainment of the optimal mass in the Boolean character model -/

section

noncomputable section
open MeasureTheory

namespace Sharp

theorem boolean_atom_attained {s : ℝ} (hs : 2 < s) :
    ∃ σ : Measure BoolDual, IsProbabilityMeasure σ ∧
      (∀ r ∈ boolFamily s, (∫ ω, chi r ω ∂σ) = 0) ∧ σ.real {0} = beta s := by
  obtain ⟨ν,hν,hχ⟩ := negative_boolean hs
  have hb := (beta_pos hs).le
  have hb' : beta s < 1 := by linarith [beta_lt hs]
  let σ := mix (Measure.dirac 0) ν (beta s)
  have hσ : IsProbabilityMeasure σ := mix_prob _ _ hb hb'.le
  have hi (r) (μ : Measure BoolDual) [IsProbabilityMeasure μ] : Integrable (chi r) μ :=
    Integrable.of_bound (chi_meas r).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,chi,abs_sgn])
  have hz (r) (hr : r ∈ boolFamily s) : (∫ ω, chi r ω ∂σ) = 0 := by
    unfold σ
    rw [mix_integral _ _ hb hb'.le (hi r _) (hi r _),integral_dirac,chi_trivial,hχ _ hr,
      ← beta_compl hs]
    have hne := (sub_pos.mpr hb').ne'
    field_simp
    ring
  refine ⟨σ,hσ,hz,le_antisymm (boolean_atom_optimal hs (boolean_nice hs) σ hz) ?_⟩
  have h : ENNReal.ofReal (beta s) ≤ σ {0} := by
    simp only [σ,mix,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_singleton _), smul_eq_mul,mul_one]
    exact le_add_right le_rfl
  simpa only [Measure.real,ENNReal.toReal_ofReal hb] using ENNReal.toReal_mono (measure_ne_top _ _) h

end Sharp
end
end

/-! ## Sharp.CharacterSpace -/

/-! # The coordinate parametrization omits no characters -/

section

noncomputable section
open MeasureTheory

namespace Sharp

/-- An unrestricted complex character: for this discrete group every one is continuous,
and the order-two law forces its image to be in the unit circle. -/
def IsBoolChar (u : BoolGroup → ℂ) : Prop :=
  u 0 = 1 ∧ ∀ g h, u (g + h) = u g * u h

theorem chi_character (ω : BoolDual) : IsBoolChar (fun g => (chi g ω : ℂ)) :=
  ⟨boolean_phases.zero _, fun g h => by simp only [chi_add, Complex.ofReal_mul]⟩

theorem chi_basis (i : ℕ) (ω : BoolDual) :
    chi (Finsupp.single i 1) ω = sgn (ω i) := by
  rw [chi,pairBit,Finsupp.sum_single_index (zero_mul _),one_mul]

theorem chi_inj : Function.Injective (fun ω : BoolDual => fun g => (chi g ω : ℂ)) := by
  intro ω η e
  funext i
  have he := congrFun e (Finsupp.single i 1)
  simp only [chi_basis,Complex.ofReal_inj] at he
  rcases cases_bit (ω i) with h|h <;> rcases cases_bit (η i) with h'|h'
  · exact h.trans h'.symm
  · norm_num [h,h'] at he
  · norm_num [h,h'] at he
  · exact h.trans h'.symm

theorem char_representation {u : BoolGroup → ℂ} (hu : IsBoolChar u) :
    ∃! ω : BoolDual, u = fun g => (chi g ω : ℂ) := by
  have hz (g : BoolGroup) : ∃ b : Bit, u g = (sgn b : ℂ) := by
    have e : u g ^ 2 = 1 := by
      rw [sq,← hu.2, ← show (0 : BoolGroup) = g+g from by ext; simp,hu.1]
    rcases sq_eq_one_iff.mp e with he|he
    · exact ⟨0,by simp [he]⟩
    · exact ⟨1,by simp [he]⟩
  choose ω hω using fun i => hz (Finsupp.single i 1)
  have he : u = fun g => (chi g ω : ℂ) := by
    funext g
    induction g using Finsupp.induction_linear with
    | zero => exact hu.1.trans (boolean_phases.zero ω).symm
    | add g h ig ih => rw [hu.2,ig,ih,chi_add,Complex.ofReal_mul]
    | single i b =>
      rcases cases_bit b with rfl|rfl
      · simp [hu.1,chi]
      · rw [chi_basis,hω]
  exact ⟨ω,he,fun η hη => chi_inj (hη.symm.trans he)⟩

end Sharp
end
end

/-! ## Sharp.BooleanGaussian -/

/-! # The Boolean Gaussian obstruction, with a common family of events for every lower exponent -/

section

noncomputable section
open MeasureTheory Filter Topology

namespace Sharp

theorem boolean_covariance (ν : Measure BoolDual) [IsProbabilityMeasure ν] :
    Covariance (G := BoolGroup) (fun g => ∫ ω, chi g ω ∂ν) := by
  have hd := boolean_phases.dom (μ := ν) MeasurableSet.empty (by simp)
  have hc := hd.residual (b := 0) measureReal_nonneg zero_lt_one
  simpa only [show remainder (transReal (fun g ω => (chi g ω:ℂ)) ν) 0 =
      (fun g => ∫ ω, chi g ω ∂ν) by
    funext g
    simp [remainder,transReal,integral_complex_ofReal]] using hc

set_option maxHeartbeats 650000 in
theorem boolean_gaussian {s : ℝ} (hs : 2 < s) :
    ∃ (c : BoolGroup → ℝ) (ν : ProbabilityMeasure (BoolGroup → ℝ)),
      Covariance c ∧ Joint c ν.toMeasure ∧
      (∀ r ∈ boolFamily s, c r = -alpha s) ∧
      (∀ u ≥ 1, tailLower u ≤ ν.toMeasure.real (exceed u) ∧
        ∀ r ∈ boolFamily s, corr ν.toMeasure (exceed u) (shift r) ≤ tailUpper s u) ∧
      ∀ t : ℝ, 0 ≤ t → t < s →
        Tendsto (fun u => sSup ((fun r => corr ν.toMeasure (exceed u) (shift r) /
          ν.toMeasure.real (exceed u) ^ t) '' boolFamily s)) atTop (𝓝 0) := by
  obtain ⟨σ,hσ,hχ⟩ := negative_boolean hs
  have hn : (boolFamily s).Nonempty := by
    have h := boolean_nice hs (signLaw σ) (signAction σ) Set.univ MeasurableSet.univ (by simp)
    obtain ⟨r,hr,_⟩ := h 0 (by simp) ∅ Set.finite_empty
    exact ⟨r,hr⟩
  have hc := boolean_covariance σ
  obtain ⟨ν,hν⟩ := hc.realize
  have hupp (u) (hu : 1 ≤ u) (r) (hr : r ∈ boolFamily s) :
      corr ν.toMeasure (exceed u) (shift r) ≤ tailUpper s u := by
    have h := hν.exceed_upper hc (hχ _ hr) (alpha_lt hs) hu
    rw [alpha_exp hs] at h
    exact h
  refine ⟨_,ν,hc,hν,hχ,fun u hu => ⟨hν.exceed_lower hc hu,hupp u hu⟩,?_⟩
  intro t ht hts
  exact tail_sup_limit hn (fun u => ν.toMeasure.real (exceed u))
    (fun u r => corr ν.toMeasure (exceed u) (shift r)) (fun _ hu => hν.exceed_lower hc hu)
    (fun u hu r hr => ⟨measureReal_nonneg,hupp u hu r hr⟩) ht hts

end Sharp
end
end

/-! ## Sharp.Bridges -/

/-! # Bridges from the proof library to the independent formulations -/

section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

theorem paper_pairs {n : ℕ} (B : Finset (Cube n)) (d : ℕ) : Paper.pairs B d = within B d := by
  ext ⟨x,y⟩
  unfold Paper.pairs within edges
  rw [Finset.mem_filter,Finset.mem_product,Finset.mem_filter,Finset.mem_filter,
    distH_eq,Paper.distance, and_comm, and_assoc]
  simp

theorem paper_prob {n : ℕ} (B : Finset (Cube n)) (d : ℕ) :
    Paper.probability B d = edgeProb B d := by
  rw [Paper.probability, paper_pairs]
  rfl

def Paper.GoodBlock.toBlock (b : Paper.GoodBlock) : Block where
  n := b.n
  d := b.d
  p := b.p
  err := b.ε
  dp := b.dp
  dn := b.dn
  ev := b.even
  big := b.big
  dist := b.radius
  error := b.error
  lower := fun B => by rw [← paper_prob]; exact b.bound B

def Paper.Primes.toModuli {n : ℕ} (m : Paper.Primes n) : Moduli n :=
  ⟨m.q,m.prime,m.big,m.inj⟩

theorem paper_vdc {R : Set ℕ} : Paper.vdc R → VdC R := by
  intro h μ hm hz
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr (h μ hm hz)

theorem paper_sharp {s : ℝ} {R : Set ℕ} (h : 0 ∉ R) (he : Extremal R s) : Paper.sharp R s :=
  ⟨h,fun t => nice_iff_image.symm.trans (he.1 t),fun e => he.2.1 (paper_vdc e),he.2.2⟩

theorem action_acts {G X : Type} [AddGroup G] [MeasurableSpace X] {μ : Measure X}
    (S : Action G μ) : Paper.acts μ S.T := ⟨S.zero,S.add,S.mp⟩

def makeAction {G X : Type} [AddGroup G] [MeasurableSpace X]
    {μ : Measure X} {T : G → X → X} (h : Paper.acts μ T) : Action G μ :=
  ⟨T,h.1,h.2.1,h.2.2⟩

theorem group_infinite {G : Type} [AddGroup G] {R : Set G} {s : ℝ}
    (h : GroupNice R s) : R.Infinite := by
  let μ := Measure.dirac (0:ℝ)
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let S : Action G μ := ⟨fun _ => id,fun _ => rfl,fun _ _ _ => rfl,
    fun _ => MeasurePreserving.id μ⟩
  intro hf
  obtain ⟨g,hg,e,_⟩ := h μ S Set.univ MeasurableSet.univ (by simp) 0 (by simp) R hf
  exact e hg

theorem paper_group_iff {R : Set BoolGroup} {s : ℝ} :
    Paper.nice₂ R s ↔ GroupNice R s := by
  constructor
  · rintro ⟨hi,h⟩ X m b μ p S A hA ha
    apply (returns_iff R _ (fun _ => measureReal_nonneg) (fun _ => prob_le_one _)).mpr
    exact ⟨hi.cofinite_inf_principal_neBot,h μ S.T (action_acts S) A hA ha⟩
  · intro h
    refine ⟨group_infinite h,?_⟩
    intro X m b μ p T hT A hA ha
    exact ((returns_iff R _ (fun _ => measureReal_nonneg) (fun _ => prob_le_one _)).mp
      (h μ (makeAction hT) A hA ha)).2

theorem paper_sharp₂ {R : Set BoolGroup} {s : ℝ} (h : 0 ∉ R) (he : BooleanExtremal R s) :
    Paper.sharp₂ R s := by
  obtain ⟨ht,hv,μ,hμ,S,f,hw⟩ := he
  refine ⟨h,fun t => paper_group_iff.trans (ht t),?_,SignSpace,inferInstance,
    inferInstance,μ,hμ,S.T,f,action_acts S,hw.bounded,hw.L2,hw.norm,hw.mean,hw.pos,hw.vanish⟩
  intro e
  apply hv
  intro X m b ν p U
  exact e ν U.T (action_acts U)

end Sharp
end
end

/-! ## Sharp.MainTargets -/

/-! # Certificate targets for the introduction, Corollary 4.2 and Section 5 -/

section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Theorem 1.2, including the optimal symmetric measure and the exact threshold. -/
theorem theorem_1_2 (s : ℝ) (hs : 2 < s) : ∃ R : Set ℕ, Paper.sharp R s := by
  obtain ⟨R,hR,h⟩ := sharp_nice hs
  exact ⟨R,paper_sharp hR h⟩

/-- Theorem 1.3: the upper bound requires no symmetry assumption. -/
theorem theorem_1_3 (s : ℝ) (hs : 2 < s) (R : Set ℕ) (hR : Paper.nicely R s)
    (σ : Measure Paper.Circle) [IsProbabilityMeasure σ]
    (hz : ∀ r ∈ R, Paper.fourierCoeff σ r = 0) : σ.real {0} ≤ (s-2)/(2*(s-1)) := by
  exact optimal_atom hs (nice_iff_image.mpr hR) σ hz

/-- Section 5: one strictly decreasing family for all real parameters simultaneously. -/
theorem nested_section_5 :
    ∃ R : ℝ → Set ℕ, (∀ s, 2 < s → Paper.sharp (R s) s) ∧
      ∀ s t, 2 < t → t < s → R s ⊂ R t := by
  obtain ⟨R,hR,h⟩ := nested_main
  exact ⟨R,fun s hs => paper_sharp (hR s hs).1 (hR s hs).2,h⟩

/-- Corollary 4.2, for every set with an extremal spectral witness. -/
theorem corollary_4_2 (s : ℝ) (hs : 2 < s) (R : Set ℕ)
    (σ : Measure Paper.Circle) [IsProbabilityMeasure σ]
    (hz : ∀ r ∈ R, Paper.fourierCoeff σ r = 0) (ha : (s-2)/(2*(s-1)) ≤ σ.real {0}) :
    ∀ t : ℝ, t < s → ¬ Paper.nicely R t := by
  exact fun t ht hn => (sharp_exponent hs σ hz ha).1 t ht (nice_iff_image.mpr hn)

/-- Answer to Forrest's question. -/
theorem question_forrest (η : ℝ) (hη : 0 < η) :
    ∃ R : Set ℕ, 0 ∉ R ∧ Paper.nicely R (2+η) ∧ ¬ Paper.nicely R 2 ∧ ¬ Paper.vdc R := by
  obtain ⟨R,hR,hs,ht,hv⟩ := forrest hη
  exact ⟨R,hR,hs,ht,fun e => hv (paper_vdc e)⟩

/-- Answer to Mountakis's question; the law can be symmetric. -/
theorem question_mountakis (b : ℝ) (hb : b < 1/2) :
    ∃ R : Set ℕ, 0 ∉ R ∧ Paper.strongly R ∧ ∃ σ : ProbabilityMeasure Paper.Circle,
      σ.toMeasure.map (fun x => -x) = σ.toMeasure ∧
      (∀ r ∈ R, Paper.fourierCoeff σ r = 0) ∧ b < σ.toMeasure.real {0} := by
  exact mountakis hb

end Certified

end Sharp
end
end

/-! ## Sharp.CubeTargets -/

/-! # Certificate targets for Theorem 2.1 and Appendix A -/

section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Theorem 2.1: ordered Hamming pairs and the uniform logarithmic error. -/
theorem theorem_2_1 (γ : ℝ) (hg : 0 < γ) (hg' : γ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      Tendsto (fun n : ℕ => C * ((log ((n:ℝ)+1))^2 / n)) atTop (𝓝 0) ∧
      ∀ n ≥ N, ∀ d : ℕ, (d:ℝ) = (1-γ)*n → Even d →
        ∀ B : Finset (Paper.V n),
          2 * (Paper.density B / 2) ^ (1/γ) - C * ((log ((n:ℝ)+1))^2 / n) ≤
            Paper.probability B d := by
  obtain ⟨C,hC,N,h⟩ := density_Frankl_Rodl hg hg'
  refine ⟨C,hC,N,?_,?_⟩
  · simpa only [logErr,mul_zero] using logErr_tendsto.const_mul C
  · intro n hn d hd he B
    rw [paper_prob]
    exact h n hn d hd he B

/-- Lemma A.1, including t=1 and p=1. -/
theorem lemma_A_1 (p t : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (((1+t)^p+(1-t)^p)/2)^(2/p) ≤ 1-(1-p)*t^2 := by
  exact scalar_bound hp hp' ht ht'

/-- Lemma A.2 for arbitrary nonnegative functions and signed noise. -/
theorem lemma_A_2 (n : ℕ) (ρ : ℝ) (hr : |ρ| < 1)
    (f g : Paper.V n → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    Paper.normP (1-|ρ|) f * Paper.normP (1-|ρ|) g ≤ Paper.bracket f (Paper.noise ρ g) := by
  exact reverse_hypercontractivity hr f g hf hg

/-- The set version in Lemma A.2. -/
theorem lemma_A_2_sets (n : ℕ) (ρ : ℝ) (hr : |ρ| < 1) (B : Finset (Paper.V n)) :
    Paper.density B ^ (2/(1-|ρ|)) ≤ Paper.bracket (fun x => if x ∈ B then 1 else 0)
      (Paper.noise ρ (fun x => if x ∈ B then 1 else 0)) := by
  exact noise_indicator hr B

/-- Lemma A.3: low degree, reflection and middle degree, without asymptotic notation. -/
theorem lemma_A_3 (n d k : ℕ) (hd : 0 < d) (hdn : d < n) (hk : k ≤ n) :
    |Paper.eigen n d k - (1 - 2*(d:ℝ)/n)^k| ≤ (k:ℝ)*(k-1:ℕ)/n ∧
    Paper.eigen n d (n-k) = (-1)^d * Paper.eigen n d k ∧
    |Paper.eigen n d k| ≤ ((n:ℝ)+1)*(((d:ℝ)/n)^2 + (1-d/(n:ℝ))^2)^min k (n-k) := by
  exact spectral_estimates hd hdn hk

/-- Lemma A.4, the operator norm bound in its homogeneous all-vectors form. -/
theorem lemma_A_4 (η : ℝ) (hη : 0 < η) (hη' : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, η*n ≤ d → (d:ℝ)+1 ≤ (1-η)*n →
      ∀ f : Paper.V n → ℝ, Paper.norm2 (Paper.errorOp d f) ≤
        C * ((log ((n:ℝ)+1))^2/n) * Paper.norm2 f := by
  obtain ⟨C,hC,N,h⟩ := operator_comparison hη hη'
  exact ⟨C,hC,N,fun n hn d hl hu f => (h n hn d hl hu f).1⟩

/-- The parity example at the end of Appendix A. -/
theorem odd_distances (n : ℕ) (hn : 0 < n) :
    ∃ B : Finset (Paper.V n), Paper.density B = 1/2 ∧
      ∀ d : ℕ, Odd d → Paper.pairs B d = ∅ := by
  obtain ⟨B,hB,h⟩ := odd_distance_failure hn
  exact ⟨B,hB,fun d hd => (paper_pairs B d).trans (h d hd)⟩

end Certified

end Sharp
end
end

/-! ## Sharp.BlockTargets -/

/-! # Certificate targets for the block bounds and CRT transfer -/

section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Proposition 2.2: tensor bound for the maximum over actual times.
The set D need only contain the edge differences of the chosen layout. -/
theorem proposition_2_2_power {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (hT : MeasurePreserving T μ μ)
    (A : Set X) (hA : MeasurableSet A)
    (b : Paper.GoodBlock) (φ : Paper.V b.n → ℕ) (D : Finset ℕ) (hD : D.Nonempty)
    (he : ∀ x y, Paper.distance x y = b.d → Nat.dist (φ x) (φ y) ∈ D) (k : ℕ) :
    2 ^ (1-b.p) * μ.real A ^ ((k:ℝ)*b.p) - b.ε ≤ Paper.peak μ T A D hD ^ k := by
  exact block_power hT hA b.toBlock φ D hD
    (fun x y e => he x y ((distH_eq x y).symm.trans e)) k

/-- Proposition 2.2: removal of the multiplicative loss in the limit. -/
theorem proposition_2_2_liminf {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (hT : MeasurePreserving T μ μ)
    (A : Set X) (hA : MeasurableSet A)
    (b : ℕ → Paper.GoodBlock) (s : ℝ) (hs : 0 < s)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (he : Tendsto (fun j => (b j).ε) atTop (𝓝 0))
    (φ : ∀ j, Paper.V (b j).n → ℕ) (D : ℕ → Finset ℕ) (hD : ∀ j, (D j).Nonempty)
    (hg : ∀ j x y, Paper.distance x y = (b j).d → Nat.dist (φ j x) (φ j y) ∈ D j) :
    μ.real A ^ s ≤ liminf (fun j => Paper.peak μ T A (D j) (hD j)) atTop := by
  exact block_liminf hT hA hs (fun j => (b j).toBlock) hp he φ D hD
    (fun j x y e => hg j x y ((distH_eq x y).symm.trans e))

/-- The observation in Section 2: arbitrary positive dilations work for recurrence. -/
theorem arbitrary_scales (b : ℕ → Paper.GoodBlock) (s : ℝ)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (hn : Tendsto (fun j => (b j).n) atTop atTop)
    (he : Tendsto (fun j => (b j).ε) atTop (𝓝 0))
    (m : ∀ j, Paper.Primes (b j).n) (H : ℕ → ℕ) (hH : ∀ j, 0 < H j) :
    Paper.nicely {r | ∃ j, ∃ w ∈ Paper.D (m j) (b j).d, r = H j * w} s := by
  exact nice_iff_image.mp (nice_arbitrary_scales (b := fun j => (b j).toBlock)
    hp hn he (fun j => (m j).toModuli) H hH)

/-- Section 2 and Remark B.2, including the exact support and cosine error. -/
theorem remark_B_2 (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) (m : Paper.Primes n) :
    (Paper.D m d).Nonempty ∧ (∀ r ∈ Paper.D m d, Paper.modulus m - r ∈ Paper.D m d) ∧
    ∃ φ : Paper.V n → ℕ, Function.Injective φ ∧ (∀ x, φ x < Paper.modulus m) ∧
      (∀ x i, φ x ≡ (x i).val [MOD m.q i]) ∧
      (∀ x y, Paper.distance x y = d → Nat.dist (φ x) (φ y) ∈ Paper.D m d) ∧
      ∀ x y i, let r : ℤ := (φ x:ℤ) - φ y
               let t : ℝ := ((m.q i:ℝ)-1)/(2*m.q i)
               (r ≡ 0 [ZMOD m.q i] ↔ x i = y i) ∧
               (r ≡ 0 [ZMOD m.q i] ∨ r ≡ 1 [ZMOD m.q i] ∨ r ≡ -1 [ZMOD m.q i]) ∧
               Real.cos (2*π*r*t) = (if x i = y i then 1 else -Real.cos (π/m.q i)) ∧
               |Real.cos (2*π*r*t) - (-1:ℝ)^((x i).val + (y i).val)| ≤
                 π^2/(2*(m.q i:ℝ)^2) := by
  let M := m.toModuli
  exact ⟨M.D_nonempty hd hdn,fun _ e => M.D_wrap e,M.φ,M.φ_inj,M.φ_lt,M.φ_mod,
    fun x y h => M.edge hd ((distH_eq x y).trans h),fun x y i =>
      ⟨M.diff_zero x y i, M.diff_res x y i, M.coord_formula x y i, M.coord_error x y i⟩⟩

end Certified

end Sharp
end
end

/-! ## Sharp.FourierTargets -/

/-! # Certificate targets for the local polynomial and separated product -/

section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Lemma 3.1. The coefficient and degree assertions are expressed by actual integrals. -/
theorem lemma_3_1 (n d : ℕ) (m : Paper.Primes n) (s : ℝ) (hs : 2 < s)
    (h : Paper.W m < (d:ℝ)/(1+(1-2/s))) :
    ∃ L ≥ Paper.modulus m, ∃ a : ℤ → ℝ, Paper.regular L a ∧ Continuous (Paper.polynomial L a) ∧
      (∀ x, Paper.polynomial L a (-x) = Paper.polynomial L a x) ∧
      Paper.coeff (Paper.polynomial L a) 0 = 1 ∧
      (∀ r ∈ Paper.D m d, Paper.coeff (Paper.polynomial L a) r = -((1-2/s:ℝ):ℂ)) ∧
      ∀ k : ℤ, L < k.natAbs → Paper.coeff (Paper.polynomial L a) k = 0 := by
  obtain ⟨L,hl,a,ha,hc,he,hz,hr,hd⟩ := m.toModuli.local_polynomial (d := d) hs h
  exact ⟨L,hl,a,⟨ha.even,ha.init,ha.pos⟩,hc,he,hz,hr,hd⟩

/-- Lemma 3.2: the full sequence converges, including exact coefficients everywhere. -/
theorem lemma_3_2 (L H : ℕ → ℕ) (a : ℕ → ℤ → ℝ)
    (ha : ∀ j, Paper.regular (L j) (a j))
    (hs : ∀ m, 3 * (∑ j ∈ range m, L j * H j) < H m) :
    ∃ (σ : ℕ → ProbabilityMeasure Paper.Circle) (ν : ProbabilityMeasure Paper.Circle),
      (∀ m, (σ m).toMeasure = Paper.stage L H a m) ∧ Tendsto σ atTop (𝓝 ν) ∧
      ν.toMeasure.map (fun x => -x) = ν.toMeasure ∧
      (∀ k e f, Paper.expansion L H k e → Paper.expansion L H k f → e = f) ∧
      (∀ e : ℕ → ℤ, (∀ j, (e j).natAbs ≤ L j) → ∀ m, (∀ j, m ≤ j → e j = 0) →
        Paper.fourierCoeff ν (∑ j ∈ range m, e j * (H j : ℤ)) =
        ∏ j ∈ range m, Paper.coeff (Paper.polynomial (L j) (a j)) (e j)) ∧
      (∀ k, (¬ ∃ e, Paper.expansion L H k e) → Paper.fourierCoeff ν k = 0) ∧
      ∀ j (k : ℤ), k.natAbs ≤ L j →
        Paper.fourierCoeff ν (H j * k) = Paper.coeff (Paper.polynomial (L j) (a j)) k := by
  have h : ∀ j, Factor (L j) (a j) := fun j => ⟨(ha j).1,(ha j).2.1,(ha j).2.2⟩
  obtain ⟨ν,hν,hsy,hf,he⟩ := riesz_product h (H := H) hs
  refine ⟨rieszStage h hs,ν,fun _ => rfl,hν,hsy,hf.unique,?_,hf.absent,?_⟩
  · intro e hb m hm
    refine (hf.represented e hb m hm).trans ?_
    apply Finset.prod_congr rfl
    intro j _
    exact ((h j).fourier (e j) |>.trans (ite_eq_left (in_band.mpr (hb j)))).symm
  · intro j k hk
    exact (he j k (in_band.mpr hk)).trans
      (((h j).fourier k).trans (ite_eq_left (in_band.mpr hk))).symm

end Certified

end Sharp
end
end

/-! ## Sharp.GaussianTargets -/

/-! # The Gaussian tail obstruction over the integers and arbitrary countable groups -/

section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Proposition 4.1 on the integer shift. One system works for all exponents and thresholds. -/
theorem proposition_4_1 (E : Set ℕ) (hE : E.Nonempty)
    (c : ℤ → ℝ) (he : ∀ g, c (-g) = c g) (hp : Paper.positiveDefinite c) (hc : c 0 = 1)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (h : ∀ r ∈ E, c r = -a) :
    (∃ (ν : ProbabilityMeasure (ℤ → ℝ)) (T : (ℤ → ℝ) ≃ᵐ (ℤ → ℝ)) (A : ℝ → Set (ℤ → ℝ)),
       MeasurePreserving T ν.toMeasure ν.toMeasure ∧ (∀ u, MeasurableSet (A u)) ∧
       (∀ u ≥ 1, exp (-3/2)/√(2*π) * u⁻¹ * exp (-u^2/2) ≤ ν.toMeasure.real (A u) ∧
         sSup ((fun r => ν.toMeasure.real (A u ∩ (T : _ → _)^[r] ⁻¹' A u)) '' E) ≤
           exp (-(2/(1-a))*u^2/2)) ∧
       ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) →
         Tendsto (fun u => sSup ((fun r => ν.toMeasure.real (A u ∩ (T : _ → _)^[r] ⁻¹' A u) /
           ν.toMeasure.real (A u)^t) '' E)) atTop (𝓝 0)) ∧
    ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) → ¬ Paper.nicely E t := by
  obtain ⟨⟨ν,T,A,hT,hA,hu,ht⟩,hn⟩ :=
    gaussian_obstruction hE (c := c) ⟨hc,he,hp⟩ h ha ha'
  refine ⟨⟨ν,T,A,hT,hA,fun u h1 => ⟨(hu u h1).1,?_⟩,ht⟩,
    fun t ht ht' e => hn t ht ht' (nice_iff_image.mpr e)⟩
  apply csSup_le (hE.image _)
  rintro _ ⟨r,hr,rfl⟩
  exact (hu u h1).2 r hr

/-- The group version of Proposition 4.1 in Remark B.3; commutativity is not required. -/
theorem proposition_4_1_groups (G : Type) [AddGroup G] [Countable G]
    (E : Set G) (hE : E.Nonempty) (c : G → ℝ)
    (he : ∀ g, c (-g) = c g) (hp : Paper.positiveDefinite c) (hc : c 0 = 1)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (h : ∀ r ∈ E, c r = -a) :
    ∃ (ν : ProbabilityMeasure (G → ℝ)) (T : G → (G → ℝ) → (G → ℝ)) (A : ℝ → Set (G → ℝ)),
      Paper.acts ν.toMeasure T ∧ (∀ u, MeasurableSet (A u)) ∧
      (∀ u ≥ 1, exp (-3/2)/√(2*π) * u⁻¹ * exp (-u^2/2) ≤ ν.toMeasure.real (A u) ∧
        sSup ((fun r => ν.toMeasure.real (A u ∩ T r ⁻¹' A u)) '' E) ≤ exp (-(2/(1-a))*u^2/2)) ∧
      ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) →
        Tendsto (fun u => sSup ((fun r => ν.toMeasure.real (A u ∩ T r ⁻¹' A u) /
          ν.toMeasure.real (A u)^t) '' E)) atTop (𝓝 0) := by
  obtain ⟨ν,T,A,hA,hu,ht⟩ := (gaussian_group hE (c := c) ⟨hc,he,hp⟩ h ha ha').1
  refine ⟨ν,T.T,A,action_acts T,hA,fun u h1 => ⟨(hu u h1).1,?_⟩,ht⟩
  apply csSup_le (hE.image _)
  rintro _ ⟨r,hr,rfl⟩
  exact (hu u h1).2 r hr

end Certified

end Sharp
end
end

/-! ## Sharp.UnitNorm -/

/-! # The unit-norm formulation of the optimality bound -/

section

noncomputable section
open MeasureTheory

namespace Sharp

theorem integral_norm_square_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) (h : eLpNorm f 2 μ = 1) :
    (∫ x, ‖f x‖^2 ∂μ) = 1 := by
  have hp : 0 ≤ (∫ x, ‖f x‖^2 ∂μ) := integral_nonneg (fun x => sq_nonneg _)
  have he := congrArg ENNReal.toReal h
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _)) _),ENNReal.toReal_one] at he
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at he
  rw [← Real.sqrt_eq_rpow] at he
  exact (Real.sq_sqrt hp).symm.trans (by rw [he,one_pow])

end Sharp
end
end

/-! ## Sharp.BooleanTargets -/

/-! # Certificate targets for Appendix B -/

section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Theorem B.1: exact exponent and bounded real witness on the direct sum. -/
theorem theorem_B_1 (s : ℝ) (hs : 2 < s) :
    ∃ R : Set Paper.G₂, Paper.sharp₂ R s := by
  obtain ⟨R,hR,h⟩ := boolean_main hs
  exact ⟨R,paper_sharp₂ hR h⟩

/-- The measurable character model is exhaustive, with unique coordinates. -/
theorem boolean_characters (u : Paper.G₂ → ℂ) (hu : u 0 = 1)
    (h : ∀ g h, u (g+h) = u g * u h) :
    ∃! ω : Paper.Dual₂, u = fun g => (Paper.char₂ g ω : ℂ) := by
  exact char_representation ⟨hu,h⟩

/-- Remark B.3, upper bound for arbitrary probability measures. -/
theorem remark_B_3_atom (s : ℝ) (hs : 2 < s) (R : Set Paper.G₂) (hR : Paper.nice₂ R s)
    (σ : Measure Paper.Dual₂) [IsProbabilityMeasure σ]
    (hz : ∀ g ∈ R, (∫ ω, Paper.char₂ g ω ∂σ) = 0) :
    σ.real {0} ≤ (s-2)/(2*(s-1)) := by
  exact boolean_atom_optimal hs (paper_group_iff.mp hR) σ hz

/-- Remark B.3, the universal normalized-observable bound (even for complex observables). -/
theorem remark_B_3_mean (s : ℝ) (hs : 2 < s) (R : Set Paper.G₂) (hR : Paper.nice₂ R s)
    {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Paper.G₂ → X → X) (hT : Paper.acts μ T)
    (f : X → ℂ) (hf : MemLp f 2 μ) (h1 : eLpNorm f 2 μ = 1)
    (hz : ∀ g ∈ R, (∫ x, f (T g x) * conj (f x) ∂μ) = 0) :
    ‖∫ x, f x ∂μ‖ ≤ √((s-2)/(2*(s-1))) := by
  exact observable_optimal hs (paper_group_iff.mp hR) (makeAction hT) hf
    (integral_norm_square_one hf h1) hz

/-- The same bound for real functions. -/
theorem remark_B_3_real (s : ℝ) (hs : 2 < s) (R : Set Paper.G₂) (hR : Paper.nice₂ R s)
    {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Paper.G₂ → X → X) (hT : Paper.acts μ T)
    (f : X → ℝ) (hf : MemLp f 2 μ) (h1 : (∫ x, f x^2 ∂μ) = 1)
    (hz : ∀ g ∈ R, (∫ x, f (T g x) * f x ∂μ) = 0) :
    |∫ x, f x ∂μ| ≤ √((s-2)/(2*(s-1))) := by
  exact real_observable_optimal hs (paper_group_iff.mp hR) (makeAction hT) hf h1 hz

/-- Simultaneous Boolean version, also recording optimal atom attainment and the
Gaussian ratio limit on the very same sets. -/
theorem nested_boolean :
    ∃ R : ℝ → Set Paper.G₂, (∀ s, 2 < s →
      Paper.sharp₂ (R s) s ∧
      (∃ σ : Measure Paper.Dual₂, IsProbabilityMeasure σ ∧
        (∀ r ∈ R s, (∫ ω, Paper.char₂ r ω ∂σ) = 0) ∧ σ.real {0} = (s-2)/(2*(s-1))) ∧
      (∃ (ν : ProbabilityMeasure (Paper.G₂ → ℝ)) (T : Paper.G₂ → (Paper.G₂ → ℝ) →
          (Paper.G₂ → ℝ)) (A : ℝ → Set (Paper.G₂ → ℝ)),
        Paper.acts ν.toMeasure T ∧ (∀ u, MeasurableSet (A u)) ∧
        (∀ u ≥ 1, exp (-3/2)/√(2*π) * u⁻¹ * exp (-u^2/2) ≤ ν.toMeasure.real (A u) ∧
          ∀ r ∈ R s, ν.toMeasure.real (A u ∩ T r ⁻¹' A u) ≤ exp (-s*u^2/2)) ∧
        ∀ t : ℝ, 0 < t → t < s →
          Tendsto (fun u => sSup ((fun r => ν.toMeasure.real (A u ∩ T r ⁻¹' A u) /
            ν.toMeasure.real (A u)^t) '' R s)) atTop (𝓝 0))) ∧
      ∀ s t, 2 < t → t < s → R s ⊂ R t := by
  refine ⟨boolFamily,?_,fun _ _ ht h => boolean_strict ht h⟩
  intro s hs
  obtain ⟨_,ν,_,hj,_,hu,ht⟩ := boolean_gaussian hs
  exact ⟨paper_sharp₂ (bool_zero _) (boolean_extremal hs),boolean_atom_attained hs,
    ν,shift,exceed,action_acts hj.system,measurable_exceed,hu,fun t ht' => ht t ht'.le⟩

end Certified

end Sharp
end
end

/-! ## Sharp.Questions -/

/-! # Section 5: statements of two questions (not assumed) -/

section

noncomputable section
open Finset MeasureTheory

namespace Sharp

namespace Paper

/-- All nonempty finite sums of distinctly indexed terms. -/
def FS {r : ℕ} (x : Fin r → ℕ) : Finset ℕ :=
  (univ.filter fun F : Finset (Fin r) => F.Nonempty).image fun F => ∑ i ∈ F, x i

def IP₀ (B : Set ℕ) : Prop :=
  ∀ r : ℕ, ∃ x : Fin r → ℕ, (∀ i, 0 < x i) ∧ ∀ u ∈ FS x, u ∈ B

def increasingIP₀ (B : Set ℕ) : Prop :=
  ∀ r : ℕ, ∃ x : Fin r → ℕ, (∀ i, 0 < x i) ∧ StrictMono x ∧ ∀ u ∈ FS x, u ∈ B

def polyImage (p : Polynomial ℤ) (B : Set ℕ) : Set ℕ :=
  {k | ∃ n ∈ B, p.eval (n:ℤ) ≠ 0 ∧ k = (p.eval (n:ℤ)).natAbs}

def recurrent (R : Set ℕ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    ∀ A : Set X, MeasurableSet A → 0 < μ A →
      ∃ r ∈ R, 0 < μ (A ∩ (T : X → X)^[r] '' A)

def integerIterate {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℤ) : X → X :=
  if k < 0 then (T.symm : X → X)^[k.natAbs] else (T : X → X)^[k.natAbs]

def question52 (p : Polynomial ℤ) : Prop :=
  ∀ B : Set ℕ, IP₀ B → recurrent (polyImage p B)

def zelada14 (p : Polynomial ℤ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    ∀ A : Set X, MeasurableSet A → 0 < μ A →
      ∃ c : ℝ, 0 < c ∧ ∀ B : Set ℕ, increasingIP₀ B →
        ∃ n ∈ B, c < μ.real (A ∩ integerIterate T (p.eval (n:ℤ)) ⁻¹' A)

end Paper

end Sharp
end
end

/-! ## Sharp.IPSums -/

/-! # Blocking arbitrary positive generators into a strictly increasing list -/

section

noncomputable section
open Finset

namespace Sharp

namespace Paper
variable {r n : ℕ}

theorem mem_FS {x : Fin r → ℕ} {u : ℕ} :
    u ∈ FS x ↔ ∃ F : Finset (Fin r), F.Nonempty ∧ (∑ i ∈ F, x i) = u := by
  simp [FS]

/-- Forming sums on disjoint nonempty index sets does not introduce any new finite sums. -/
theorem FS_blocks (x : Fin n → ℕ) (J : Fin r → Finset (Fin n))
    (hne : ∀ i, (J i).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j)) :
    FS (fun i => ∑ j ∈ J i, x j) ⊆ FS x := by
  intro u hu
  obtain ⟨F,hF,rfl⟩ := mem_FS.mp hu
  refine mem_FS.mpr ⟨F.biUnion J,?_,sum_biUnion (fun i _ j _ hij => hd i j hij)⟩
  obtain ⟨i,hi⟩ := hF
  obtain ⟨j,hj⟩ := hne i
  exact ⟨j,mem_biUnion.mpr ⟨i,hi,hj⟩⟩

theorem FS_sorted (x : Fin n → ℕ) : FS (x ∘ Tuple.sort x) ⊆ FS x := by
  intro u hu
  obtain ⟨F,hF,rfl⟩ := mem_FS.mp hu
  exact mem_FS.mpr ⟨F.image (Tuple.sort x),hF.image _,
    sum_image (Tuple.sort x).injective.injOn⟩

theorem IP₀.block {B : Set ℕ} (h : IP₀ B) (N r : ℕ) :
    ∃ y : Fin r → ℕ, (∀ i, N < y i) ∧ StrictMono y ∧ ∀ u ∈ FS y, u ∈ B := by
  let T := N + r + 2
  obtain ⟨v,hv,hB⟩ := h (r*T)
  let x := v ∘ Tuple.sort v
  have hx : Monotone x := Tuple.monotone_sort v
  have xp (i) : 0 < x i := hv _
  let f (i : Fin r) (j : Fin T) := finProdFinEquiv (i,j)
  have hf (i) : Function.Injective (f i) :=
    fun _ _ e => (Prod.mk.inj (finProdFinEquiv.injective e)).2
  let cutoff (i : Fin r) : Fin T := ⟨N+1+i.val,by unfold T; omega⟩
  let J (i) := (Finset.Iio (cutoff i)).image (f i)
  let y (i) := ∑ j ∈ J i, x j
  have lower (i) : N < y i := by
    have ha : #(J i) = N + 1 + i.val := by
      unfold J
      rw [card_image_of_injective _ (hf i),Fin.card_Iio]
    have hb : #(J i) ≤ y i := by
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
        (sum_le_sum (s := J i) (f := fun _ => 1) (g := x) fun j _ => xp j)
    omega
  refine ⟨y, lower, ?_, ?_⟩
  · intro i j hij
    have hcut : cutoff i < cutoff j := by
      change N+1+i.val < N+1+j.val
      exact Nat.add_lt_add_left hij _
    have hsub : insert (cutoff i) (Iio (cutoff i)) ⊆ Iio (cutoff j) :=
      insert_subset (mem_Iio.mpr hcut) (fun _ hk => mem_Iio.mpr ((mem_Iio.mp hk).trans hcut))
    have ha : ∀ k, x (f i k) ≤ x (f j k) := fun k => hx (show
        k.val + T*i.val ≤ k.val + T*j.val from
          Nat.add_le_add_left (Nat.mul_le_mul_left T hij.le) k.val)
    unfold y J
    rw [sum_image (hf i).injOn,sum_image (hf j).injOn]
    refine (sum_le_sum (s := Iio (cutoff i)) (fun k _ => ha k)).trans_lt ?_
    apply lt_of_lt_of_le _ (sum_le_sum_of_subset (f := fun k => x (f j k)) hsub)
    rw [sum_insert (by simp)]
    exact Nat.lt_add_of_pos_left (xp _)
  · have hne (i) : (J i).Nonempty := by
      by_contra! he
      have h' := lower i
      simp [y,he] at h'
    have hdis (i j) (hij : i ≠ j) : Disjoint (J i) (J j) := by
      apply Finset.disjoint_left.mpr
      intro k hi hj
      obtain ⟨a,_,ea⟩ := mem_image.mp hi
      obtain ⟨b,_,eb⟩ := mem_image.mp hj
      exact hij (Prod.mk.inj (finProdFinEquiv.injective (ea.trans eb.symm))).1
    exact fun u hu => hB u (FS_sorted v (FS_blocks x J hne hdis hu))

theorem IP₀.tail {B : Set ℕ} (h : IP₀ B) (N : ℕ) :
    increasingIP₀ {u | u ∈ B ∧ N < u} := by
  intro r
  obtain ⟨y,hy,hm,hB⟩ := h.block N r
  refine ⟨y,fun i => (Nat.zero_le _).trans_lt (hy i),hm,fun u hu => ⟨hB u hu,?_⟩⟩
  obtain ⟨F,⟨i,hi⟩,rfl⟩ := mem_FS.mp hu
  exact (hy i).trans_le (single_le_sum (fun _ _ => Nat.zero_le _) hi)

theorem ip₀_iff_strict {B : Set ℕ} : IP₀ B ↔ increasingIP₀ B := by
  constructor
  · intro h r
    exact h.block 0 r
  · intro h r
    obtain ⟨x,hx,_,hb⟩ := h r
    exact ⟨x,hx,hb⟩

/-- Dualizing the ranks: meeting all IP₀ sets is equivalent to hitting
every finite-sums set of some fixed length. -/
theorem ip₀_dual (R : Set ℕ) :
    (∀ B : Set ℕ, IP₀ B → ∃ u ∈ B, u ∈ R) ↔
      ∃ r : ℕ, ∀ x : Fin r → ℕ, (∀ i, 0 < x i) → ∃ u ∈ FS x, u ∈ R := by
  constructor
  · intro h
    by_contra! he
    have hc : IP₀ Rᶜ := fun r => by
      obtain ⟨x,hx,hc⟩ := he r
      exact ⟨x,hx,hc⟩
    obtain ⟨u,hu,hR⟩ := h _ hc
    exact hu hR
  · rintro ⟨r,hr⟩ B hB
    obtain ⟨x,hx,hh⟩ := hB r
    obtain ⟨u,hu,hR⟩ := hr x hx
    exact ⟨u,hh u hu,hR⟩

end Paper

end Sharp
end
end

/-! ## Sharp.IPTrimming -/

/-! # Uniformity by removing a summable set of bad endpoints -/

section

noncomputable section
open MeasureTheory Finset

namespace Sharp

open scoped ENNReal

namespace Paper

theorem FS_card {r : ℕ} (x : Fin r → ℕ) : #(FS x) ≤ 2^r := by
  apply card_image_le.trans
  exact (card_filter_le _ _).trans (by simp)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- No invariance or polynomial hypothesis is required for the trimming argument.
The input is a return map for every subevent and every IP₀ set.
The constant in the conclusion depends on A but not on the IP₀ set. -/
theorem uniform_by_trimming (T : ℕ → X → X) (hT : ∀ n, Measurable (T n))
    {A : Set X} (hA : MeasurableSet A) (ha : 0 < μ A)
    (hr : ∀ D : Set X, D ⊆ A → MeasurableSet D → 0 < μ D →
      ∀ B : Set ℕ, IP₀ B → ∃ n ∈ B, 0 < μ (D ∩ T n ⁻¹' D)) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : Set ℕ, increasingIP₀ B →
      ∃ n ∈ B, c < μ.real (A ∩ T n ⁻¹' A) := by
  by_contra! hbad
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable ha.ne'
    (fun n : ℕ => (2:ℝ≥0∞)^n) (fun _ => by finiteness)
  let E (n : ℕ) := A ∩ T n ⁻¹' A
  have small (r : ℕ) : ∃ x : Fin r → ℕ, (∀ i, 0 < x i) ∧
      ∀ n ∈ FS x, μ (E n) ≤ (δ r : ℝ≥0∞) := by
    obtain ⟨B,hB,hc⟩ := hbad (↑(δ r)) (by exact_mod_cast hδ r)
    obtain ⟨x,hx,_,hh⟩ := hB r
    refine ⟨x,hx,fun n hn => ?_⟩
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
    rw [ENNReal.coe_toReal]
    exact hc n (hh _ hn)
  choose x hx hh using small
  let U (r) := ⋃ n ∈ FS (x r), E n
  have hm : MeasurableSet (⋃ r, U r) := MeasurableSet.iUnion fun r =>
    (FS (x r)).finite_toSet.measurableSet_biUnion (fun n _ => hA.inter (hT n hA))
  have hcost (r) : μ (U r) ≤ 2^r * δ r := by
    refine (measure_biUnion_finset_le (FS (x r)) E).trans
      ((sum_le_sum (hh r)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast FS_card (x r)) _
  have hlt : μ (⋃ r, U r) < μ A :=
    (measure_iUnion_le U).trans_lt ((ENNReal.tsum_le_tsum hcost).trans_lt hsum)
  let B : Set ℕ := ⋃ r, (↑(FS (x r)) : Set ℕ)
  have hb : IP₀ B := fun r => ⟨x r,hx r,fun n hn => Set.mem_iUnion.mpr ⟨r,hn⟩⟩
  have hp : 0 < μ (A \ ⋃ r, U r) :=
    (tsub_pos_of_lt hlt).trans_le le_measure_sdiff
  obtain ⟨n,hn,hpos⟩ := hr _ Set.sdiff_subset (hA.diff hm) hp B hb
  obtain ⟨r,hn'⟩ := Set.mem_iUnion.mp hn
  obtain ⟨z,hz,hz'⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact hz.2 (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion₂.mpr ⟨n,hn',hz.1,hz'.1⟩⟩)

end Paper

end Sharp
end
end

/-! ## Sharp.SignedTimes -/

/-! # Removing signs and polynomial zeros -/

section

noncomputable section
open MeasureTheory

namespace Sharp

namespace Paper

theorem eval_eventually_nonzero {p : Polynomial ℤ} (hp : p ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N < n → p.eval (n:ℤ) ≠ 0 := by
  obtain ⟨z,hz⟩ := (Polynomial.finite_setOfPred_isRoot hp).bddAbove
  refine ⟨z.natAbs,?_⟩
  intro n hn he
  have : (n:ℤ) ≤ z := hz (show p.IsRoot n from he)
  omega

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem signed_corr {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (k : ℤ) :
    μ.real (A ∩ integerIterate T k ⁻¹' A) =
      μ.real (A ∩ (T : X → X)^[k.natAbs] '' A) := by
  unfold integerIterate
  split
  · have h₁ : Function.LeftInverse T.symm T := T.symm_apply_apply
    have h₂ : Function.LeftInverse T T.symm := T.apply_symm_apply
    have he : (T.symm : X → X)^[k.natAbs] ⁻¹' A = (T : X → X)^[k.natAbs] '' A := by
      ext x
      constructor
      · exact fun hx => ⟨_,hx,h₂.iterate _ _⟩
      · rintro ⟨y,hy,rfl⟩
        simpa only [Set.mem_preimage,h₁.iterate _ y] using hy
    rw [he]
  · exact forward_corr T hT hA _

end Paper

end Sharp
end
end

/-! ## Sharp.QuestionTargets -/

/-! # Auxiliary equivalences stated in Section 5 -/

section

noncomputable section
open Finset MeasureTheory Filter Topology Real

namespace Sharp

open scoped Filter ComplexConjugate ENNReal

namespace Certified

/-- Section 5, the two conventions for finite-sums generators. -/
theorem generators (B : Set ℕ) : Paper.IP₀ B ↔ Paper.increasingIP₀ B := by
  exact Paper.ip₀_iff_strict

/-- The finite-rank characterization of the dual class in Section 5. -/
theorem dual_IP (R : Set ℕ) :
    (∀ B : Set ℕ, Paper.IP₀ B → ∃ u ∈ B, u ∈ R) ↔
      ∃ r : ℕ, ∀ x : Fin r → ℕ, (∀ i, 0 < x i) → ∃ u ∈ Paper.FS x, u ∈ R := by
  exact Paper.ip₀_dual R

/-- The stated equivalence of Question 5.2 with Zelada's Question 1.4, polynomial by
polynomial. This does not assert that the equivalent statements are true. -/
theorem question_5_2_iff_zelada_1_4 (p : Polynomial ℤ) (hp : p ≠ 0) (_hp₀ : p.eval 0 = 0) :
    Paper.question52 p ↔ Paper.zelada14 p := by
  constructor
  · intro hr X _ _ μ _ T hT A hA ha
    refine Paper.uniform_by_trimming (fun n => Paper.integerIterate T (p.eval (n:ℤ)))
      ?_ hA ha ?_
    · intro n
      unfold Paper.integerIterate
      split
      · exact T.symm.measurable.iterate _
      · exact T.measurable.iterate _
    · intro D _ hD hd B hB
      obtain ⟨_,⟨n,hn,_,rfl⟩,he⟩ := hr B hB μ T hT D hD hd
      refine ⟨n,hn,?_⟩
      apply pos_iff_ne_zero.mpr
      intro e
      have h := (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr e
      rw [Paper.signed_corr hT hD] at h
      exact he.ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp h)
  · intro hz B hB X _ _ μ _ T hT A hA ha
    obtain ⟨N,hN⟩ := Paper.eval_eventually_nonzero hp
    obtain ⟨c,hc,h⟩ := hz μ T hT A hA ha
    obtain ⟨n,⟨hn,hbig⟩,he⟩ := h _ (hB.tail N)
    rw [Paper.signed_corr hT hA] at he
    refine ⟨_,⟨n,hn,hN n hbig,rfl⟩,pos_iff_ne_zero.mpr ?_⟩
    intro e
    exact (hc.trans he).ne' ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr e)

end Certified

end Sharp
end
end
