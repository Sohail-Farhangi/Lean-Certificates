module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Int.ModEq
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Self-contained manuscript vocabulary -/

@[expose] public section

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

/-! # Challenge statements only. The solution does not import this module. -/

namespace Submission

/-- Theorem 1.2, including the optimal symmetric measure and the exact threshold. -/
theorem theorem_1_2 (s : ℝ) (hs : 2 < s) : ∃ R : Set ℕ, Paper.sharp R s := by sorry

/-- Theorem 1.3: the upper bound requires no symmetry assumption. -/
theorem theorem_1_3 (s : ℝ) (hs : 2 < s) (R : Set ℕ) (hR : Paper.nicely R s)
    (σ : Measure Paper.Circle) [IsProbabilityMeasure σ]
    (hz : ∀ r ∈ R, Paper.fourierCoeff σ r = 0) : σ.real {0} ≤ (s-2)/(2*(s-1)) := by sorry

/-- Section 5: one strictly decreasing family for all real parameters simultaneously. -/
theorem nested_section_5 :
    ∃ R : ℝ → Set ℕ, (∀ s, 2 < s → Paper.sharp (R s) s) ∧
      ∀ s t, 2 < t → t < s → R s ⊂ R t := by sorry

/-- Corollary 4.2, for every set with an extremal spectral witness. -/
theorem corollary_4_2 (s : ℝ) (hs : 2 < s) (R : Set ℕ)
    (σ : Measure Paper.Circle) [IsProbabilityMeasure σ]
    (hz : ∀ r ∈ R, Paper.fourierCoeff σ r = 0) (ha : (s-2)/(2*(s-1)) ≤ σ.real {0}) :
    ∀ t : ℝ, t < s → ¬ Paper.nicely R t := by sorry

/-- Answer to Forrest's question. -/
theorem question_forrest (η : ℝ) (hη : 0 < η) :
    ∃ R : Set ℕ, 0 ∉ R ∧ Paper.nicely R (2+η) ∧ ¬ Paper.nicely R 2 ∧ ¬ Paper.vdc R := by sorry

/-- Answer to Mountakis's question; the law can be symmetric. -/
theorem question_mountakis (b : ℝ) (hb : b < 1/2) :
    ∃ R : Set ℕ, 0 ∉ R ∧ Paper.strongly R ∧ ∃ σ : ProbabilityMeasure Paper.Circle,
      σ.toMeasure.map (fun x => -x) = σ.toMeasure ∧
      (∀ r ∈ R, Paper.fourierCoeff σ r = 0) ∧ b < σ.toMeasure.real {0} := by sorry

/-- Theorem 2.1: ordered Hamming pairs and the uniform logarithmic error. -/
theorem theorem_2_1 (γ : ℝ) (hg : 0 < γ) (hg' : γ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      Tendsto (fun n : ℕ => C * ((log ((n:ℝ)+1))^2 / n)) atTop (𝓝 0) ∧
      ∀ n ≥ N, ∀ d : ℕ, (d:ℝ) = (1-γ)*n → Even d →
        ∀ B : Finset (Paper.V n),
          2 * (Paper.density B / 2) ^ (1/γ) - C * ((log ((n:ℝ)+1))^2 / n) ≤
            Paper.probability B d := by sorry

/-- Lemma A.1, including t=1 and p=1. -/
theorem lemma_A_1 (p t : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (((1+t)^p+(1-t)^p)/2)^(2/p) ≤ 1-(1-p)*t^2 := by sorry

/-- Lemma A.2 for arbitrary nonnegative functions and signed noise. -/
theorem lemma_A_2 (n : ℕ) (ρ : ℝ) (hr : |ρ| < 1)
    (f g : Paper.V n → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    Paper.normP (1-|ρ|) f * Paper.normP (1-|ρ|) g ≤ Paper.bracket f (Paper.noise ρ g) := by sorry

/-- The set version in Lemma A.2. -/
theorem lemma_A_2_sets (n : ℕ) (ρ : ℝ) (hr : |ρ| < 1) (B : Finset (Paper.V n)) :
    Paper.density B ^ (2/(1-|ρ|)) ≤ Paper.bracket (fun x => if x ∈ B then 1 else 0)
      (Paper.noise ρ (fun x => if x ∈ B then 1 else 0)) := by sorry

/-- Lemma A.3: low degree, reflection and middle degree, without asymptotic notation. -/
theorem lemma_A_3 (n d k : ℕ) (hd : 0 < d) (hdn : d < n) (hk : k ≤ n) :
    |Paper.eigen n d k - (1 - 2*(d:ℝ)/n)^k| ≤ (k:ℝ)*(k-1:ℕ)/n ∧
    Paper.eigen n d (n-k) = (-1)^d * Paper.eigen n d k ∧
    |Paper.eigen n d k| ≤ ((n:ℝ)+1)*(((d:ℝ)/n)^2 + (1-d/(n:ℝ))^2)^min k (n-k) := by sorry

/-- Lemma A.4, the operator norm bound in its homogeneous all-vectors form. -/
theorem lemma_A_4 (η : ℝ) (hη : 0 < η) (hη' : η < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, η*n ≤ d → (d:ℝ)+1 ≤ (1-η)*n →
      ∀ f : Paper.V n → ℝ, Paper.norm2 (Paper.errorOp d f) ≤
        C * ((log ((n:ℝ)+1))^2/n) * Paper.norm2 f := by sorry

/-- The parity example at the end of Appendix A. -/
theorem odd_distances (n : ℕ) (hn : 0 < n) :
    ∃ B : Finset (Paper.V n), Paper.density B = 1/2 ∧
      ∀ d : ℕ, Odd d → Paper.pairs B d = ∅ := by sorry

/-- Proposition 2.2: tensor bound for the maximum over actual times.
The set D need only contain the edge differences of the chosen layout. -/
theorem proposition_2_2_power {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (hT : MeasurePreserving T μ μ)
    (A : Set X) (hA : MeasurableSet A)
    (b : Paper.GoodBlock) (φ : Paper.V b.n → ℕ) (D : Finset ℕ) (hD : D.Nonempty)
    (he : ∀ x y, Paper.distance x y = b.d → Nat.dist (φ x) (φ y) ∈ D) (k : ℕ) :
    2 ^ (1-b.p) * μ.real A ^ ((k:ℝ)*b.p) - b.ε ≤ Paper.peak μ T A D hD ^ k := by sorry

/-- Proposition 2.2: removal of the multiplicative loss in the limit. -/
theorem proposition_2_2_liminf {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (hT : MeasurePreserving T μ μ)
    (A : Set X) (hA : MeasurableSet A)
    (b : ℕ → Paper.GoodBlock) (s : ℝ) (hs : 0 < s)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (he : Tendsto (fun j => (b j).ε) atTop (𝓝 0))
    (φ : ∀ j, Paper.V (b j).n → ℕ) (D : ℕ → Finset ℕ) (hD : ∀ j, (D j).Nonempty)
    (hg : ∀ j x y, Paper.distance x y = (b j).d → Nat.dist (φ j x) (φ j y) ∈ D j) :
    μ.real A ^ s ≤ liminf (fun j => Paper.peak μ T A (D j) (hD j)) atTop := by sorry

/-- The observation in Section 2: arbitrary positive dilations work for recurrence. -/
theorem arbitrary_scales (b : ℕ → Paper.GoodBlock) (s : ℝ)
    (hp : Tendsto (fun j => (b j).p) atTop (𝓝 s))
    (hn : Tendsto (fun j => (b j).n) atTop atTop)
    (he : Tendsto (fun j => (b j).ε) atTop (𝓝 0))
    (m : ∀ j, Paper.Primes (b j).n) (H : ℕ → ℕ) (hH : ∀ j, 0 < H j) :
    Paper.nicely {r | ∃ j, ∃ w ∈ Paper.D (m j) (b j).d, r = H j * w} s := by sorry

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
                 π^2/(2*(m.q i:ℝ)^2) := by sorry

/-- Lemma 3.1. The coefficient and degree assertions are expressed by actual integrals. -/
theorem lemma_3_1 (n d : ℕ) (m : Paper.Primes n) (s : ℝ) (hs : 2 < s)
    (h : Paper.W m < (d:ℝ)/(1+(1-2/s))) :
    ∃ L ≥ Paper.modulus m, ∃ a : ℤ → ℝ, Paper.regular L a ∧ Continuous (Paper.polynomial L a) ∧
      (∀ x, Paper.polynomial L a (-x) = Paper.polynomial L a x) ∧
      Paper.coeff (Paper.polynomial L a) 0 = 1 ∧
      (∀ r ∈ Paper.D m d, Paper.coeff (Paper.polynomial L a) r = -((1-2/s:ℝ):ℂ)) ∧
      ∀ k : ℤ, L < k.natAbs → Paper.coeff (Paper.polynomial L a) k = 0 := by sorry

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
        Paper.fourierCoeff ν (H j * k) = Paper.coeff (Paper.polynomial (L j) (a j)) k := by sorry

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
    ∀ t : ℝ, 2 ≤ t → t < 2/(1-a) → ¬ Paper.nicely E t := by sorry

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
          ν.toMeasure.real (A u)^t) '' E)) atTop (𝓝 0) := by sorry

/-- Theorem B.1: exact exponent and bounded real witness on the direct sum. -/
theorem theorem_B_1 (s : ℝ) (hs : 2 < s) :
    ∃ R : Set Paper.G₂, Paper.sharp₂ R s := by sorry

/-- The measurable character model is exhaustive, with unique coordinates. -/
theorem boolean_characters (u : Paper.G₂ → ℂ) (hu : u 0 = 1)
    (h : ∀ g h, u (g+h) = u g * u h) :
    ∃! ω : Paper.Dual₂, u = fun g => (Paper.char₂ g ω : ℂ) := by sorry

/-- Remark B.3, upper bound for arbitrary probability measures. -/
theorem remark_B_3_atom (s : ℝ) (hs : 2 < s) (R : Set Paper.G₂) (hR : Paper.nice₂ R s)
    (σ : Measure Paper.Dual₂) [IsProbabilityMeasure σ]
    (hz : ∀ g ∈ R, (∫ ω, Paper.char₂ g ω ∂σ) = 0) :
    σ.real {0} ≤ (s-2)/(2*(s-1)) := by sorry

/-- Remark B.3, the universal normalized-observable bound (even for complex observables). -/
theorem remark_B_3_mean (s : ℝ) (hs : 2 < s) (R : Set Paper.G₂) (hR : Paper.nice₂ R s)
    {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Paper.G₂ → X → X) (hT : Paper.acts μ T)
    (f : X → ℂ) (hf : MemLp f 2 μ) (h1 : eLpNorm f 2 μ = 1)
    (hz : ∀ g ∈ R, (∫ x, f (T g x) * conj (f x) ∂μ) = 0) :
    ‖∫ x, f x ∂μ‖ ≤ √((s-2)/(2*(s-1))) := by sorry

/-- The same bound for real functions. -/
theorem remark_B_3_real (s : ℝ) (hs : 2 < s) (R : Set Paper.G₂) (hR : Paper.nice₂ R s)
    {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Paper.G₂ → X → X) (hT : Paper.acts μ T)
    (f : X → ℝ) (hf : MemLp f 2 μ) (h1 : (∫ x, f x^2 ∂μ) = 1)
    (hz : ∀ g ∈ R, (∫ x, f (T g x) * f x ∂μ) = 0) :
    |∫ x, f x ∂μ| ≤ √((s-2)/(2*(s-1))) := by sorry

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
      ∀ s t, 2 < t → t < s → R s ⊂ R t := by sorry

/-- Section 5, the two conventions for finite-sums generators. -/
theorem generators (B : Set ℕ) : Paper.IP₀ B ↔ Paper.increasingIP₀ B := by sorry

/-- The finite-rank characterization of the dual class in Section 5. -/
theorem dual_IP (R : Set ℕ) :
    (∀ B : Set ℕ, Paper.IP₀ B → ∃ u ∈ B, u ∈ R) ↔
      ∃ r : ℕ, ∀ x : Fin r → ℕ, (∀ i, 0 < x i) → ∃ u ∈ Paper.FS x, u ∈ R := by sorry

/-- The stated equivalence of Question 5.2 with Zelada's Question 1.4, polynomial by
polynomial. This does not assert that the equivalent statements are true. -/
theorem question_5_2_iff_zelada_1_4 (p : Polynomial ℤ) (hp : p ≠ 0) (_hp₀ : p.eval 0 = 0) :
    Paper.question52 p ↔ Paper.zelada14 p := by sorry

end Submission

end Sharp
