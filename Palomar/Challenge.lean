module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Set.FiniteExhaustion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Order.Extension.Linear
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Curry
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Zorn
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Independent comparator statements only. This file is outside the proof build. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace Szemeredi
section
variable {S : Type*} [Monoid S]

def hull (B : Set S) : Set (S → Bool) :=
  {x | ∀ F : Finset S, (∀ a ∈ F, x a = true) → ∃ t, ∀ a ∈ F, a * t ∈ B}

def shift (B : Set S) (s : S) (x : hull B) : hull B :=
  ⟨fun t => x.val (t * s), by
    classical
    intro F hf
    obtain ⟨u,hu⟩ := x.property (F.image (· * s)) (by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      exact hf a ha)
    refine ⟨s * u, fun a ha => ?_⟩
    rw [← mul_assoc]
    exact hu _ (Finset.mem_image_of_mem _ ha)⟩

def hit (B : Set S) : Set (hull B) := {x | x.val 1 = true}

def Invariant {B : Set S} (μ : ProbabilityMeasure (hull B)) : Prop :=
  ∀ s, MeasurePreserving (shift B s) (μ : Measure (hull B)) μ

def densityValues (B : Set S) : Set ℝ :=
  {d | ∃ μ : ProbabilityMeasure (hull B), Invariant μ ∧ (μ : Measure (hull B)).real (hit B) = d}

def dmp (B : Set S) : ℝ := sSup (densityValues B)

def JointlyErgodic {B : Set S} (μ : ProbabilityMeasure (hull B)) : Prop :=
  ∀ A : Set (hull B), MeasurableSet A →
    (∀ s, (shift B s) ⁻¹' A =ᵐ[(μ : Measure (hull B))] A) →
    (μ : Measure (hull B)) A = 0 ∨ (μ : Measure (hull B)) Aᶜ = 0

def RightThick (B : Set S) : Prop :=
  ∀ F : Finset S, ∃ t, ∀ a ∈ F, a*t ∈ B

end

namespace Amenable
variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S]

def tr (a : S) (f : S →ᵇ ℝ) : S →ᵇ ℝ :=
  f.compContinuous ⟨fun t => a * t, continuous_of_discreteTopology⟩

structure Mean (S : Type*) [TopologicalSpace S] where
  M : (S →ᵇ ℝ) →ₗ[ℝ] ℝ
  normed : M 1 = 1
  mono : ∀ f g, (∀ x, f x ≤ g x) → M f ≤ M g

structure LeftMean (S : Type*) [Monoid S] [TopologicalSpace S] [DiscreteTopology S]
    extends Mean S where
  left : ∀ a f, M (tr a f) = M f

def ind (B : Set S) : S →ᵇ ℝ := by
  classical
  exact BoundedContinuousFunction.mkOfDiscrete (B.indicator 1) 1 (by
    intro x y
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx,hy])

def upperBanach (B : Set S) : ℝ :=
  sSup (Set.range fun m : LeftMean S => m.M (ind B))

end Amenable

namespace Envelope
variable {G : Type*} [Group G]

def exactOrbit (D : Set G) : Set (G → Bool) :=
  {x | ∀ F : Finset G, ∃ t : G, ∀ a ∈ F, x a = D.boolIndicator (a * t)}

def npValues (D : Set G) : Set ℝ :=
  {r | ∃ ν : ProbabilityMeasure (hull D), Invariant ν ∧
    (∀ᵐ x ∂(ν : Measure (hull D)), x.val ∈ exactOrbit D) ∧ (ν : Measure (hull D)).real (hit D) = r}

def dnp (D : Set G) : ℝ := sSup (insert 0 (npValues D))

end Envelope

def RightReversible (H : Type*) [Monoid H] : Prop :=
  ∀ a b : H, ∃ x y : H, a * x = b * y

abbrev Gamma := FreeGroup ℕ

abbrev ShiftSpace (k : ℕ) := (Fin k → Gamma) → Bool

def symShift {k : ℕ} (g : Fin k → Gamma) (x : ShiftSpace k) : ShiftSpace k :=
  fun t => x (t * g)

def prefixMap {G : Type*} [Monoid G] {k : ℕ} (j : Fin (k + 1)) (g : G) : Fin k → G :=
  fun i => if i.val < j.val then g else 1

def mainEvent (k : ℕ) : Set (ShiftSpace k) := {x | x 1 = true}

def cornerEvent (k : ℕ) (g : Gamma) : Set (ShiftSpace k) :=
  {x | ∀ j : Fin (k+1), x (prefixMap j g) = true}

def ShiftInvariant {k : ℕ} (μ : ProbabilityMeasure (ShiftSpace k)) : Prop :=
  ∀ a : Fin k → Gamma, MeasurePreserving (symShift a) (μ : Measure _) μ

attribute [local instance] Ultrafilter.mul

def IdempotentRecurrence (k : ℕ) : Prop :=
  ∀ μ : ProbabilityMeasure (ShiftSpace k), ShiftInvariant μ →
    0 < (μ : Measure _).real (mainEvent k) →
    ∀ p : Ultrafilter Gamma, p * p = p →
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun g => (μ : Measure _).real (cornerEvent k g)) p (𝓝 c)

def WordReturn (k : ℕ) (δ b : ℝ) : Prop :=
  ∀ μ : ProbabilityMeasure (ShiftSpace k), ShiftInvariant μ →
    δ ≤ (μ : Measure _).real (mainEvent k) →
    ∃ (n : ℕ) (l : List ℕ), l.Sublist (List.range n) ∧ l ≠ [] ∧
      b < (μ : Measure _).real (cornerEvent k (l.map FreeGroup.of).prod)

section
variable {G : Type*} [Monoid G]
def FP (l : List G) : Set G := {x | ∃ t : List G, t.Sublist l ∧ t ≠ [] ∧ t.prod = x}

def IPstar (r : ℕ) (D : Set G) : Prop :=
  ∀ l : List G, l.length = r → ∃ x ∈ FP l, x ∈ D

def Blocks (l h : List G) : Prop :=
  ∃ T : List (List G), T.flatten.Sublist l ∧ (∀ t ∈ T, t ≠ []) ∧ T.map List.prod = h

noncomputable def fullFP (l : List G) : Finset G := by
  classical
  exact (l.sublists.map List.prod).toFinset

end

structure PSystem (k : ℕ) (G : Type*) [Group G] (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  T : (Fin k → G) → X → X
  one : ∀ x, T 1 x = x
  mul : ∀ a b x, T (a * b) x = T a (T b x)
  mp : ∀ a, MeasurePreserving (T a) μ μ

attribute [instance] PSystem.prob

namespace PSystem
variable {k : ℕ} {G : Type*} [Group G] {X : Type*} [MeasurableSpace X]
  (P : PSystem k G X)

def corner (A : Set X) (g : G) : Set X :=
  {x | ∀ j : Fin (k+1), P.T (prefixMap j g) x ∈ A}

def corr (A : Set X) (g : G) : ℝ := P.μ.real (P.corner A g)

end PSystem

section
variable {k : ℕ} {G : Type*} [Group G]

def common (N : Set G) (F : Finset G) : Set G := {g | ∀ a ∈ F, a * g ∈ N}

def Mixed (s r q : ℕ) (γ : ℝ) (N : Set G) : Prop :=
  ∀ l : List G, l.length = r → ∃ h : List G,
    Blocks l h ∧ h.length = s ∧ (↑(fullFP h) : Set G) ⊆ N ∧
    IPstar q (common N (fullFP h)) ∧ γ ≤ dmp (common N (fullFP h))

def Rich (r : ℕ) (η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ) (N : Set G) : Prop :=
  IPstar r N ∧ η ≤ dmp N ∧ ∀ s : ℕ, 0 < s → Mixed s (R s) (Q s) (γ s) N

def Orbit (c : G → ℝ) : Set (G → ℝ) := closure (range fun g : G => fun a : G => c (a * g))

def rot (c : G → ℝ) (a : G) (x : Orbit c) : Orbit c := by
  let r : (G → ℝ) → G → ℝ := fun y t => y (t * a)
  have h : Continuous r := continuous_pi fun t => continuous_apply (t * a)
  have hm : MapsTo r (range fun g : G => fun b : G => c (b * g))
      (range fun g : G => fun b : G => c (b * g)) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨a * g, funext fun t => congrArg c (mul_assoc t a g).symm⟩
  exact ⟨r x.val, hm.closure h x.property⟩

def above (c : G → ℝ) (b : ℝ) : Set G := {g | b < c g}

def lower (q : ℕ) : ℝ := 1 / (2 : ℝ) ^ (q - 1)

def HasOrbitLaw (c : G → ℝ) : Prop :=
  ∃ μ : ProbabilityMeasure (Orbit c), ∀ a, MeasurePreserving (rot c a) (μ : Measure (Orbit c)) μ

def cornerParameters (B : Set (Fin k → G)) (t : ℝ) : Set G :=
  {g | t < dmp {x : Fin k → G | ∀ j : Fin (k+1),
    (fun i : Fin k => if i.val < j.val then g * x i else x i) ∈ B}}

end

universe u v

def OrderedUnions (n k : ℕ) (T : List (List ℕ)) : Prop :=
  T.length = k ∧ T.flatten.Sublist (List.range n) ∧ ∀ t ∈ T, t ≠ []

def UniformUnions (n m k : ℕ) : Prop :=
  ∀ c : List ℕ → Fin m, ∃ T, OrderedUnions n k T ∧
    ∃ i, ∀ V : List (List ℕ), V.Sublist T → V ≠ [] → c V.flatten = i

def UniformMixed (k : ℕ) (δ : ℝ) : Prop :=
  ∃ (r : ℕ) (ε η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ),
    0 < r ∧ 0 < ε ∧ 0 < η ∧ (∀ s, s ≤ R s ∧ 0 < Q s ∧ 0 < γ s) ∧
    ∀ (G : Type u) [Group G] [Countable G] (X : Type v) [MeasurableSpace X]
      (P : PSystem k G X) (A : Set X), MeasurableSet A → δ ≤ P.μ.real A →
      Rich r η R Q γ (above (P.corr A) ε)

def UniformCorners (k : ℕ) (δ : ℝ) : Prop :=
  ∃ (r : ℕ) (ε η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ),
    0 < r ∧ 0 < ε ∧ 0 < η ∧ (∀ s, s ≤ R s ∧ 0 < Q s ∧ 0 < γ s) ∧
    ∀ (G : Type u) [Group G] [Countable G] (B : Set (Fin k → G)), δ ≤ dmp B →
      Rich r η R Q γ (cornerParameters B ε) ∧ Rich r η R Q γ (cornerParameters B 0)

namespace QuotientExample
abbrev S := FreeMonoid (Fin 3)

def a : S := FreeMonoid.of 0

def c : S := FreeMonoid.of 1

def d : S := FreeMonoid.of 2

def rel (u v : S) := u = a * c ∧ v = c

abbrev H := PresentedMonoid rel

def π : S →* H := PresentedMonoid.mk rel


instance : Countable S := FreeMonoid.toList.injective.countable
instance : Countable H := (PresentedMonoid.surjective_mk (rels := rel)).countable
end QuotientExample

namespace Submission

/-- Section 2.7.2, spherical caps and normal cosets. -/
theorem spherical_caps :
    ∃ φ : FreeGroup (Fin 2) →* ((ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)),
      (∀ x y z : ℝ, φ (FreeGroup.of 0) (z,x,y) = (4/5*y+3/5*z,x,3/5*y-4/5*z)) ∧
      (∀ x y z : ℝ, φ (FreeGroup.of 1) (z,x,y) = (z,3/5*x-4/5*y,4/5*x+3/5*y)) ∧
      Function.Injective φ ∧
      ∀ c : ℝ, -1 < c → c < 1 →
        let B := {g | c < (φ g (1,0,0)).1}
        dmp B = (1-c)/2 ∧ 0 < dmp B ∧
        ∀ (w : FreeGroup (Fin 2)) (N : Subgroup (FreeGroup (Fin 2))) [N.Normal],
          N ≠ ⊥ → ∃ z ∈ N, w*z ∉ B := by
  sorry

/-- Section 2.7, the two-order null-density example. -/
theorem null_ip_example :
    ∃ B : Set (FreeGroup (Fin 2)), IPstar 13 B ∧
      (∀ l : List (FreeGroup (Fin 2)), l.length = 13 →
        ∃ t : List (FreeGroup (Fin 2)), t.Sublist l ∧ t ≠ [] ∧ t.length ≤ 2 ∧
          t.prod ∈ B ∧ t.reverse.prod ∈ B) ∧
      dmp B = 0 ∧
      ∀ (w : FreeGroup (Fin 2)) (N : Subgroup (FreeGroup (Fin 2))) [N.Normal],
        N ≠ ⊥ → ∃ z ∈ N, w*z ∉ B := by
  sorry

/-- Theorem 2.4. -/
theorem correspondence {S : Type u} [Monoid S] [Countable S] (B : Set S) :
    CompactSpace (hull B) ∧ MetrizableSpace (hull B) ∧ BorelSpace (hull B) ∧
    (∀ s, Continuous (shift B s)) ∧ (∀ x, shift B 1 x = x) ∧
    (∀ a b x, shift B (a * b) x = shift B a (shift B b x)) ∧ IsClopen (hit B) ∧
    ∃ μ : ProbabilityMeasure (hull B), Invariant μ ∧ JointlyErgodic μ ∧
      (μ : Measure (hull B)).real (hit B) = dmp B ∧
      ∀ (P : Type v) [Monoid P] (φ : P →* S) (F : Finset P),
        (μ : Measure (hull B)).real (⋂ p ∈ F, shift B (φ p) ⁻¹' hit B) ≤
          dmp {t | ∀ p ∈ F, φ p * t ∈ B} := by
  sorry

/-- Proposition 2.3. -/
theorem canonical_density {S X : Type*} [Monoid S] [Countable S] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : S → X → X)
    (h1 : ∀ x, T 1 x = x) (hm : ∀ s t x, T (s*t) x = T s (T t x))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) {A : Set X} (hA : MeasurableSet A)
    (d : Set S → ℝ) (h0 : d ∅ = 0) {B : Set S} (hB : d B ≤ μ.real A)
    (hc : ∀ F : Finset S, F.Nonempty → μ.real (⋂ s ∈ F, T s ⁻¹' A) ≤
      d {t | ∀ s ∈ F, s*t ∈ B}) : d B ≤ dmp B := by
  sorry

/-- Section 2.1. -/
theorem thick {S : Type*} [Monoid S] [Countable S] (B : Set S) :
    dmp B = 1 ↔ RightThick B := by
  sorry

/-- Theorem 2.6. -/
theorem banach {S : Type*} [Monoid S] [TopologicalSpace S]
    [DiscreteTopology S] [Countable S] (h : Nonempty (Amenable.LeftMean S)) (B : Set S) :
    dmp B = Amenable.upperBanach B := by
  sorry

/-- Theorem 2.7. -/
theorem dichotomy (S : Type*) [Monoid S] [TopologicalSpace S]
    [DiscreteTopology S] [Countable S] :
    (∀ B D : Set S, dmp (B ∪ D) ≤ dmp B + dmp D) ↔ Nonempty (Amenable.LeftMean S) := by
  sorry

/-- Theorem 2.7, two-syndetic cover. -/
theorem null_cover {S : Type*} [Monoid S] [TopologicalSpace S]
    [DiscreteTopology S] [Countable S] (h : ¬Nonempty (Amenable.LeftMean S)) :
    ∃ (a : S) (B : Set S), (univ : Set S) = B ∪ ((fun t => a*t) ⁻¹' B) ∧
      dmp B = 0 ∧ dmp Bᶜ = 0 := by
  sorry

/-- Section 2.4, pullback equality. -/
theorem pullback {S H : Type*} [Monoid S] [Monoid H] [Countable S] [Countable H]
    (π : S →* H) (hπ : Function.Surjective π) (hH : RightReversible H) (B : Set H) :
    dmp (π ⁻¹' B) = dmp B := by
  sorry

/-- Section 2.6, orbit-closure formulation. -/
theorem envelope {G : Type*} [Group G] [Countable G] (B : Set G) :
    IsGreatest {r | ∃ D ⊆ B, Envelope.dnp D = r} (dmp B) := by
  sorry

/-- Example 2.9, strict pullback. -/
theorem strict_pullback  : ∃ B : Set QuotientExample.H,
    dmp B = 0 ∧ dmp (QuotientExample.π ⁻¹' B) = 1/2 := by
  sorry

/-- Theorem 3.3 for one action. -/
theorem mixed_one_action (δ : ℝ) (hd : 0 < δ) :
    UniformMixed.{u,v} 1 δ := by
  sorry

/-- Theorem 3.3 and Corollary 3.8, high-density interval in every length. -/
theorem dense_mixed (k : ℕ) (hk : 0 < k) :
    ∃ d : ℝ, 0 < d ∧ d < (k : ℝ) / (k + 1) ∧
      ∀ δ : ℝ, d ≤ δ → UniformMixed.{u,v} k δ ∧ UniformCorners.{u} k δ := by
  sorry

/-- Corollaries 1.4 and 3.8 for k = 1. -/
theorem one_action_corners (δ : ℝ) (hd : 0 < δ) :
    UniformCorners.{u} 1 δ := by
  sorry

/-- Theorem 3.3 conditional on the symbolic form of Proposition 3.1. -/
theorem mixed_reduction {k : ℕ} (h : IdempotentRecurrence k)
    (δ : ℝ) (hd : 0 < δ) : UniformMixed.{u,v} k δ := by
  sorry

/-- Sections 3 and 4, equivalence to symbolic recurrence. -/
theorem mixed_equivalence (k : ℕ) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → UniformMixed.{0,0} k δ) ↔ IdempotentRecurrence k := by
  sorry

/-- Section 3.1, one sequence suffices. -/
theorem generator_equivalence (k : ℕ) :
    (∀ δ : ℝ, 0 < δ → WordReturn k δ 0) ↔
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → UniformMixed.{0,0} k δ) := by
  sorry

/-- Example 3.4, alternative group of integer triples. -/
theorem strictness :
    ∃ N : Set (Multiplicative (ℤ × ℤ × ℤ)), IPstar 2 N ∧ dmp N = 1 ∧
      ∀ r q : ℕ, ∀ γ : ℝ, ¬ Mixed 1 r q γ N := by
  sorry

/-- Section 3.3, invariant correlation law. -/
theorem orbit_probability {k : ℕ} {G : Type u} [Group G] [Countable G]
    {X : Type v} [MeasurableSpace X] (P : PSystem k G X) {A : Set X}
    (hA : MeasurableSet A) : HasOrbitLaw (P.corr A) := by
  sorry

/-- Proposition 3.6. -/
theorem common_translates {k q : ℕ} {G : Type u} [Group G] [Countable G]
    {X : Type v} [MeasurableSpace X] (P : PSystem k G X) {A : Set X}
    (hA : MeasurableSet A) (F : Finset G) (hq : 0 < q) {b t : ℝ} (hbt : b < t)
    (h : IPstar q (common (above (P.corr A) t) F)) :
    lower q ≤ dmp (common (above (P.corr A) b) F) := by
  sorry

/-- Lemma 3.7. -/
theorem finite_unions (m k : ℕ) :
    ∃ n, 0 < n ∧ k ≤ n ∧ UniformUnions n m k := by
  sorry

/-- Appendix A, strict thresholds for one action. -/
theorem sharp_pair {δ b : ℝ} (hd : 0 < δ) (hb : b < δ^2) :
    ∃ r : ℕ, 0 < r ∧ ∀ (G : Type u) [Group G] [Countable G]
      (X : Type v) [MeasurableSpace X] (P : PSystem 1 G X) (A : Set X),
      MeasurableSet A → δ ≤ P.μ.real A →
      IPstar r (above (P.corr A) b) ∧ lower r ≤ dmp (above (P.corr A) b) := by
  sorry

end Submission
end Szemeredi
