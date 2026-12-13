module

public import Szemeredi

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace Szemeredi
universe u v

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
          N ≠ ⊥ → ∃ z ∈ N, w*z ∉ B :=
  by
    refine ⟨Cap.rho,Cap.rho_a,Cap.rho_b,Cap.faithful,?_⟩
    intro c hc hc'
    obtain ⟨he,hm,hp,_,_,hn⟩ := Cap.cap_example hc hc'
    exact ⟨he.trans hm,hp,hn⟩

/-- Section 2.7, the two-order null-density example. -/
theorem null_ip_example :
    ∃ B : Set (FreeGroup (Fin 2)), IPstar 13 B ∧
      (∀ l : List (FreeGroup (Fin 2)), l.length = 13 →
        ∃ t : List (FreeGroup (Fin 2)), t.Sublist l ∧ t ≠ [] ∧ t.length ≤ 2 ∧
          t.prod ∈ B ∧ t.reverse.prod ∈ B) ∧
      dmp B = 0 ∧
      ∀ (w : FreeGroup (Fin 2)) (N : Subgroup (FreeGroup (Fin 2))) [N.Normal],
        N ≠ ⊥ → ∃ z ∈ N, w*z ∉ B :=
  ⟨NullIP.B,NullIP.null_example⟩

/-- Theorem 2.4. -/
theorem correspondence {S : Type u} [Monoid S] [Countable S] (B : Set S) :
    CompactSpace (hull B) ∧ MetrizableSpace (hull B) ∧ BorelSpace (hull B) ∧
    (∀ s, Continuous (shift B s)) ∧ (∀ x, shift B 1 x = x) ∧
    (∀ a b x, shift B (a * b) x = shift B a (shift B b x)) ∧ IsClopen (hit B) ∧
    ∃ μ : ProbabilityMeasure (hull B), Invariant μ ∧ JointlyErgodic μ ∧
      (μ : Measure (hull B)).real (hit B) = dmp B ∧
      ∀ (P : Type v) [Monoid P] (φ : P →* S) (F : Finset P),
        (μ : Measure (hull B)).real (⋂ p ∈ F, shift B (φ p) ⁻¹' hit B) ≤
          dmp {t | ∀ p ∈ F, φ p * t ∈ B} :=
  furstenbergCorrespondence B

/-- Proposition 2.3. -/
theorem canonical_density {S X : Type*} [Monoid S] [Countable S] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : S → X → X)
    (h1 : ∀ x, T 1 x = x) (hm : ∀ s t x, T (s*t) x = T s (T t x))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) {A : Set X} (hA : MeasurableSet A)
    (d : Set S → ℝ) (h0 : d ∅ = 0) {B : Set S} (hB : d B ≤ μ.real A)
    (hc : ∀ F : Finset S, F.Nonempty → μ.real (⋂ s ∈ F, T s ⁻¹' A) ≤
      d {t | ∀ s ∈ F, s*t ∈ B}) : d B ≤ dmp B :=
  canonical μ T h1 hm mp hA d h0 hB hc

/-- Section 2.1. -/
theorem thick {S : Type*} [Monoid S] [Countable S] (B : Set S) :
    dmp B = 1 ↔ RightThick B :=
  dmp_one_iff B

/-- Theorem 2.6. -/
theorem banach {S : Type*} [Monoid S] [TopologicalSpace S]
    [DiscreteTopology S] [Countable S] (h : Nonempty (Amenable.LeftMean S)) (B : Set S) :
    dmp B = Amenable.upperBanach B :=
  Amenable.dmp_eq_upperBanach h B

/-- Theorem 2.7. -/
theorem dichotomy (S : Type*) [Monoid S] [TopologicalSpace S]
    [DiscreteTopology S] [Countable S] :
    (∀ B D : Set S, dmp (B ∪ D) ≤ dmp B + dmp D) ↔ Nonempty (Amenable.LeftMean S) :=
  Amenable.subadditive_iff S

/-- Theorem 2.7, two-syndetic cover. -/
theorem null_cover {S : Type*} [Monoid S] [TopologicalSpace S]
    [DiscreteTopology S] [Countable S] (h : ¬Nonempty (Amenable.LeftMean S)) :
    ∃ (a : S) (B : Set S), (univ : Set S) = B ∪ ((fun t => a*t) ⁻¹' B) ∧
      dmp B = 0 ∧ dmp Bᶜ = 0 :=
  Amenable.two_syndetic_null h

/-- Section 2.4, pullback equality. -/
theorem pullback {S H : Type*} [Monoid S] [Monoid H] [Countable S] [Countable H]
    (π : S →* H) (hπ : Function.Surjective π) (hH : RightReversible H) (B : Set H) :
    dmp (π ⁻¹' B) = dmp B :=
  dmp_preimage_eq π hπ hH B

/-- Section 2.6, orbit-closure formulation. -/
theorem envelope {G : Type*} [Group G] [Countable G] (B : Set G) :
    IsGreatest {r | ∃ D ⊆ B, Envelope.dnp D = r} (dmp B) :=
  Envelope.envelope_max B

/-- Example 2.9, strict pullback. -/
theorem strict_pullback  : ∃ B : Set QuotientExample.H,
    dmp B = 0 ∧ dmp (QuotientExample.π ⁻¹' B) = 1/2 :=
  QuotientExample.strict_pullback

/-- Theorem 3.3 for one action. -/
theorem mixed_one_action (δ : ℝ) (hd : 0 < δ) :
    UniformMixed.{u,v} 1 δ :=
  mixed_one δ hd

/-- Theorem 3.3 and Corollary 3.8, high-density interval in every length. -/
theorem dense_mixed (k : ℕ) (hk : 0 < k) :
    ∃ d : ℝ, 0 < d ∧ d < (k : ℝ) / (k + 1) ∧
      ∀ δ : ℝ, d ≤ δ → UniformMixed.{u,v} k δ ∧ UniformCorners.{u} k δ :=
  dense_interval k hk

/-- Corollaries 1.4 and 3.8 for k = 1. -/
theorem one_action_corners (δ : ℝ) (hd : 0 < δ) :
    UniformCorners.{u} 1 δ :=
  corners_one δ hd

/-- Theorem 3.3 conditional on the symbolic form of Proposition 3.1. -/
theorem mixed_reduction {k : ℕ} (h : IdempotentRecurrence k)
    (δ : ℝ) (hd : 0 < δ) : UniformMixed.{u,v} k δ :=
  mixed_of_idempotent h δ hd

/-- Sections 3 and 4, equivalence to symbolic recurrence. -/
theorem mixed_equivalence (k : ℕ) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → UniformMixed.{0,0} k δ) ↔ IdempotentRecurrence k :=
  mixed_iff_idempotent k

/-- Section 3.1, one sequence suffices. -/
theorem generator_equivalence (k : ℕ) :
    (∀ δ : ℝ, 0 < δ → WordReturn k δ 0) ↔
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → UniformMixed.{0,0} k δ) :=
  words_iff_mixed k

/-- Example 3.4, alternative group of integer triples. -/
theorem strictness :
    ∃ N : Set (Multiplicative (ℤ × ℤ × ℤ)), IPstar 2 N ∧ dmp N = 1 ∧
      ∀ r q : ℕ, ∀ γ : ℝ, ¬ Mixed 1 r q γ N :=
  Strict.strictness

/-- Section 3.3, invariant correlation law. -/
theorem orbit_probability {k : ℕ} {G : Type u} [Group G] [Countable G]
    {X : Type v} [MeasurableSpace X] (P : PSystem k G X) {A : Set X}
    (hA : MeasurableSet A) : HasOrbitLaw (P.corr A) :=
  P.invariant_orbit_law A hA

/-- Proposition 3.6. -/
theorem common_translates {k q : ℕ} {G : Type u} [Group G] [Countable G]
    {X : Type v} [MeasurableSpace X] (P : PSystem k G X) {A : Set X}
    (hA : MeasurableSet A) (F : Finset G) (hq : 0 < q) {b t : ℝ} (hbt : b < t)
    (h : IPstar q (common (above (P.corr A) t) F)) :
    lower q ≤ dmp (common (above (P.corr A) b) F) :=
  density_common (P.invariant_orbit_law A hA) F hq hbt h

/-- Lemma 3.7. -/
theorem finite_unions (m k : ℕ) :
    ∃ n, 0 < n ∧ k ≤ n ∧ UniformUnions n m k :=
  uniform_unions_exists m k

/-- Appendix A, strict thresholds for one action. -/
theorem sharp_pair {δ b : ℝ} (hd : 0 < δ) (hb : b < δ^2) :
    ∃ r : ℕ, 0 < r ∧ ∀ (G : Type u) [Group G] [Countable G]
      (X : Type v) [MeasurableSpace X] (P : PSystem 1 G X) (A : Set X),
      MeasurableSet A → δ ≤ P.μ.real A →
      IPstar r (above (P.corr A) b) ∧ lower r ≤ dmp (above (P.corr A) b) :=
  sharp_one hd hb

end Submission
end Szemeredi
