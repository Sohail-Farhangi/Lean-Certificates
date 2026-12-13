module

public import Szemeredi

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace Szemeredi
universe u v
attribute [local instance] Ultrafilter.mul

namespace Submission

/-- Section 3.4, common translates for every finite subset above the higher threshold. -/
theorem arbitrary_common_translates (k : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ (r : ℕ) (Q : ℕ → ℕ) (α ε : ℝ), 0 < r ∧ (∀ m, 0 < Q m) ∧ 0 < ε ∧ ε < α ∧ α < δ ∧
      ∀ (G : Type u) [Group G] [Countable G] (X : Type v) [MeasurableSpace X]
        (P : PSystem k G X) (A : Set X), MeasurableSet A → δ ≤ P.μ.real A →
        IPstar r (above (P.corr A) α) ∧ lower r ≤ dmp (above (P.corr A) ε) ∧
        ∀ (m : ℕ) (F : Finset G), F.card ≤ m → (↑F : Set G) ⊆ above (P.corr A) α →
          IPstar (Q m) (common (above (P.corr A) ε) F) ∧
            lower (Q m) ≤ dmp (common (above (P.corr A) ε) F) :=
  by
    obtain ⟨r,n,α,ε,hr,_,he,ha,hd',H⟩ := every_finite.{u,v} k δ hd
    exact ⟨r,(fun m => U m n),α,ε,hr,fun m => U_pos m n,he,ha,hd',H⟩

/-- Section 2.7.3, definition by local minima and exact frequencies. -/
theorem ball_and_sphere :
    ∃ (u : Tree.F → ℝ) (V W : ℕ → Finset Tree.F),
      (∀ x, u x ∈ Set.Icc 0 1) ∧ (∀ n x, x ∈ V n ↔ x.norm ≤ n) ∧
      (∀ n x, x ∈ W n ↔ x.norm = n) ∧ dmp (Tree.minima u) = 1/2 ∧
      Tendsto (fun n => Tree.frequency (Tree.minima u) (V n)) atTop (𝓝 (1/5)) ∧
      Tendsto (fun n => Tree.frequency (Tree.minima u) (W n)) atTop (𝓝 (1/5)) ∧
      (∀ (w : Tree.F) (H : Subgroup Tree.F), H ≠ ⊥ → ∃ x ∈ H, w*x ∉ Tree.minima u) ∧
      (∀ C, C ∈ hull (Tree.minima u) ↔ Tree.Independent {x | C x = true}) :=
  by
    obtain ⟨u,hu,hv⟩ := Tree.tree_example
    exact ⟨u,Tree.ball,Tree.sphere,hu,fun _ _ => Tree.mem_ball,fun _ _ => Tree.mem_sphere,hv⟩

/-- Section 2.7.4, full densities on both sides and no nontrivial coset. -/
theorem annular_example :
    dmp (Annuli.retained (Fin 2)) = 1 ∧ dmp (Annuli.retained (Fin 2))ᶜ = 1 ∧
      ∀ (w : FreeGroup (Fin 2)) (H : Subgroup (FreeGroup (Fin 2))),
        H ≠ ⊥ → ∃ x ∈ H, w*x ∉ Annuli.retained (Fin 2) :=
  by
    obtain ⟨h,h'⟩ := Annuli.full_density (α := Fin 2)
    exact ⟨h,h',Annuli.no_coset⟩

/-- Proposition 2.2, both translations and equality for units. -/
theorem translations {S : Type*} [Monoid S] [Countable S] (B : Set S) :
    (∀ s : S, dmp B ≤ dmp ((· * s) '' B) ∧ dmp B ≤ dmp ((s * ·) ⁻¹' B)) ∧
    (∀ s : Sˣ, dmp ((· * (s : S)) '' B) = dmp B ∧ dmp (((s : S) * ·) ⁻¹' B) = dmp B) :=
  ⟨fun s => ⟨dmp_right B s,dmp_left B s⟩,fun s => ⟨dmp_right_unit B s,dmp_left_unit B s⟩⟩

/-- Proposition 2.8, arbitrary surjective homomorphisms. -/
theorem pullback_lower_bound {S H : Type*} [Monoid S] [Monoid H] [Countable S] [Countable H]
    (π : S →* H) (hπ : Function.Surjective π) (B : Set H) :
    dmp B ≤ dmp (π ⁻¹' B) :=
  dmp_preimage_ge π hπ B

/-- Theorem 1.1, signed shifts and natural upper density. -/
theorem classical (B : Set ℕ) (hB : 0 < ClassicalNat.upperDensity B) :
    ∃ (μ : ProbabilityMeasure (ℤ → Bool)) (T : Equiv.Perm (ℤ → Bool)) (A : Set (ℤ → Bool)),
      Continuous T ∧ Continuous T.symm ∧ MeasurePreserving T (μ : Measure _) (μ : Measure _) ∧
      MeasurableSet A ∧ IsClopen A ∧ 0 < (μ : Measure _).real A ∧
      (μ : Measure _).real A = ClassicalNat.upperDensity B ∧
      ∀ (m : ℕ) (n : Fin m → ℤ),
        (μ : Measure _).real (⋂ j, (T ^ n j : Equiv.Perm (ℤ → Bool)) ⁻¹' A) ≤
          ClassicalNat.upperDensity (⋂ j, ClassicalNat.subtract B (n j)) :=
  naturalFurstenberg B hB

/-- Proposition A.1, complete quantitative comparison. -/
theorem simplex_recurrence {k : ℕ} {δ : ℝ} (hd : 0 < δ)
    {G : Type u} [Group G] {X : Type v} [MeasurableSpace X] (P : PSystem k G X)
    {A : Set X} (ha : MeasurableSet A) (hm : δ ≤ P.μ.real A)
    (p : Ultrafilter G) (hp : p*p = p) :
    ∃ c : ℝ, Tendsto (P.corr A) p (𝓝 c) ∧ Simplex.envelope k δ ≤ c ∧
      δ / (2-δ) * Simplex.removal k (δ/2) ≤ Simplex.envelope k δ ∧ 0 < δ / (2-δ) * Simplex.removal k (δ/2) :=
  Simplex.quantitative_recurrence hd P ha hm p hp

/-- Proposition A.1, strict threshold corollary. -/
theorem simplex_rank (k : ℕ) {δ b : ℝ} (hd : 0 < δ) (hb : b < Simplex.envelope k δ) :
    ∃ r : ℕ, 0 < r ∧ ∀ (G : Type u) [Group G] [Countable G]
      (X : Type v) [MeasurableSpace X] (P : PSystem k G X) (A : Set X),
      MeasurableSet A → δ ≤ P.μ.real A →
      IPstar r (above (P.corr A) b) ∧ lower r ≤ dmp (above (P.corr A) b) :=
  simplex_threshold k hd hb

/-- Example 3.4, direct sums of binary vector spaces. -/
theorem binary_strictness :
    ∃ N : Set BinaryExample.G, IPstar 2 N ∧ dmp N = 1 ∧
      ∀ r q : ℕ, ∀ γ : ℝ, ¬ Mixed 1 r q γ N :=
  BinaryExample.strictness

/-- Theorems 1.3 and 3.3 and Corollaries 2.5 and 3.8, same constants in both orders. -/
theorem mixed_both_orders (k : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ (r : ℕ) (ε η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ),
      0 < r ∧ 0 < ε ∧ 0 < η ∧ (∀ s, s ≤ R s ∧ 0 < Q s ∧ 0 < γ s) ∧
      ∀ (G : Type u) [Group G] [Countable G],
        (∀ (X : Type v) [MeasurableSpace X] (C : CrossActions k G X) (A : Set X),
          MeasurableSet A → δ ≤ C.μ.real A → ∀ t ≤ ε,
            BothOrders r η R Q γ (above (C.correlation A) t)) ∧
        (∀ (S : Type v) [Monoid S] [Countable S] (θ : (Fin k → G) →* S) (B : Set S),
          δ ≤ dmp B → ∀ t ≤ ε, BothOrders r η R Q γ (patternParameters θ B t)) :=
  mixed_actions_and_patterns k δ hd

/-- Proposition 3.1, all cross-commuting tuples. -/
theorem idempotent_all_lengths {k : ℕ} {G : Type u} [Group G] {X : Type v} [MeasurableSpace X]
    (C : CrossActions k G X) (A : Set X)
    (hA : MeasurableSet A) (hm : 0 < C.μ.real A) (p : Ultrafilter G) (hp : p*p = p) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (C.correlation A) (p : Filter G) (𝓝 c) :=
  idempotent_returns C A hA hm p hp

/-- Theorem 3.3, unrestricted mixed recurrence with one common threshold. -/
theorem mixed_all_lengths (k : ℕ) (δ : ℝ) (hd : 0 < δ) :
    UniformMixed.{u,v} k δ :=
  mixed_szemeredi k δ hd

/-- Corollary 3.8, mixed corners for every length. -/
theorem corners_all_lengths (k : ℕ) (δ : ℝ) (hd : 0 < δ) :
    UniformCorners.{u} k δ :=
  mixed_corners k δ hd

/-- Proposition 3.1, universal symbolic recurrence. -/
theorem symbolic_idempotent (k : ℕ) : IdempotentRecurrence k :=
  symbolic_recurrence k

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
