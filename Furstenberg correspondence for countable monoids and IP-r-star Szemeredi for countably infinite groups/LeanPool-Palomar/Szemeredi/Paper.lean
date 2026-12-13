module
public import Szemeredi.Main

/-! # A single set of constants for the dynamical and combinatorial formulations -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace Szemeredi

universe u v

variable {G : Type u} [Group G] {X : Type v} [MeasurableSpace X] {k : ℕ}

/-- The correlation for the tuple of actions as given, in prefix order. -/
def CrossActions.correlation (C : CrossActions k G X) (A : Set X) (g : G) :=
  C.μ.real {x | ∀ j : Fin (k+1), C.cumulative j g x ∈ A}

/-- The numerical witnesses are shared across the two product orders. -/
def BothOrders (r : ℕ) (η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ) (N : Set G) : Prop :=
  Rich r η R Q γ N ∧ DecreasingIP r N ∧
    ∀ s : ℕ, 0 < s → DecreasingMixed s (R s) (Q s) (γ s) N

theorem Rich.both {r : ℕ} {η : ℝ} {R Q : ℕ → ℕ} {γ : ℕ → ℝ} {N : Set G}
    (h : Rich r η R Q γ N) : BothOrders r η R Q γ N :=
  ⟨h,h.1.decreasing,fun s hs => (h.2.2 s hs).decreasing⟩

/-- Theorems 1.3 and 3.3 and Corollaries 2.5 and 3.8, simultaneously.
The same threshold works at all block orders and for all target monoids. -/
theorem mixed_actions_and_patterns (k : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ (r : ℕ) (ε η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ),
      0 < r ∧ 0 < ε ∧ 0 < η ∧ (∀ s, s ≤ R s ∧ 0 < Q s ∧ 0 < γ s) ∧
      ∀ (G : Type u) [Group G] [Countable G],
        (∀ (X : Type v) [MeasurableSpace X] (C : CrossActions k G X) (A : Set X),
          MeasurableSet A → δ ≤ C.μ.real A → ∀ t ≤ ε,
            BothOrders r η R Q γ (above (C.correlation A) t)) ∧
        (∀ (S : Type v) [Monoid S] [Countable S] (θ : (Fin k → G) →* S) (B : Set S),
          δ ≤ dmp B → ∀ t ≤ ε, BothOrders r η R Q γ (patternParameters θ B t)) := by
  obtain ⟨r,ε,η,R,Q,γ,hr,he,hn,hG,h⟩ := mixed_szemeredi.{u,v} k δ hd
  refine ⟨r,ε,η,R,Q,γ,hr,he,hn,hG,?_⟩
  intro H _ _
  constructor
  · intro Y _ C A hA hm t ht
    apply Rich.both
    apply (h H Y C.joint A hA hm).mono
    intro g hg
    have he' : C.joint.corr A g = C.correlation A g := C.joint_corr A g
    exact (ht.trans_lt (show ε < C.joint.corr A g from hg)).trans_eq he'
  · intro S _ _ θ B hB t ht
    exact (cumulative_patterns (h H) θ B hB ht).both

attribute [local instance] Ultrafilter.mul

/-- Proposition 3.1 for tuples of cross-commuting left actions. -/
theorem idempotent_returns (C : CrossActions k G X) (A : Set X)
    (hA : MeasurableSet A) (hm : 0 < C.μ.real A) (p : Ultrafilter G) (hp : p*p = p) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (C.correlation A) (p : Filter G) (𝓝 c) := by
  obtain ⟨c,ht,h,h',h₀⟩ := Simplex.quantitative_recurrence hm C.joint hA le_rfl p hp
  have he : C.joint.corr A = C.correlation A := funext (C.joint_corr A)
  rw [he] at ht
  exact ⟨c,(h₀.trans_le h').trans_le h,ht⟩

/-- The strict-threshold consequence of Proposition A.1. -/
theorem simplex_threshold (k : ℕ) {δ b : ℝ} (hd : 0 < δ) (hb : b < Simplex.envelope k δ) :
    ∃ r : ℕ, 0 < r ∧ ∀ (G : Type u) [Group G] [Countable G]
      (X : Type v) [MeasurableSpace X] (P : PSystem k G X) (A : Set X),
      MeasurableSet A → δ ≤ P.μ.real A →
      IPstar r (above (P.corr A) b) ∧ lower r ≤ dmp (above (P.corr A) b) :=
  (Simplex.comparison k).threshold hd hb

end Szemeredi
