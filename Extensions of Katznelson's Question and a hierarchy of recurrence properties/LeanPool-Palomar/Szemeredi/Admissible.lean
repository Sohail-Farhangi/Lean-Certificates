module
public import Szemeredi.Stationary
public import Mathlib.Combinatorics.Hindman

/-! # Composition and idempotent extraction for scalar tests -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Szemeredi.Stationary
attribute [local instance] Ultrafilter.semigroup
variable {M G I J L : Type*} [Semigroup M] [Semigroup G]

def atLimit (f : M → ℝ) (x : ℝ) : Set (Ultrafilter M) :=
  {p | Tendsto f (p : Filter M) (𝓝 x)}

omit [Semigroup M] in
theorem atLimit_closed (f : M → ℝ) (x : ℝ) : IsClosed (atLimit f x) := by
  have h : atLimit f x = ⋂ U ∈ 𝓝 x, {p : Ultrafilter M | f ⁻¹' U ∈ p} := by
    ext p
    simp only [atLimit,mem_ofPred_eq,mem_iInter,Tendsto,Filter.le_def,Filter.mem_map]
    rfl
  rw [h]
  exact isClosed_biInter fun _ _ => ultrafilter_isClosed_basic _

/-- Index every compatibility error by I and every moment by J.
L indexes input laws and includes the reference law. -/
structure Tests (M G I J L : Type*) [Semigroup M] [Semigroup G] where
  time : M →ₙ* G
  error : I → M → ℝ
  nonneg : ∀ i s, 0 ≤ error i s
  triangle : ∀ i s, ∃ j, ∀ t, error i (s*t) ≤ error i s + error j t
  evaluate : L → J → M → ℝ
  reference : L
  target : J → ℝ
  compose : ∀ j s, ∃ k, (∀ l t, evaluate l j (s*t) = evaluate l k t) ∧
    target k = evaluate reference j s

namespace Tests
variable (D : Tests M G I J L)

def admissible (p : Ultrafilter G) : Set (Ultrafilter M) :=
  {q | q.map D.time = p} ∩ (⋂ i, atLimit (D.error i) 0) ∩
    (⋂ l, ⋂ j, atLimit (D.evaluate l j) (D.target j))

theorem closed (p : Ultrafilter G) : IsClosed (D.admissible p) := by
  have ht : {q : Ultrafilter M | q.map D.time = p} =
      ⋂ A ∈ (p : Filter G), {q : Ultrafilter M | D.time ⁻¹' A ∈ q} := by
    ext q
    simp only [mem_iInter,mem_ofPred_eq]
    constructor
    · intro h A ha
      change A ∈ q.map D.time
      rw [h]
      exact ha
    · intro h
      apply Ultrafilter.coe_le_coe.mp
      exact fun _ ha => h _ ha
  rw [admissible,ht]
  exact ((isClosed_biInter fun _ _ => ultrafilter_isClosed_basic _).inter
    (isClosed_iInter fun _ => atLimit_closed _ _)).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => atLimit_closed _ _)

theorem mul {p : Ultrafilter G} (hp : p*p = p) {q r : Ultrafilter M}
    (hq : q ∈ D.admissible p) (hr : r ∈ D.admissible p) : q*r ∈ D.admissible p := by
  rcases hq with ⟨⟨hq,hqe⟩,hqv⟩
  rcases hr with ⟨⟨hr,hre⟩,hrv⟩
  change q.map D.time = p at hq
  change r.map D.time = p at hr
  refine ⟨⟨?_, mem_iInter.mpr fun i => ?_⟩,mem_iInter₂.mpr fun l j => ?_⟩
  · change (q*r).map D.time = p
    have he : (q*r).map D.time = q.map D.time * r.map D.time := by
      apply Ultrafilter.coe_inj.mp
      apply Filter.ext'
      intro P
      change (∀ᶠ x in ↑(q*r), P (D.time x)) ↔ _
      rw [Ultrafilter.eventually_mul]
      simp only [map_mul]
      rfl
    rw [he,hq,hr,hp]
  · have h₁ : Tendsto (D.error i) (q : Filter M) (𝓝 0) := mem_iInter.mp hqe i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    rw [Ultrafilter.eventually_mul]
    filter_upwards [h₁.eventually (gt_mem_nhds (half_pos hε))] with s hs
    obtain ⟨j,hj⟩ := D.triangle i s
    have h₂ : Tendsto (D.error j) (r : Filter M) (𝓝 0) := mem_iInter.mp hre j
    filter_upwards [h₂.eventually (gt_mem_nhds (half_pos hε))] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.nonneg i _)]
    linarith [hj t]
  · have h₁ : Tendsto (D.evaluate D.reference j) (q : Filter M) (𝓝 (D.target j)) :=
      mem_iInter₂.mp hqv _ _
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    rw [Ultrafilter.eventually_mul]
    filter_upwards [Metric.tendsto_nhds.mp h₁ _ (half_pos hε)] with s hs
    obtain ⟨k,hk,he⟩ := D.compose j s
    have h₂ : Tendsto (D.evaluate l k) (r : Filter M) (𝓝 (D.target k)) :=
      mem_iInter₂.mp hrv _ _
    filter_upwards [Metric.tendsto_nhds.mp h₂ _ (half_pos hε)] with t ht
    rw [hk]
    rw [← he] at hs
    exact lt_of_le_of_lt (dist_triangle _ (D.target k) _) (by linarith)

theorem extract {p : Ultrafilter G} (hp : p*p = p) (hne : (D.admissible p).Nonempty) :
    ∃ q ∈ D.admissible p, q*q = q :=
  exists_idempotent_in_compact_subsemigroup Ultrafilter.continuous_mul_left _
    hne (D.closed p).isCompact fun _ hq _ hr => D.mul hp hq hr

end Tests
end Szemeredi.Stationary
