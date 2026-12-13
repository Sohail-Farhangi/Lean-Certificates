module
public import Szemeredi.Amenable
public import Mathlib.Analysis.Convex.Combination

/-! # Finite probability weights in a left amenable monoid

Separation takes place after embedding the finite signed measures into
the bounded functions on the unit ball of test functions. Evaluating
the separating functional on point masses gives the bounded functions
needed for the invariant-mean contradiction. The finite-support variation
calculation below retains all collisions under left multiplication.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction Classical
namespace Szemeredi.Amenable.Reiter

variable {S : Type*} [TopologicalSpace S]

abbrev Tests (S : Type*) [TopologicalSpace S] := {f : S →ᵇ ℝ // ∀ x, |f x| ≤ 1}
abbrev Dual (S : Type*) [TopologicalSpace S] := Tests S →ᵇ ℝ
def ev (s : S) : Dual S :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun u => u.val s)
    ((BoundedContinuousFunction.evalCLM ℝ s (β := ℝ)).continuous.comp continuous_subtype_val)
    1 (fun u => by rw [Real.norm_eq_abs]; exact u.prop s)

def spot (K : Finset S) (a : K) (x : S) : K → Dual S :=
  fun i => if a = i then ev x else 0

theorem spot_bound (K : Finset S) (a : K) (x : S) : ‖spot K a x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  unfold spot
  split
  · exact (BoundedContinuousFunction.norm_le zero_le_one).mpr
      fun f => by rw [Real.norm_eq_abs]; exact f.prop x
  rw [norm_zero]
  exact zero_le_one

variable [Monoid S] [DiscreteTopology S]

def difference (K : Finset S) (x : S) : K → Dual S :=
  fun i => ev (i.val*x) - ev x

omit [DiscreteTopology S] in
theorem difference_sum (K : Finset S) (x : S) :
    difference K x = ∑ i : K, (spot K i (i.val*x) - spot K i x) := by
  funext a
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [difference,spot]
  intro i _ hi
  simp [spot,hi]

def test (K : Finset S) (L : (K → Dual S) →L[ℝ] ℝ) (a : K) : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun x => L (spot K a x)) (‖L‖+‖L‖) fun x y => by
    rw [dist_eq_norm]
    have h (s : S) : ‖L (spot K a s)‖ ≤ ‖L‖ :=
      (L.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (spot_bound _ _ _))
    exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))

set_option maxHeartbeats 700000 in
theorem zero_in_hull (m : LeftMean S) (K : Finset S) :
    (0 : K → Dual S) ∈ closure (convexHull ℝ (range (difference K))) := by
  by_contra he
  obtain ⟨L,r,hl,hr⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull _ _).closure isClosed_closure he
  rw [map_zero] at hr
  let u (i : K) := tr i.val (test K L i) - test K L i
  have heq (x : S) : (∑ i, u i) x = L (difference K x) := by
    rw [difference_sum,map_sum]
    simp only [sum_apply,map_sub]
    rfl
  have h : m.M (∑ i, u i) ≤ m.M (BoundedContinuousFunction.const S r) := by
    apply m.mono
    intro x
    rw [heq]
    exact (hl _ (subset_closure (subset_convexHull ℝ _ (mem_range_self x)))).le
  rw [m.toMean.const_value,map_sum] at h
  simp only [u,map_sub,m.left,sub_self,Finset.sum_const_zero] at h
  exact hr.not_ge h

/-- Uniform error against tests in the closed unit ball. -/
theorem finite_dual (m : LeftMean S) (K : Finset S) {ε : ℝ} (he : 0 < ε) :
    ∃ (F : Finset S) (w : S → ℝ), (∀ s ∈ F, 0 ≤ w s) ∧ ∑ s ∈ F, w s = 1 ∧
      ∀ s ∈ K, ∀ f : S →ᵇ ℝ, (∀ x, |f x| ≤ 1) →
        |∑ t ∈ F, w t * (f (s*t) - f t)| < ε := by
  obtain ⟨u,hu,he'⟩ := Metric.mem_closure_iff.mp (zero_in_hull m K) _ he
  rw [dist_zero_left] at he'
  rw [convexHull_range_eq_exists_affineCombination] at hu
  obtain ⟨F,w,hw,hw',rfl⟩ := hu
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw'] at he'
  refine ⟨F,w,hw,hw',fun s hs f hf => ?_⟩
  let L : Dual S := (∑ t ∈ F, w t • difference K t) ⟨s,hs⟩
  have hL : ‖L‖ < ε := (norm_le_pi_norm _ _).trans_lt he'
  have h := (L.norm_coe_le_norm ⟨f,hf⟩).trans_lt hL
  simp only [L,Finset.sum_apply,sum_apply,Pi.smul_apply,
    smul_apply,smul_eq_mul,difference,sub_apply,
    Real.norm_eq_abs] at h
  exact h


structure Weight (S : Type*) where
  support : Finset S
  w : S → ℝ
  nonneg : ∀ x, 0 ≤ w x
  outside : ∀ x, x ∉ support → w x = 0
  total : ∑ x ∈ support, w x = 1

namespace Weight
variable (p : Weight S) (s : S)

def push (x : S) := ∑ t ∈ p.support, if s*t = x then p.w t else 0

def window := p.support ∪ p.support.image (s * ·)

def error := ∑ x ∈ p.window s, |p.push s x - p.w x|

omit [TopologicalSpace S] [DiscreteTopology S] in
theorem sum_push (f : S → ℝ) :
    ∑ x ∈ p.window s, p.push s x * f x = ∑ t ∈ p.support, p.w t * f (s*t) := by
  simp only [push,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hm : s*t ∈ p.window s :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
  rw [Finset.sum_eq_single_of_mem _ hm]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]

omit [TopologicalSpace S] [DiscreteTopology S] in
theorem sum_diff (f : S → ℝ) :
    ∑ x ∈ p.window s, (p.push s x - p.w x) * f x =
      ∑ t ∈ p.support, p.w t * (f (s*t)-f t) := by
  have h : ∑ x ∈ p.support, p.w x * f x = ∑ x ∈ p.window s, p.w x * f x :=
    Finset.sum_subset Finset.subset_union_left (fun x _ hx => by rw [p.outside _ hx,zero_mul])
  simp_rw [sub_mul,Finset.sum_sub_distrib,p.sum_push,mul_sub,Finset.sum_sub_distrib,h]

theorem sign_test :
    ∃ f : S →ᵇ ℝ, (∀ x, |f x| ≤ 1) ∧
      p.error s = ∑ t ∈ p.support, p.w t * (f (s*t) - f t) := by
  let r (x : S) : ℝ := if 0 ≤ p.push s x - p.w x then 1 else -1
  have hr (x : S) : |r x| ≤ 1 := by unfold r; split <;> simp
  let f := BoundedContinuousFunction.mkOfDiscrete r 2 (fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hr x,hr y]))
  refine ⟨f,hr,?_⟩
  rw [← p.sum_diff s f]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = _ * r x
  unfold r
  split
  · next h => rw [abs_of_nonneg h,mul_one]
  · next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]

end Weight

theorem finite (m : LeftMean S) (K : Finset S) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Weight S, ∀ s ∈ K, p.error s < ε := by
  obtain ⟨F,w,hw,ht,hb⟩ := finite_dual m K he
  let p : Weight S :=
    { support := F
      w := fun x => if x ∈ F then w x else 0
      nonneg := fun x => by split; exact hw _ ‹_›; exact le_rfl
      outside := fun x hx => by simp [hx]
      total := by simpa only [Finset.sum_ite_of_true fun _ hx => hx] using ht }
  refine ⟨p,fun s hs => ?_⟩
  obtain ⟨f,hf,hf'⟩ := p.sign_test s
  rw [hf']
  refine lt_of_le_of_lt ?_ (hb s hs f hf)
  apply le_trans _ (le_abs_self _)
  exact le_of_eq (Finset.sum_congr rfl fun t ht => by simp [p,ht])


theorem exhaustion (S : Type*) [Monoid S] [Countable S] :
    ∃ K : ℕ → Finset S, ∀ s, ∀ᶠ n in atTop, s ∈ K n := by
  obtain ⟨e,he⟩ := (Set.countable_univ (α := S)).exists_eq_range Set.univ_nonempty
  refine ⟨fun n => (Finset.range n).image e,fun s => ?_⟩
  obtain ⟨k,rfl⟩ := (show s ∈ Set.range e by rw [← he]; trivial)
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)

/-- The Reiter sequence in §2.3 for the noncancellative case as well. -/
theorem sequence [Countable S] (m : LeftMean S) :
    ∃ p : ℕ → Weight S, ∀ s, Tendsto (fun n => (p n).error s) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := exhaustion S
  choose p hp using fun n => finite m (K n) (show 0 < 1/((n:ℝ)+1) by positivity)
  refine ⟨p,fun s => ?_⟩
  apply squeeze_zero' _ _ tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  filter_upwards [hK s] with n hn
  exact (hp n s hn).le

end Szemeredi.Amenable.Reiter
