module
public import Szemeredi.Reiter

/-! # Optimizing Reiter weights by right translation

Pushforwards sum weights at collisions. The left translation defect cannot
increase under the right pushforward, even without right cancellation.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction Classical
namespace Szemeredi.Amenable.Reiter
namespace Weight
variable {S : Type*} [Monoid S] (p : Weight S) (s : S)

def pushed (t x : S) : ℝ := ∑ y ∈ p.support, if y*t = x then p.w y else 0

theorem pushed_sum (t : S) (f : S → ℝ) :
    ∑ x ∈ p.support.image (· * t), p.pushed t x * f x =
      ∑ y ∈ p.support, p.w y * f (y*t) := by
  simp only [pushed,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_eq_single_of_mem (y*t) (Finset.mem_image_of_mem (· * t) hy)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]

def right (t : S) : Weight S where
  support := p.support.image (· * t)
  w := p.pushed t
  nonneg x := Finset.sum_nonneg fun y _ => by
    split
    · exact p.nonneg y
    exact le_rfl
  outside x hx := Finset.sum_eq_zero fun y hy => ite_eq_right fun he =>
    hx (Finset.mem_image.mpr ⟨y,hy,he⟩)
  total := by simpa only [mul_one,p.total] using p.pushed_sum t (fun _ => 1)

theorem right_sum (t : S) (f : S → ℝ) :
    ∑ x ∈ (p.right t).support, (p.right t).w x * f x =
      ∑ y ∈ p.support, p.w y * f (y*t) := p.pushed_sum t f

theorem error_nonneg : 0 ≤ p.error s :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem defect (f : S → ℝ) {K : ℝ} (hf : ∀ x, |f x| ≤ K) :
    |∑ y ∈ p.support, p.w y * (f (s*y) - f y)| ≤ p.error s * K := by
  rw [← p.sum_diff s f,error,Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)

variable [TopologicalSpace S] [DiscreteTopology S]

theorem right_error (t : S) : (p.right t).error s ≤ p.error s := by
  obtain ⟨f,hf,he⟩ := (p.right t).sign_test s
  rw [he,p.right_sum t (fun x => f (s*x)-f x)]

  have h := p.defect s (fun x => f (x*t)) (fun x => hf _)
  simp only [mul_assoc,mul_one] at h
  exact (le_abs_self _).trans h

def mean : Mean S where
  M := {
    toFun f := ∑ x ∈ p.support, p.w x * f x
    map_add' := fun f g => by simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c f => by simp [smul_eq_mul, Finset.mul_sum,mul_left_comm] }
  normed := by simp [p.total]
  mono f g h := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

theorem mean_bound (f : S →ᵇ ℝ) :
    ‖p.mean.M (tr s f) - p.mean.M f‖ ≤ p.error s * ‖f‖ := by
  change ‖(∑ x ∈ p.support, p.w x * f (s*x)) - ∑ x ∈ p.support, p.w x * f x‖ ≤ _
  rw [Real.norm_eq_abs,← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact p.defect s _ (fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x)

variable [Countable S]

/-- For an arbitrary finite probability weight, a single right translate
captures the entire hereditary hull density. -/
theorem choose_right (B : Set S) : ∃ t, dmp B ≤ (p.right t).mean.M (ind B) := by
  let f := ∑ s ∈ p.support, p.w s • tr s (ind B)
  have hfe (t : S) : f t = ∑ s ∈ p.support, p.w s * ind B (s*t) := by
    unfold f
    rw [sum_apply]
    rfl
  let V := p.support.powerset.image fun K => ∑ x ∈ K, p.w x
  let W := V.filter (· ∈ Set.range f)
  have hw (t : S) : f t ∈ W := by
    refine Finset.mem_filter.mpr ⟨?_,mem_range_self t⟩
    refine Finset.mem_image.mpr ⟨p.support.filter (fun s => s*t ∈ B),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    simp only [hfe,Finset.sum_filter,ind_apply,Set.indicator_apply,Pi.one_apply,
      mul_ite,mul_one,mul_zero]
  have hn : W.Nonempty := ⟨_,hw 1⟩
  obtain ⟨t,ht⟩ := (Finset.mem_filter.mp (W.max'_mem hn)).2
  obtain ⟨q,hq⟩ := dominating_mean B
  have hl : dmp B ≤ q.M f := by
    unfold f
    rw [map_sum]
    have hh := Finset.sum_le_sum (s := p.support) fun s _ =>
      mul_le_mul_of_nonneg_left (hq s) (p.nonneg s)
    simpa only [map_smul,smul_eq_mul,← Finset.sum_mul,p.total,one_mul] using hh
  refine ⟨t,hl.trans ?_⟩
  have hh := q.mono f (BoundedContinuousFunction.const S (W.max' hn)) fun x =>
    Finset.le_max' _ _ (hw x)
  rw [q.const_value,← ht,hfe,← p.right_sum t (ind B)] at hh
  exact hh

end Weight

variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S] [Countable S]

theorem optimizing_sequence (m : LeftMean S) (B : Set S) :
    ∃ p : ℕ → Weight S, (∀ n, dmp B ≤ (p n).mean.M (ind B)) ∧
      ∀ s, Tendsto (fun n => (p n).error s) atTop (𝓝 0) := by
  obtain ⟨p,hp⟩ := sequence m
  choose t ht using fun n => (p n).choose_right B
  exact ⟨fun n => (p n).right (t n),ht,fun s => squeeze_zero
    (fun _ => Weight.error_nonneg _ _) (fun n => (p n).right_error _ _) (hp s)⟩

omit [Countable S] in
theorem limit_mean (p : ℕ → Weight S)
    (hp : ∀ s, Tendsto (fun n => (p n).error s) atTop (𝓝 0)) :
    ∃ q : LeftMean S, ∀ f : S →ᵇ ℝ,
      Tendsto (fun n => (p n).mean.M f) (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (q.M f)) := by
  obtain ⟨q,hq⟩ := ultralimit_means (fun n => (p n).mean) (Ultrafilter.of atTop)
  refine ⟨⟨q, fun s f => ?_⟩,hq⟩
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique ((hq (tr s f)).sub (hq f))
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have ht := (hp s).mul_const ‖f‖
  rw [zero_mul] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (p n).mean_bound _ _) ht

/-- The translated finite weights in the proof of §2.3 yield a maximizing
left invariant mean as a weak-* cluster point. -/
theorem optimized_limit (m : LeftMean S) (B : Set S) :
    ∃ (p : ℕ → Weight S) (q : LeftMean S), (∀ n, dmp B ≤ (p n).mean.M (ind B)) ∧
      (∀ s, Tendsto (fun n => (p n).error s) atTop (𝓝 0)) ∧
      (∀ f : S →ᵇ ℝ, Tendsto (fun n => (p n).mean.M f)
        (Ultrafilter.of (atTop : Filter ℕ)) (𝓝 (q.M f))) ∧ q.M (ind B) = dmp B := by
  obtain ⟨p,hb,hp⟩ := optimizing_sequence m B
  obtain ⟨q,hq⟩ := limit_mean p hp
  exact ⟨p,q,hb,hp,hq,le_antisymm (leftMean_le_dmp _ _)
    (ge_of_tendsto (hq _) (Eventually.of_forall hb))⟩

end Szemeredi.Amenable.Reiter
