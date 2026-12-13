module

public import Szemeredi.Moments
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
open scoped ENNReal
namespace Szemeredi.Moments.Sections

variable {Ω T I : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {τ : Measure T} [IsProbabilityMeasure τ]


/-! ## Local products of sections

A section takes values in the subspace of L¹ given by the pointwise unit
bound. Integration of a finite product is continuous on this subspace.
This permits a closed-relation argument under singular couplings. -/

abbrev Vec (τ : Measure T) := {a : Lp ℝ 1 τ // ∀ᵐ t ∂τ, ‖a t‖ ≤ 1}

omit [IsProbabilityMeasure τ] in
theorem prod_bound (s : Finset I) {a : I → ℝ} (ha : ∀ i, ‖a i‖ ≤ 1) :
    ‖∏ i ∈ s, a i‖ ≤ 1 := by
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => ha i)

omit [IsProbabilityMeasure τ] in
theorem prod_change (s : Finset I) {a b : I → ℝ}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    let u := ∏ i ∈ s, a i
    let v := ∏ i ∈ s, b i
    have he : a i * u - b i * v = (a i - b i) * u + b i * (u-v) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (prod_bound s ha))
      ((mul_le_of_le_one_left (norm_nonneg _) (hb i)).trans ih)

variable [Fintype I]

def avg (τ : Measure T) (a : I → Vec τ) : ℝ := ∫ t, ∏ i, (a i).val t ∂τ

omit [Fintype I] in
theorem prod_meas (s : Finset I) {f : I → Ω → ℝ} (h : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact measurable_const
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i).mul ih

theorem prod_integrable (a : I → Vec τ) :
    Integrable (fun t => ∏ i, (a i).val t) τ := by
  refine Integrable.of_bound (prod_meas _ (fun i =>
    (Lp.stronglyMeasurable (a i).val).measurable)).aestronglyMeasurable 1 ?_
  filter_upwards [ae_all_iff.mpr fun i => (a i).property] with t ht
  exact prod_bound _ ht

theorem avg_change (a b : I → Vec τ) :
    dist (avg τ a) (avg τ b) ≤ ∑ i, dist (a i) (b i) := by
  have hi (i : I) : Integrable (fun t => ‖(a i).val t - (b i).val t‖) τ :=
    (((Lp.memLp (a i).val).integrable le_rfl).sub
      ((Lp.memLp (b i).val).integrable le_rfl)).norm
  rw [dist_eq_norm, avg, avg, ← integral_sub (prod_integrable _) (prod_integrable _)]
  apply (norm_integral_le_integral_norm _).trans
  have he (i : I) : dist (a i) (b i) = ∫ t, ‖(a i).val t - (b i).val t‖ ∂τ := by
    rw [Subtype.dist_eq, L1.dist_eq_integral_dist]
    simp only [dist_eq_norm]
  simp_rw [he]
  rw [← integral_finsetSum _ fun i _ => hi i]
  apply integral_mono_ae ((prod_integrable a).sub (prod_integrable b)).norm
    (integrable_finsetSum _ fun i _ => hi i)
  filter_upwards [ae_all_iff.mpr fun i => (a i).property,
    ae_all_iff.mpr fun i => (b i).property] with t ht ht'
  exact prod_change _ ht ht'

theorem avg_continuous : Continuous (avg (I := I) τ) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Tendsto (fun b : I → Vec τ => ∑ i, dist (b i) (a i)) (𝓝 a) (𝓝 0) := by
    simpa using (show Continuous (fun b : I → Vec τ => ∑ i, dist (b i) (a i)) by
      fun_prop).continuousAt (x := a) |>.tendsto
  exact squeeze_zero (fun _ => dist_nonneg) (fun b => avg_change b a) ht

variable (τ) {f : Ω × T → ℝ} (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1)
include hf hb in
theorem mem (x : Ω) : MemLp (fun t => f (x,t)) 1 τ :=
  MemLp.of_bound (hf.comp measurable_prodMk_left).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => hb _)

def encode (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) (x : Ω) : Vec τ :=
  ⟨(mem τ hf hb x).toLp _, by
    filter_upwards [(mem τ hf hb x).coeFn_toLp] with t ht
    rw [ht]
    exact hb _⟩

theorem encode_ae (x : Ω) : (encode τ hf hb x).val =ᵐ[τ] fun t => f (x,t) :=
  (mem τ hf hb x).coeFn_toLp

variable [CountablyGenerated T]

theorem vec_second : SecondCountableTopology (Vec τ) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : SecondCountableTopology (Lp ℝ 1 τ) := inferInstance
  infer_instance

theorem encode_meas : @Measurable Ω (Vec τ) inferInstance (borel (Vec τ)) (encode τ hf hb) := by
  have : SecondCountableTopology (Vec τ) := vec_second τ
  let _ : MeasurableSpace (Vec τ) := borel (Vec τ)
  have : BorelSpace (Vec τ) := ⟨rfl⟩
  have hd (a : Vec τ) : Measurable (fun x => dist (encode τ hf hb x) a) := by
    have he (x : Ω) : dist (encode τ hf hb x) a = ∫ t, dist (f (x,t)) (a.val t) ∂τ := by
      rw [Subtype.dist_eq, L1.dist_eq_integral_dist]
      apply integral_congr_ae
      filter_upwards [encode_ae τ hf hb x] with t ht
      rw [ht]
    simp_rw [he]
    exact (hf.dist ((Lp.stronglyMeasurable a.val).measurable.comp measurable_snd)
      ).stronglyMeasurable.integral_prod_right'.measurable
  refine measurable_of_isOpen fun S hS => ?_
  choose δ hδ hsub using fun a : S => Metric.isOpen_iff.mp hS a.val a.property
  let b := fun a : S => Metric.ball a.val (δ a)
  obtain ⟨F, hc, he⟩ := isOpen_iUnion_countable b fun _ => Metric.isOpen_ball
  have hs : S = ⋃ i ∈ F, b i := by
    rw [he]
    exact subset_antisymm
      (by
        intro a ha
        apply mem_iUnion.mpr
        exact ⟨⟨a,ha⟩, Metric.mem_ball_self (hδ _)⟩)
      (iUnion_subset hsub)
  rw [hs, preimage_iUnion₂]
  exact MeasurableSet.biUnion hc fun i _ => measurableSet_lt (hd i.val) measurable_const

end Szemeredi.Moments.Sections
