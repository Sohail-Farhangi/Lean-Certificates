module

public import Szemeredi.Correspondence
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction CompactlySupported
namespace Szemeredi
namespace Amenable
variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S]

/-- On the discrete monoid the bounded continuous functions are precisely
the bounded functions. -/
def tr (a : S) (f : S →ᵇ ℝ) : S →ᵇ ℝ :=
  f.compContinuous ⟨fun t => a * t, continuous_of_discreteTopology⟩

theorem tr_apply (a : S) (f : S →ᵇ ℝ) (t : S) : tr a f t = f (a * t) := rfl

structure Mean (S : Type*) [TopologicalSpace S] where
  M : (S →ᵇ ℝ) →ₗ[ℝ] ℝ
  normed : M 1 = 1
  mono : ∀ f g, (∀ x, f x ≤ g x) → M f ≤ M g

/-- A positive normalized left invariant linear functional. -/
structure LeftMean (S : Type*) [Monoid S] [TopologicalSpace S] [DiscreteTopology S]
    extends Mean S where
  left : ∀ a f, M (tr a f) = M f

def ind (B : Set S) : S →ᵇ ℝ := by
  classical
  exact BoundedContinuousFunction.mkOfDiscrete (B.indicator 1) 1 (by
    intro x y
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx,hy])

omit [Monoid S] in
theorem ind_apply (B : Set S) (s : S) : ind B s = B.indicator (1 : S → ℝ) s := rfl

def upperBanach (B : Set S) : ℝ :=
  sSup (Set.range fun m : LeftMean S => m.M (ind B))

theorem le_upperBanach (m : LeftMean S) (B : Set S) : m.M (ind B) ≤ upperBanach B := by
  refine le_csSup ⟨1,?_⟩ (mem_range_self m)
  rintro _ ⟨n,rfl⟩
  exact (n.mono _ 1 (by
    intro x
    by_cases hx : x ∈ B <;> simp [ind_apply,hx])).trans n.normed.le

omit [TopologicalSpace S] [DiscreteTopology S] in
def point (B : Set S) : hull B :=
  ⟨B.boolIndicator,fun F hF =>
    ⟨1, fun a ha => by rw [mul_one]; exact (B.mem_iff_boolIndicator a).mpr (hF a ha)⟩⟩

/-- Pull a continuous function on the hull back to the orbit of B. -/
def sample (B : Set S) (f : hull B →C_c ℝ) : S →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact f.toContinuousMap).compContinuous
    ⟨fun a => shift B a (point B),continuous_of_discreteTopology⟩

theorem sample_apply (B : Set S) (f : hull B →C_c ℝ) (a : S) :
    sample B f a = f (shift B a (point B)) := rfl

def hullFunctional (m : LeftMean S) (B : Set S) : (hull B →C_c ℝ) →ₚ[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun f => m.M (sample B f)
      map_add' := fun f g => by
        rw [← map_add]
        rfl
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [← map_smul]
        rfl }
  monotone' := fun _ _ h => m.mono _ _ fun s => h (shift B s (point B))

variable [Countable S]

/-- Riesz representation on the compact hull sends a left invariant mean
to an invariant probability with exactly its original mass on B. -/
theorem leftMean_le_dmp (m : LeftMean S) (B : Set S) : m.M (ind B) ≤ dmp B := by
  let μ := RealRMK.rieszMeasure (hullFunctional m B)
  have hint (f : hull B → ℝ) (hf : Continuous f) :
      (∫ x, f x ∂μ) = m.M (sample B ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace f⟩) :=
    RealRMK.integral_rieszMeasure (hullFunctional m B)
      ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace f⟩
  have hμ : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff_real]
    have h := hint (fun _ => 1) continuous_const
    rw [integral_const, smul_eq_mul, mul_one] at h
    exact h.trans m.normed
  let ν : ProbabilityMeasure (hull B) := ⟨μ,hμ⟩
  have hi : Invariant ν := by
    intro a
    have hh := continuous_shift B a
    refine ⟨hh.measurable,?_⟩
    change μ.map (shift B a) = μ
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hf : Continuous (⇑f) := f.toContinuousMap.continuous
    rw [integral_map (f := ⇑f) hh.measurable.aemeasurable hf.aestronglyMeasurable]
    rw [hint (fun x => f (shift B a x)) (hf.comp hh),hint (⇑f) hf]
    refine Eq.trans ?_ (m.left a (sample B f))
    apply congrArg m.M
    ext t
    change f (shift B a (shift B t (point B))) = f (shift B (a * t) (point B))
    rw [shift_mul]
  have hm : (ν : Measure (hull B)).real (hit B) = m.M (ind B) := by
    change μ.real (hit B) = _
    rw [← integral_indicator_one (hit_clopen B).isClosed.measurableSet,
      hint ((hit B).indicator 1) ((hit_clopen B).continuous_indicator continuous_const)]
    apply congrArg m.M
    ext t
    rw [sample_apply,ind_apply]
    have he : shift B t (point B) ∈ hit B ↔ t ∈ B := by
      change B.boolIndicator (1*t) = true ↔ _
      rw [one_mul]
      exact (B.mem_iff_boolIndicator t).symm
    change (hit B).indicator (1 : hull B → ℝ) (shift B t (point B)) = _
    by_cases ht : t ∈ B
    · simp [ht,he.mpr ht]
    · simp [ht,mt he.mp ht]
  exact hm.ge.trans (le_dmp ν hi)

omit [Countable S] [Monoid S] [DiscreteTopology S] in
theorem Mean.const_value (m : Mean S) (d : ℝ) : m.M (BoundedContinuousFunction.const S d) = d := by
  have h : BoundedContinuousFunction.const S d = d • (1 : S →ᵇ ℝ) := by
    ext
    simp
  rw [h,map_smul,smul_eq_mul,m.normed,mul_one]

omit [Countable S] [Monoid S] [DiscreteTopology S] in
theorem Mean.bound (m : Mean S) (f : S →ᵇ ℝ) : |m.M f| ≤ ‖f‖ := by
  have h (x : S) : |f x| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x
  apply abs_le.mpr
  exact ⟨(m.const_value (-‖f‖)).ge.trans (m.mono _ _ fun x => (abs_le.mp (h x)).1),
    (m.mono _ _ fun x => (abs_le.mp (h x)).2).trans (m.const_value ‖f‖).le⟩

/-- Average the right-hand variable first, then use the left invariant mean.
The resulting functional is left invariant even when the inner one is not. -/
def smooth (q : Mean S) (f : S →ᵇ ℝ) : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun a => q.M (tr a f)) (‖f‖+‖f‖) (by
    intro a b
    have h (u : S) : |q.M (tr u f)| ≤ ‖f‖ := by
      have he (x : S) : |tr u f x| ≤ ‖f‖ := by
        simpa only [Real.norm_eq_abs, tr_apply] using f.norm_coe_le_norm (u*x)
      exact abs_le.mpr ⟨(q.const_value (-‖f‖)).ge.trans
        (q.mono _ _ fun x => (abs_le.mp (he x)).1),
        (q.mono _ _ fun x => (abs_le.mp (he x)).2).trans (q.const_value ‖f‖).le⟩
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (h a) (h b)))

omit [Countable S] in
theorem smooth_apply (q : Mean S) (f : S →ᵇ ℝ) (a : S) :
    smooth q f a = q.M (tr a f) := rfl

def convolve (m : LeftMean S) (q : Mean S) : LeftMean S where
  M :=
    { toFun := fun f => m.M (smooth q f)
      map_add' := by
        intro f g
        rw [← map_add]
        apply congrArg m.M
        ext a
        change q.M (tr a (f + g)) = q.M (tr a f) + q.M (tr a g)
        rw [← map_add]
        rfl
      map_smul' := by
        intro d f
        simp only [RingHom.id_apply]
        rw [← map_smul]
        apply congrArg m.M
        ext a
        change q.M (tr a (d • f)) = d • q.M (tr a f)
        rw [← map_smul]
        rfl }
  normed := by
    have h : smooth q 1 = 1 := by
      ext a
      exact q.normed
    exact (congrArg m.M h).trans m.normed
  mono := fun _ _ h => m.mono _ _ fun a => q.mono _ _ fun t => h (a*t)
  left := fun a f => by
    refine Eq.trans ?_ (m.left a (smooth q f))
    apply congrArg m.M
    ext t
    change q.M (tr t (tr a f)) = q.M (tr (a*t) f)
    apply congrArg q.M
    ext u
    simp only [tr_apply,mul_assoc]

omit [Monoid S] [Countable S] [DiscreteTopology S] in
theorem ultralimit_means {ι : Type*} (q : ι → Mean S) (p : Ultrafilter ι) :
    ∃ r : Mean S, ∀ f, Tendsto (fun i => (q i).M f) p (𝓝 (r.M f)) := by
  have h (f : S →ᵇ ℝ) : ∃ a, Tendsto (fun i => (q i).M f) p (𝓝 a) := by
    let g (i : ι) := (q i).M f
    have hb : (↑(p.map g) : Filter ℝ) ≤ 𝓟 (Icc (-‖f‖) ‖f‖) := by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      exact Eventually.of_forall fun i => abs_le.mp ((q i).bound f)
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ hb
    rw [Ultrafilter.coe_map] at ha
    exact ⟨a,ha⟩
  choose L hL using h
  let r : Mean S := {
    M :=
      { toFun := L
        map_add' := fun f g =>
          tendsto_nhds_unique_of_eventuallyEq (hL _) ((hL f).add (hL g))
            (Eventually.of_forall fun i => map_add (q i).M f g)
        map_smul' := fun c f =>
          tendsto_nhds_unique_of_eventuallyEq (hL _) (tendsto_const_nhds.smul (hL f))
            (Eventually.of_forall fun i => map_smul (q i).M c f) }
    normed := tendsto_nhds_unique_of_eventuallyEq (hL _) tendsto_const_nhds
      (Eventually.of_forall fun i => (q i).normed)
    mono := fun f g hfg =>
      le_of_tendsto_of_tendsto' (hL f) (hL g) fun i => (q i).mono _ _ hfg }
  exact ⟨r,hL⟩

omit [Countable S] [DiscreteTopology S] in
/-- Pick a witness for a finite list of coordinates. It depends only on the
finite restriction of the binary configuration, so is continuous. -/
theorem select_witness (B : Set S) (F : Finset S) :
    ∃ w : hull B → S, Continuous w ∧
      ∀ x, ∀ a ∈ F, x.val a = true → a * w x ∈ B := by
  classical
  let π (x : hull B) : ↥F → Bool := fun a => x.val a.val
  have hπ : Continuous π := continuous_pi fun a =>
    (continuous_apply a.val).comp continuous_subtype_val
  have good (v : ↥F → Bool) : ∃ t : S, ∀ x, π x = v →
      ∀ a ∈ F, x.val a = true → a*t ∈ B := by
    by_cases hv : v ∈ Set.range π
    · obtain ⟨y,rfl⟩ := hv
      obtain ⟨t,ht⟩ := y.property (F.filter fun a => y.val a = true)
        (fun _ ha => (Finset.mem_filter.mp ha).2)
      refine ⟨t,fun x hx a ha hxa => ht _ (Finset.mem_filter.mpr ⟨ha,?_⟩)⟩
      exact (congrFun hx ⟨a,ha⟩).symm.trans hxa
    · exact ⟨1,fun x hx => (hv ⟨x,hx⟩).elim⟩
  choose w hw using good
  have hwc : Continuous w := continuous_of_discreteTopology
  exact ⟨w ∘ π,hwc.comp hπ,fun x => hw (π x) x rfl⟩

/-- Integrate a function on the monoid against a finite-window witness law. -/
theorem witness_mean {B : Set S} (μ : ProbabilityMeasure (hull B)) (hi : Invariant μ)
    (F : Finset S) :
    ∃ q : Mean S, ∀ a ∈ F, (μ : Measure (hull B)).real (hit B) ≤ q.M (tr a (ind B)) := by
  obtain ⟨w, hw, he⟩ := select_witness B F
  let ν : Measure (hull B) := μ
  have hint (f : S →ᵇ ℝ) : Integrable (fun x => f (w x)) ν :=
    (f.continuous.comp hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let q : Mean S := {
    M :=
      { toFun := fun f => ∫ x, f (w x) ∂ν
        map_add' := fun f g => integral_add (hint f) (hint g)
        map_smul' := fun d f => integral_const_mul d (fun x => f (w x)) }
    normed := by
      change (∫ _ : hull B, (1 : ℝ) ∂ν) = 1
      rw [integral_const,probReal_univ,one_smul]
    mono := fun f g hfg => integral_mono (hint f) (hint g) (fun x => hfg (w x)) }
  refine ⟨q,?_⟩
  intro a ha
  have hset : MeasurableSet {x : hull B | x.val a = true} :=
    ((continuous_apply a).comp continuous_subtype_val).measurable (measurableSet_singleton _)
  rw [← marginal hi a, ← integral_indicator_one hset]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hset) (hint (tr a (ind B)))
  intro x
  change {x : hull B | x.val a = true}.indicator 1 x ≤ ind B (a * w x)
  by_cases hx : x.val a = true
  · simp [hx,ind_apply,he x a ha hx]
  · by_cases hax : a * w x ∈ B <;> simp [hx,ind_apply,hax]

/-- Uniform domination of all left-translate masses, without amenability. -/
theorem dominating_mean (B : Set S) :
    ∃ q : Mean S, ∀ a : S, dmp B ≤ q.M (tr a (ind B)) := by
  classical
  obtain ⟨μ,hi,he,_⟩ := attaining B
  choose q hq using witness_mean μ hi
  let p := Ultrafilter.of (atTop : Filter (Finset S))
  obtain ⟨r,hr⟩ := ultralimit_means q p
  refine ⟨r,fun a => ge_of_tendsto (hr _) ?_⟩
  have ha : ∀ᶠ F : Finset S in p, {a} ≤ F :=
    (eventually_ge_atTop {a}).filter_mono (Ultrafilter.of_le _)
  filter_upwards [ha] with F hF
  rw [← he]
  exact hq F a (hF (Finset.mem_singleton_self a))

/-- A witness mean followed by any left invariant mean lifts the maximizing
hull marginal to the monoid. This bypasses the choice of Reiter weights. -/
theorem optimal_leftMean (m : LeftMean S) (B : Set S) :
    ∃ m' : LeftMean S, m'.M (ind B) = dmp B := by
  obtain ⟨q,hq⟩ := dominating_mean B
  refine ⟨convolve m q,le_antisymm (leftMean_le_dmp _ _) ?_⟩
  exact (m.toMean.const_value (dmp B)).ge.trans (m.mono _ _ hq)

/-- Agreement with left upper Banach density, in the invariant-mean definition.
No cancellation is assumed. -/
theorem dmp_eq_upperBanach (ha : Nonempty (LeftMean S)) (B : Set S) :
    dmp B = upperBanach B := by
  obtain ⟨m⟩ := ha
  obtain ⟨m',hm'⟩ := optimal_leftMean m B
  refine le_antisymm (hm'.ge.trans (le_upperBanach m' B)) ?_
  apply csSup_le ⟨_,mem_range_self m⟩
  rintro _ ⟨n,rfl⟩
  exact leftMean_le_dmp n B

/-- The left amenable direction of the subadditivity dichotomy. -/
theorem dmp_subadditive (ha : Nonempty (LeftMean S)) (B D : Set S) :
    dmp (B ∪ D) ≤ dmp B + dmp D := by
  obtain ⟨m⟩ := ha
  obtain ⟨m',hm⟩ := optimal_leftMean m (B ∪ D)
  have h : m'.M (ind (B ∪ D)) ≤ m'.M (ind B + ind D) := by
    apply m'.mono
    intro s
    by_cases hs : s ∈ B <;> by_cases ht : s ∈ D <;>
      simp [ind_apply,hs,ht]
  rw [map_add,hm] at h
  exact h.trans (add_le_add (leftMean_le_dmp m' _) (leftMean_le_dmp m' _))

end Amenable
end Szemeredi
