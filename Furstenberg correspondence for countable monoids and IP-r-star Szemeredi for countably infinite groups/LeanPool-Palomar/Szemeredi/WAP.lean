module
public import Szemeredi.Amenable
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction CompactlySupported
namespace Szemeredi.Amenable
variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S]

/-!
# Comparison with weakly almost periodic content

We take Grothendieck's iterated-limit formulation for a real WAP function.
Means are represented by means on all bounded functions whose restriction
to the WAP functions is invariant. No invariance on general bounded
functions is assumed.
-/

section Limits
variable {α : Type*}

def bLim (g : α → ℝ) (p : Ultrafilter α) : ℝ := limUnder p g

theorem bLim_of_tendsto {g : α → ℝ} {p : Ultrafilter α} {r : ℝ}
    (h : Tendsto g p (𝓝 r)) : bLim g p = r := h.limUnder_eq

theorem tendsto_bLim {g : α → ℝ} {r : ℝ} (h : ∀ a, ‖g a‖ ≤ r) (p : Ultrafilter α) :
    Tendsto g p (𝓝 (bLim g p)) := by
  have hg : (↑(p.map g) : Filter ℝ) ≤ 𝓟 (Icc (-r) r) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact Eventually.of_forall fun i => abs_le.mp (by simpa only [Real.norm_eq_abs] using h i)
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ hg
  rw [Ultrafilter.coe_map] at hc
  rw [bLim_of_tendsto (show Tendsto g p (𝓝 c) from hc)]
  exact hc

theorem bLim_norm {g : α → ℝ} {r : ℝ} (h : ∀ a, ‖g a‖ ≤ r) (p : Ultrafilter α) :
    ‖bLim g p‖ ≤ r := le_of_tendsto (tendsto_bLim h p).norm (Eventually.of_forall h)

theorem continuous_bLim {g : α → ℝ} {r : ℝ} (h : ∀ a, ‖g a‖ ≤ r) :
    Continuous (bLim g) := by
  let f (a : α) : Icc (-r) r := ⟨g a,abs_le.mp (by simpa only [Real.norm_eq_abs] using h a)⟩
  have he : bLim g = fun p => (Ultrafilter.extend f p).val := by
    funext p
    apply bLim_of_tendsto
    have ht := (ultrafilter_extend_eq_iff (f := f) (b := p)).mp rfl
    rw [Ultrafilter.coe_map] at ht
    exact continuous_subtype_val.continuousAt.tendsto.comp
      (show Tendsto f p (𝓝 (Ultrafilter.extend f p)) from ht)
  rw [he]
  exact continuous_subtype_val.comp (continuous_ultrafilter_extend f)

@[simp] theorem bLim_pure (g : α → ℝ) (a : α) : bLim g (pure a) = g a :=
  bLim_of_tendsto (tendsto_pure_nhds _ _)

end Limits

/-- The double-limit criterion. Both iterated limits exist by boundedness. -/
def WAP (f : S →ᵇ ℝ) : Prop :=
  ∀ p q : Ultrafilter S, bLim (fun s => bLim (fun t => f (s*t)) q) p =
    bLim (fun t => bLim (fun s => f (s*t)) p) q

def rightTr (a : S) (f : S →ᵇ ℝ) : S →ᵇ ℝ :=
  f.compContinuous ⟨fun t => t * a, continuous_of_discreteTopology⟩

def WAPInvariant (m : Mean S) : Prop :=
  ∀ f : S →ᵇ ℝ, WAP f → ∀ a, m.M (tr a f) = m.M f ∧ m.M (rightTr a f) = m.M f

def lowerWAP (m : Mean S) (B : Set S) : ℝ :=
  sSup {d | ∃ f : S →ᵇ ℝ, WAP f ∧ (∀ x, f x ≤ ind B x) ∧ m.M f = d}

def upperWAP (m : Mean S) (B : Set S) : ℝ :=
  sInf {d | ∃ f : S →ᵇ ℝ, WAP f ∧ (∀ x, ind B x ≤ f x) ∧ m.M f = d}

section Charts
variable {α : Type*}

/-- The two compact charts for a bounded matrix, one from each direction. -/
def chart (f : α → α → ℝ) : Set (α → ℝ) :=
  range (fun p : Ultrafilter α => fun i => bLim (f i) p)

def chartProj (f : α → α → ℝ) : Ultrafilter α → chart f :=
  rangeFactorization (fun p : Ultrafilter α => fun i => bLim (f i) p)

def chartPoint (f : α → α → ℝ) (t : α) : chart f := chartProj f (pure t)

theorem chartPoint_val (f : α → α → ℝ) (t s : α) : (chartPoint f t).val s = f s t :=
  bLim_pure _ _

variable {f : α → α → ℝ} {r : ℝ} (hf : ∀ i j, ‖f i j‖ ≤ r)

include hf in
theorem chartProj_continuous : Continuous (chartProj f) :=
  (continuous_pi fun i => continuous_bLim (hf i)).subtype_mk _

include hf in
theorem chart_compact : CompactSpace (chart f) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_pi fun i => continuous_bLim (hf i)))

include hf in
theorem chart_dense : DenseRange (chartPoint f) :=
  (show Function.Surjective (chartProj f) from Set.rangeFactorization_surjective).denseRange.comp
    denseRange_pure (chartProj_continuous hf)

include hf in
theorem chart_bound (v : chart f) (s : α) : ‖v.val s‖ ≤ r := by
  obtain ⟨p,hp⟩ := v.property
  rw [← hp]
  exact bLim_norm (hf s) p

include hf in
theorem chart_quotient : Topology.IsQuotientMap (chartProj f) :=
  (chartProj_continuous hf).isClosedMap.isQuotientMap
    (chartProj_continuous hf) Set.rangeFactorization_surjective

theorem coord_continuous (a : α) : Continuous (fun x : chart f => x.val a) :=
  (continuous_apply a).comp continuous_subtype_val

end Charts

omit [Monoid S] [TopologicalSpace S] [DiscreteTopology S] in
theorem tendsto_extend {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (v : S → X) (p : Ultrafilter S) : Tendsto v p (𝓝 (Ultrafilter.extend v p)) := by
  have h := (ultrafilter_extend_eq_iff (f := v) (b := p)).mp rfl
  rw [Ultrafilter.coe_map] at h
  exact h

omit [DiscreteTopology S] in
theorem WAP.orbit {f : S →ᵇ ℝ} (hf : WAP f)
    (u : chart (fun s t => f (s*t)) → ℝ) (hu : Continuous u)
    {g : S →ᵇ ℝ} (hg : ∀ t : S, g t = u (chartPoint (fun s t => f (s*t)) t)) : WAP g := by
  intro p q
  let A := fun s t : S => f (s*t)
  have hb (s t : S) : ‖A s t‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  have : CompactSpace (chart A) := chart_compact hb
  let v (s t : S) := chartPoint A (s*t)
  let yr (s : S) := Ultrafilter.extend (v s) q
  let yl (t : S) := Ultrafilter.extend (fun s => v s t) p
  have he : Ultrafilter.extend yr p = Ultrafilter.extend yl q := by
    apply Subtype.ext
    funext i
    have hR (s : S) : (yr s).val i = bLim (fun t => f (i*s*t)) q := by
      symm
      apply bLim_of_tendsto
      have ht := ((coord_continuous (f := A) i).tendsto _).comp (tendsto_extend (v s) q)
      simpa only [Function.comp_def,v,chartPoint_val,A,mul_assoc] using ht
    have hL (t : S) : (yl t).val i = bLim (fun s => f (i*s*t)) p := by
      symm
      apply bLim_of_tendsto
      have ht := ((coord_continuous (f := A) i).tendsto _).comp
        (tendsto_extend (fun s => v s t) p)
      simpa only [Function.comp_def,v,chartPoint_val,A,mul_assoc] using ht
    have hcomm := hf (p.map (fun s => i*s)) q
    have maplim (b : S → ℝ) :
        bLim b (p.map (fun s => i*s)) = bLim (fun s => b (i*s)) p := by
      unfold bLim limUnder
      rw [Ultrafilter.coe_map, Filter.map_map]
      rfl
    simp only [maplim] at hcomm
    have hs := bLim_of_tendsto (((coord_continuous (f := A) i).tendsto _).comp
      (tendsto_extend yr p))
    have ht := bLim_of_tendsto (((coord_continuous (f := A) i).tendsto _).comp
      (tendsto_extend yl q))
    simp only [Function.comp_def,hR,hL] at hs ht
    exact hs.symm.trans (hcomm.trans ht)
  have hR (s : S) : bLim (fun t => g (s*t)) q = u (yr s) := by
    simp only [hg]
    exact bLim_of_tendsto ((hu.tendsto _).comp (tendsto_extend (v s) q))
  have hL (t : S) : bLim (fun s => g (s*t)) p = u (yl t) := by
    simp only [hg]
    exact bLim_of_tendsto ((hu.tendsto _).comp (tendsto_extend (fun s => v s t) p))
  simp only [hR,hL]
  exact (bLim_of_tendsto ((hu.tendsto _).comp (tendsto_extend yr p))).trans
    ((congrArg u he).trans (bLim_of_tendsto ((hu.tendsto _).comp (tendsto_extend yl q))).symm)

section Riesz
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

def observe (i : S → X) (u : X → ℝ) (hu : Continuous u) : S →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact ⟨u,hu⟩).compContinuous
    ⟨i,continuous_of_discreteTopology⟩

def sampledFunctional (m : Mean S) (i : S → X) : (X →C_c ℝ) →ₚ[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun f => m.M (observe i f f.toContinuousMap.continuous)
      map_add' := fun f g => by rw [← map_add]; rfl
      map_smul' := fun c f => by simp only [RingHom.id_apply]; rw [← map_smul]; rfl }
  monotone' := fun _ _ h => m.mono _ _ fun s => h (i s)

omit [Monoid S] in
theorem realize (m : Mean S) (i : S → X) :
    ∃ ν : ProbabilityMeasure X, ∀ u : X → ℝ, ∀ hu : Continuous u,
      (∫ x, u x ∂(ν : Measure X)) = m.M (observe i u hu) := by
  let μ := RealRMK.rieszMeasure (sampledFunctional m i)
  have hint (f : X → ℝ) (hf : Continuous f) :
      (∫ x, f x ∂μ) = m.M (observe i f hf) :=
    RealRMK.integral_rieszMeasure (sampledFunctional m i)
      ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace f⟩
  have hμ : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff_real]
    have h := hint (fun _ => 1) continuous_const
    rw [integral_const, smul_eq_mul, mul_one] at h
    exact h.trans m.normed
  exact ⟨⟨μ,hμ⟩,hint⟩

end Riesz

section Orbit

variable (f : S →ᵇ ℝ)

def mat (s t : S) := f (s*t)

omit [DiscreteTopology S] in
theorem matBound (s t : S) : ‖mat f s t‖ ≤ ‖f‖ := f.norm_coe_le_norm _

/-- Right translation of coordinates acts on the compact chart of columns. -/
def move (a : S) (y : chart (mat f)) : chart (mat f) := by
  refine ⟨fun x => y.val (x*a),?_⟩
  have hclosed : IsClosed (chart (mat f)) :=
    (isCompact_iff_compactSpace.mpr (chart_compact (matBound f))).isClosed
  have hcont : Continuous (fun z : chart (mat f) => fun x : S => z.val (x*a)) :=
    continuous_pi fun x => coord_continuous (x*a)
  apply (chart_dense (matBound f)).induction_on (p := fun z =>
    (fun x => z.val (x*a)) ∈ chart (mat f)) y (hclosed.preimage hcont)
  intro t
  have he : (fun x => (chartPoint (mat f) t).val (x*a)) =
      (chartPoint (mat f) (a*t)).val := by
    funext x
    simp only [chartPoint_val,mat,mul_assoc]
  rw [he]
  exact (chartPoint (mat f) (a*t)).property

omit [DiscreteTopology S] in
theorem move_cont (a : S) : Continuous (move f a) :=
  (continuous_pi fun x => coord_continuous (f := mat f) (x*a)).subtype_mk _

omit [DiscreteTopology S] in
theorem move_one (y : chart (mat f)) : move f 1 y = y := by
  apply Subtype.ext
  funext x
  exact congrArg y.val (mul_one x)

omit [DiscreteTopology S] in
theorem move_mul (s t : S) (y : chart (mat f)) :
    move f (s*t) y = move f s (move f t y) := by
  apply Subtype.ext
  funext x
  exact congrArg y.val (mul_assoc x s t).symm

omit [DiscreteTopology S] in
theorem move_point (s t : S) :
    move f s (chartPoint (mat f) t) = chartPoint (mat f) (s*t) := by
  apply Subtype.ext
  funext x
  change (chartPoint (mat f) t).val (x*s) = (chartPoint (mat f) (s*t)).val x
  simp only [chartPoint_val,mat,mul_assoc]

variable [Countable S]

/-- The WAP minorant yields an invariant law on its compact orbit chart. -/
theorem minorant (m : Mean S) (hm : WAPInvariant m) (hf : WAP f)
    (B : Set S) (hb : ∀ x, f x ≤ ind B x) : m.M f ≤ dmp B := by
  let X := chart (mat f)
  have : CompactSpace X := chart_compact (matBound f)
  let i := chartPoint (mat f)
  obtain ⟨ν,hν⟩ := realize m i
  let μ := (ν : Measure X)
  have hmp (a : S) : MeasurePreserving (move f a) μ μ := by
    have hcont := move_cont f a
    refine ⟨hcont.measurable,?_⟩
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro u
    have hu : Continuous (⇑u) := u.toContinuousMap.continuous
    change (∫ x, u x ∂Measure.map (move f a) (ν : Measure X)) = ∫ x, u x ∂(ν : Measure X)
    rw [integral_map (f := ⇑u) hcont.measurable.aemeasurable hu.aestronglyMeasurable,
      hν (fun x => u (move f a x)) (hu.comp hcont),hν (⇑u) hu]
    have hwap : WAP (observe i u hu) := hf.orbit u hu (fun _ => rfl)
    refine Eq.trans ?_ (hm _ hwap a).1
    apply congrArg m.M
    ext t
    exact congrArg (⇑u) (move_point f a t)
  let A : Set X := {y | 0 < y.val 1}
  have hmA : MeasurableSet A :=
    (isOpen_lt continuous_const (coord_continuous (f := mat f) 1)).measurableSet
  have hcompat : Compatible (move f) A B := by
    intro y F hF
    obtain ⟨p,hp⟩ := y.property
    have hpos (a : S) (ha : a ∈ F) : ∀ᶠ t in p, 0 < f (a*t) := by
      have hy := hF a ha
      change 0 < y.val (1*a) at hy
      rw [one_mul,← hp] at hy
      exact (tendsto_bLim (matBound f a) p).eventually (lt_mem_nhds hy)
    obtain ⟨t,ht⟩ := ((eventually_all_finite F.finite_toSet).mpr hpos).exists
    refine ⟨t,fun a ha => ?_⟩
    by_contra hnot
    have hx := hb (a*t)
    rw [ind_apply,indicator_of_notMem hnot] at hx
    exact not_lt.mpr hx (ht a ha)
  have hphi : Continuous (fun y : X => y.val 1) := coord_continuous 1
  have hbound (y : X) : y.val 1 ≤ 1 := by
    apply (chart_dense (matBound f)).induction_on (p := fun z => z.val 1 ≤ 1) y
      (isClosed_le hphi continuous_const)
    intro t
    rw [chartPoint_val,mat,one_mul]
    apply (hb t).trans
    by_cases h : t ∈ B <;> simp [ind_apply,h]
  have hsub : (∫ y : X, y.val 1 ∂(ν : Measure X)) ≤ μ.real A := by
    rw [← integral_indicator_one hmA]
    apply integral_mono (hphi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((integrable_const (1 : ℝ)).indicator hmA)
    intro y
    by_cases h : y ∈ A
    · rw [indicator_of_mem h]; exact hbound y
    · rw [indicator_of_notMem h]; exact le_of_not_gt h
  rw [hν _ hphi] at hsub
  have he : observe i _ hphi = f := by
    ext t
    change (chartPoint (mat f) t).val 1 = _
    rw [chartPoint_val,mat,one_mul]
  rw [he] at hsub
  exact hsub.trans (name_bound μ (move f) (move_one f) (move_mul f) hmp hmA hcompat)

end Orbit

section Pairing

variable {f : S →ᵇ ℝ}

/-- A WAP matrix has an extension to the product of its two compact
charts which is continuous in each argument separately. -/
def pairing (f : S →ᵇ ℝ) (x : chart (Function.swap (mat f))) (y : chart (mat f)) :=
  bLim y.val x.property.choose

omit [DiscreteTopology S] in
theorem pairing_alt (hf : WAP f) (x : chart (Function.swap (mat f)))
    (y : chart (mat f)) : pairing f x y = bLim x.val y.property.choose := by
  let p := x.property.choose
  let q := y.property.choose
  have hx : x.val = fun t => bLim (fun s => f (s*t)) p := x.property.choose_spec.symm
  have hy : y.val = fun s => bLim (fun t => f (s*t)) q := y.property.choose_spec.symm
  exact (congrArg (fun v => bLim v p) hy).trans
    ((hf p q).trans (congrArg (fun v => bLim v q) hx.symm))

omit [DiscreteTopology S] in
theorem pairing_left (hf : WAP f) (p : Ultrafilter S) (y : chart (mat f)) :
    pairing f (chartProj (Function.swap (mat f)) p) y = bLim y.val p := by
  rw [pairing_alt hf]
  have hy : y.val = fun s => bLim (fun t => f (s*t)) y.property.choose :=
    y.property.choose_spec.symm
  exact (hf p y.property.choose).symm.trans (congrArg (fun v => bLim v p) hy.symm)

omit [DiscreteTopology S] in
theorem pairing_right (hf : WAP f) (x : chart (Function.swap (mat f))) (q : Ultrafilter S) :
    pairing f x (chartProj (mat f) q) = bLim x.val q := by
  have hx : x.val = fun t => bLim (fun s => f (s*t)) x.property.choose :=
    x.property.choose_spec.symm
  exact (hf x.property.choose q).trans (congrArg (fun v => bLim v q) hx.symm)

omit [DiscreteTopology S] in
theorem rowBound (f : S →ᵇ ℝ) (t s : S) : ‖Function.swap (mat f) t s‖ ≤ ‖f‖ :=
  matBound f s t

omit [DiscreteTopology S] in
theorem pairing_cont_left (hf : WAP f) (y : chart (mat f)) :
    Continuous (fun x => pairing f x y) := by
  rw [(chart_quotient (rowBound f)).continuous_iff]
  simp only [Function.comp_def,pairing_left hf]
  exact continuous_bLim (chart_bound (matBound f) y)

omit [DiscreteTopology S] in
theorem pairing_cont_right (hf : WAP f) (x : chart (Function.swap (mat f))) :
    Continuous (pairing f x) := by
  rw [(chart_quotient (matBound f)).continuous_iff]
  simp only [Function.comp_def,pairing_right hf]
  exact continuous_bLim (chart_bound (rowBound f) x)

omit [DiscreteTopology S] in
theorem pairing_bound (x : chart (Function.swap (mat f))) (y : chart (mat f)) :
    ‖pairing f x y‖ ≤ ‖f‖ := bLim_norm (chart_bound (matBound f) y) _

omit [DiscreteTopology S] in
theorem pairing_eval (hf : WAP f) (s t : S) :
    pairing f (chartPoint (Function.swap (mat f)) s) (chartPoint (mat f) t) = f (s*t) := by
  rw [show chartPoint (Function.swap (mat f)) s = chartProj _ (pure s) from rfl,
      pairing_left hf,bLim_pure,chartPoint_val]
  rfl

variable [Countable S]

/-- The second comparison follows by Fubini on the two charts. The mean
dominating the marginal supplies the lower bound in one order, and right
invariance on WAP functions evaluates the integral in the other. -/
theorem majorant (m : Mean S) (hm : WAPInvariant m) (hf : WAP f)
    (B : Set S) (hb : ∀ x, ind B x ≤ f x) : dmp B ≤ m.M f := by
  obtain ⟨q,hq⟩ := dominating_mean B
  let X := chart (Function.swap (mat f))
  let Y := chart (mat f)
  have : CompactSpace X := chart_compact (rowBound f)
  have : CompactSpace Y := chart_compact (matBound f)
  let i := chartPoint (Function.swap (mat f))
  let j := chartPoint (mat f)
  obtain ⟨μ,hμ⟩ := realize m i
  obtain ⟨ν,hν⟩ := realize q j
  let P := pairing f
  have hleft (y : Y) : Continuous (fun x => P x y) := pairing_cont_left hf y
  have hright (x : X) : Continuous (P x) := pairing_cont_right hf x
  have hI : Integrable (Function.uncurry P) ((μ : Measure X).prod (ν : Measure Y)) := by
    have hmeas := measurable_uncurry_of_continuous_of_measurable (u := P)
      hleft (fun x => (hright x).measurable)
    exact Integrable.of_bound hmeas.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun z => pairing_bound z.1 z.2)
  have hF : Continuous (fun x : X => ∫ y, P x y ∂(ν : Measure Y)) :=
    continuous_of_dominated (F := P) (fun x => (hright x).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun y => pairing_bound x y) (integrable_const ‖f‖)
      (Eventually.of_forall hleft)
  have hG : Continuous (fun y : Y => ∫ x, P x y ∂(μ : Measure X)) :=
    continuous_of_dominated (F := fun y x => P x y) (fun y => (hleft y).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun x => pairing_bound x y) (integrable_const ‖f‖)
      (Eventually.of_forall hright)
  have hlow (x : X) : dmp B ≤ ∫ y, P x y ∂(ν : Measure Y) := by
    apply (chart_dense (rowBound f)).induction_on
      (p := fun z => dmp B ≤ ∫ y, P z y ∂(ν : Measure Y)) x (isClosed_le continuous_const hF)
    intro s
    rw [hν _ (hright _)]
    apply (hq s).trans
    apply q.mono
    intro t
    change ind B (s*t) ≤ P (i s) (j t)
    exact (hb _).trans (pairing_eval hf s t).ge
  have heq (y : Y) : (∫ x, P x y ∂(μ : Measure X)) = m.M f := by
    apply (chart_dense (matBound f)).induction_on
      (p := fun z => (∫ x, P x z ∂(μ : Measure X)) = m.M f) y (isClosed_eq hG continuous_const)
    intro t
    rw [hμ _ (hleft _)]
    refine Eq.trans ?_ (hm f hf t).2
    apply congrArg m.M
    ext s
    exact pairing_eval hf s t
  have hle := integral_mono (μ := (μ : Measure X)) (integrable_const (dmp B))
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hlow
  rw [integral_integral_swap hI] at hle
  simpa only [heq, integral_const,probReal_univ,one_smul] using hle

end Pairing

omit [DiscreteTopology S] in
theorem wap_const (r : ℝ) : WAP (BoundedContinuousFunction.const S r) := by
  intro p q
  have h (u : Ultrafilter S) : bLim (fun _ => r) u = r := bLim_of_tendsto tendsto_const_nhds
  change bLim (fun _ => bLim (fun _ => r) q) p = bLim (fun _ => bLim (fun _ => r) p) q
  simp only [h]

omit [Monoid S] in
theorem ind_nonneg (B : Set S) (x : S) : 0 ≤ ind B x := by
  by_cases hx : x ∈ B <;> simp [ind_apply,hx]

omit [Monoid S] in
theorem ind_le_one (B : Set S) (x : S) : ind B x ≤ 1 := by
  by_cases hx : x ∈ B <;> simp [ind_apply,hx]

variable [Countable S]

/-- Comparison with lower and upper weakly almost periodic content in §2.5. -/
theorem wap_bounds (m : Mean S) (hm : WAPInvariant m) (B : Set S) :
    lowerWAP m B ≤ dmp B ∧ dmp B ≤ upperWAP m B := by
  constructor
  · refine csSup_le ⟨_,_,wap_const 0,ind_nonneg B,rfl⟩ ?_
    rintro _ ⟨f,hf,hb,rfl⟩
    exact minorant f m hm hf B hb
  · refine le_csInf ⟨_,_,wap_const 1,ind_le_one B,rfl⟩ ?_
    rintro _ ⟨f,hf,hb,rfl⟩
    exact majorant m hm hf B hb

theorem wap_indicator (m : Mean S) (hm : WAPInvariant m) (B : Set S) (hB : WAP (ind B)) :
    dmp B = m.M (ind B) :=
  le_antisymm (majorant m hm hB B (fun _ => le_rfl))
    (minorant _ m hm hB B (fun _ => le_rfl))

omit [Countable S] [DiscreteTopology S] in
theorem wap_compl {f : S →ᵇ ℝ} (hf : WAP f) : WAP (1 - f) := by
  refine hf.orbit (fun y => 1 - y.val 1) (continuous_const.sub (coord_continuous 1)) ?_
  intro t
  change 1 - f t = 1 - (chartPoint (mat f) t).val 1
  rw [chartPoint_val,mat,one_mul]

theorem lowerWAP_nonneg (m : Mean S) (hm : WAPInvariant m) (B : Set S) :
    0 ≤ lowerWAP m B := by
  refine le_csSup ⟨dmp B,?_⟩ ⟨_,wap_const 0,ind_nonneg B,m.const_value 0⟩
  rintro _ ⟨f,hf,hb,rfl⟩
  exact minorant _ m hm hf B hb

theorem upperWAP_le_one (m : Mean S) (hm : WAPInvariant m) (B : Set S) :
    upperWAP m B ≤ 1 := by
  refine csInf_le ⟨dmp B,?_⟩ ⟨_,wap_const 1,ind_le_one B,m.const_value 1⟩
  rintro _ ⟨f,hf,hb,rfl⟩
  exact majorant m hm hf B hb

theorem lowerWAP_zero (m : Mean S) (hm : WAPInvariant m) (B : Set S) (h : dmp Bᶜ = 1) :
    lowerWAP m B = 0 := by
  apply le_antisymm _ (lowerWAP_nonneg m hm B)
  refine csSup_le ⟨_,_,wap_const 0,ind_nonneg B,rfl⟩ ?_
  rintro _ ⟨f,hf,hb,rfl⟩
  have hcomp : ∀ x, ind Bᶜ x ≤ (1 - f) x := by
    intro x
    have hh := hb x
    by_cases hx : x ∈ B <;> simp [ind_apply,hx] at hh ⊢ <;> linarith
  have hle := majorant m hm (wap_compl hf) Bᶜ hcomp
  rw [map_sub,m.normed,h] at hle
  linarith

end Szemeredi.Amenable
