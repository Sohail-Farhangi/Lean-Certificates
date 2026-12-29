module

public import LightMixing.SharpExamples
public import LightMixing.SupportFactors
public import LightMixing.TwoPointExtensions
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ContinuousPreimage
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section

/-! ## LightMixing.ExamplesFlowCode -/

section
namespace LightMixing.Flow
open MeasureTheory MeasurableSpace Filter Set Mixing TopologicalSpace
open scoped Topology ENNReal

variable {G X Y : Type*} [CommGroup G] [m : MeasurableSpace X] [StandardBorelSpace X]

/-- A countable family of events in the support factor which separates a conull
set of points already generates the entire ambient σ-algebra. -/
theorem full_of_separates (S : Mixing.System G X) (P : Set (Ultrafilter G))
    {ι : Type*} [Countable ι] (U : ι → Set X)
    (hU : ∀ i, MeasurableSet[S.supportSigma P] (U i)) {D : Set X}
    (hd : D ∈ ae S.measure)
    (hsep : ∀ x ∈ D, ∀ y ∈ D, (∀ i, x ∈ U i ↔ y ∈ U i) → x = y) :
    S.IsSupportGenerated P := by
  classical
  obtain ⟨N,hN,hmN,hμN⟩ := exists_measurable_superset_of_null
    (show S.measure Dᶜ = 0 from hd)
  have hD : Nᶜ ⊆ D := compl_subset_comm.mp hN
  have : StandardBorelSpace (Nᶜ : Set X) := hmN.compl.standardBorel
  let c : X → ι → Bool := fun x i ↦ decide (x ∈ U i)
  have hc : Measurable[S.supportSigma P] c := by
    let : MeasurableSpace X := S.supportSigma P
    apply Measurable.of_eval
    intro i
    apply measurable_to_bool
    simpa [c,Set.preimage] using hU i
  have hcm : Measurable c := hc.mono (S.supportSigma_le P) le_rfl
  let d : (Nᶜ : Set X) → ι → Bool := c ∘ Subtype.val
  have hdj : MeasurableEmbedding d := by
    apply (hcm.comp measurable_subtype_coe).measurableEmbedding
    intro x y h
    refine Subtype.ext (hsep _ (hD x.2) _ (hD y.2) ?_)
    intro i
    simpa [c] using congrFun h i
  apply le_antisymm (S.supportSigma_le P)
  intro A hA
  let B := d '' (Subtype.val ⁻¹' A)
  have hB : MeasurableSet B := hdj.measurableSet_image' (measurable_subtype_coe hA)
  apply S.supportSigma_measurableSet_of_ae_eq P hA (hc hB)
  rw [eventuallyEqSet_iff]
  have hNN : ∀ᵐ x ∂S.measure, x ∈ Nᶜ := by
    rw [ae_iff]
    simpa using hμN
  filter_upwards [hNN] with x hx
  constructor
  · intro h
    exact ⟨⟨x,hx⟩,h,rfl⟩
  · rintro ⟨y,hy,e⟩
    have he : y = ⟨x,hx⟩ := hdj.injective e
    subst y
    exact hy

variable [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]

omit [T2Space Y] [SecondCountableTopology Y] in
/-- The positive tests on an orbit record the closed image of the time support. -/
theorem hit_open (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (u : ℝ → Y) (hu : Continuous u) {V : Set Y} (hV : IsOpen V) :
    0 < τ.real (u ⁻¹' V) ↔ ∃ t ∈ τ.support, u t ∈ V := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  constructor
  · rintro ⟨h,_⟩
    by_contra! hn
    apply h.ne'
    exact measure_mono_null (t := τ.supportᶜ) (fun ⦃z⦄ ht hs ↦ hn z hs ht) Measure.measure_compl_support
  · rintro ⟨t,ht,h⟩
    exact ⟨(Measure.mem_support_iff_forall t).mp ht _ ((hV.preimage hu).mem_nhds h),
      measure_lt_top _ _⟩

theorem subset_of_hits (K : Set ℝ) (hK : IsCompact K) (u v : ℝ → Y)
    (hv : Continuous v)
    (h : ∀ V ∈ countableBasis Y, (∃ t ∈ K, u t ∈ V) → ∃ t ∈ K, v t ∈ V) :
    u '' K ⊆ v '' K := by
  rintro _ ⟨t,ht,rfl⟩
  by_contra hn
  obtain ⟨V,hV,htV,hd⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp
    ((hK.image hv).isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨s,hs,hvs⟩ := h V hV ⟨t,ht,htV⟩
  exact hd hvs ⟨s,hs,rfl⟩

omit m [StandardBorelSpace X] [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] in
/-- An inclusion between two translates of a compact piece of the same
free orbit already forces the starting points to coincide. -/
theorem eq_of_orbit_subset (F : ℝ → X → X) (h0 : ∀ x, F 0 x = x)
    (ha : ∀ s t x, F (s+t) x = F s (F t x))
    (J : X → Y) (hj : Function.Injective J)
    {x y : X} (hx : Function.Injective (fun t ↦ F t x))
    {K : Set ℝ} (hK : IsCompact K) (hne : K.Nonempty)
    (h : (fun t ↦ J (F t y)) '' K ⊆ (fun t ↦ J (F t x)) '' K) : x = y := by
  obtain ⟨t,ht⟩ := hne
  obtain ⟨s,_,h'⟩ := h ⟨t,ht,rfl⟩
  have he : F s x = F t y := hj h'
  have e : y = F (-t + s) x := by rw [ha,he,← ha, neg_add_cancel,h0]
  have hsh (u : ℝ) (hu : u ∈ K) : u + (-t + s) ∈ K := by
    obtain ⟨v,hv,q⟩ := h ⟨u,hu,rfl⟩
    have eq : F v x = F u y := hj q
    rw [e,← ha] at eq
    rwa [← hx eq]
  obtain ⟨a,ham,ha'⟩ := hK.exists_isLeast ⟨t,ht⟩
  obtain ⟨b,hbm,hb'⟩ := hK.exists_isGreatest ⟨t,ht⟩
  have hzero : -t + s = 0 :=
    le_antisymm (le_of_add_le_add_left (by simpa using hb' (hsh b hbm) :
      b + (-t + s) ≤ b + 0))
      (le_of_add_le_add_left (by simpa using ha' (hsh a ham) : a+0 ≤ a+(-t+s)))
  rw [e,hzero,h0]

variable [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- A compactly supported average reveals the full support factor, given
a Borel coding with continuous orbit maps. -/
theorem full_of_continuous_orbit (S : Mixing.System G X) (P : Set (Ultrafilter G))
    {p : Ultrafilter G} (hp : p ∈ P)
    (F : ℝ → X → X) (h0 : ∀ x, F 0 x = x)
    (ha : ∀ s t x, F (s+t) x = F s (F t x))
    (hfree : ∀ᵐ x ∂S.measure, Function.Injective (fun t ↦ F t x))
    (J : X → Y) (hm : Measurable J) (hj : Function.Injective J)
    (hc : ∀ x, Continuous (fun t ↦ J (F t x)))
    (τ : Measure ℝ) [IsProbabilityMeasure τ] (hk : IsCompact τ.support)
    (hl : ∀ {A : Set X} (hA : MeasurableSet A),
      S.eventLimit p hA =ᵐ[S.measure] (fun x ↦ τ.real {t | F t x ∈ A})) :
    S.IsSupportGenerated P := by
  have : Countable (countableBasis Y) := (countable_countableBasis Y).to_subtype
  let A : (countableBasis Y) → Set X := fun b ↦ J ⁻¹' b.1
  have hA (b : countableBasis Y) : MeasurableSet (A b) :=
    hm (isOpen_of_mem_countableBasis b.2).measurableSet
  let U : (countableBasis Y) → Set X := fun b ↦ {x | 0 < S.eventLimit p (hA b) x}
  have hU (b : countableBasis Y) : MeasurableSet[S.supportSigma P] (U b) :=
    S.supportSigma_measurableSet_pos P hp (hA b)
  let D := {x | Function.Injective (fun t ↦ F t x) ∧
    ∀ b : countableBasis Y, x ∈ U b ↔ ∃ t ∈ τ.support, J (F t x) ∈ b.1}
  have hd : D ∈ ae S.measure := by
    have hlim := ae_all_iff.mpr fun b ↦ hl (hA b)
    filter_upwards [hfree,hlim] with x hx hlx
    refine ⟨hx,fun b ↦ ?_⟩
    change 0 < S.eventLimit p (hA b) x ↔ _
    rw [hlx b]
    exact hit_open τ _ (hc x) (isOpen_of_mem_countableBasis b.2)
  apply full_of_separates S P U hU hd
  intro x hx y hy he
  have hne : τ.support.Nonempty := (show ∀ᵐ t ∂τ, t ∈ τ.support from
    Measure.support_mem_ae).exists
  apply eq_of_orbit_subset F h0 ha J hj hx.1 hk hne
  apply subset_of_hits _ hk _ _ (hc x)
  intro V hV
  exact fun h ↦ (hx.2 ⟨V,hV⟩).mp ((he ⟨V,hV⟩).mpr ((hy.2 ⟨V,hV⟩).mpr h))

end LightMixing.Flow
end

/-! ## LightMixing.ExamplesFlowPrimitive -/

section
namespace LightMixing.Flow
open MeasureTheory MeasurableSpace Filter Set TopologicalSpace
open scoped Topology ENNReal

open intervalIntegral

private theorem indicator_ii {D : Set ℝ} (hD : MeasurableSet D) (a b : ℝ) :
    IntervalIntegrable (D.indicator (1 : ℝ → ℝ)) volume a b := by
  have h : IntervalIntegrable (1 : ℝ → ℝ) volume a b := intervalIntegrable_const
  exact ⟨h.1.indicator hD,h.2.indicator hD⟩

private theorem measure_indicator_ii {D : Set ℝ} (hD : MeasurableSet D)
    {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, D.indicator (1 : ℝ → ℝ) t =
    ((volume.restrict D) (Ioc a b)).toReal := by
  rw [integral_of_le hab.le,integral_indicator_one hD,measureReal_def,
    Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply hD,inter_comm]

/-- Rational primitives of an indicator determine the event up to null sets. -/
theorem ae_set_of_primitives {D E : Set ℝ} (hD : MeasurableSet D) (hE : MeasurableSet E)
    (h : ∀ r : ℚ, (∫ t in (0 : ℝ)..r, D.indicator (1 : ℝ → ℝ) t) =
      ∫ t in (0 : ℝ)..r, E.indicator (1 : ℝ → ℝ) t) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ D ↔ t ∈ E := by
  have he := Rat.denseRange_cast.equalizer (continuous_primitive (indicator_ii hD) 0)
    (continuous_primitive (indicator_ii hE) 0) (funext h)
  have hm : volume.restrict D = volume.restrict E := by
    apply Measure.ext_of_Ioc
    intro a b hab
    apply (ENNReal.toReal_eq_toReal_iff' measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne).mp
    rw [← measure_indicator_ii hD hab,← measure_indicator_ii hE hab,
      ← integral_interval_sub_left (indicator_ii hD 0 b) (indicator_ii hD 0 a),
      ← integral_interval_sub_left (indicator_ii hE 0 b) (indicator_ii hE 0 a)]
    exact congrArg₂ (·-·) (congrFun he b) (congrFun he a)
  have hde : ∀ᵐ t ∂volume, t ∈ D → t ∈ E := by
    rw [← ae_restrict_iff' hD,hm]
    exact ae_restrict_mem hE
  have hed : ∀ᵐ t ∂volume, t ∈ E → t ∈ D := by
    rw [← ae_restrict_iff' hE,← hm]
    exact ae_restrict_mem hD
  filter_upwards [hde,hed] with t h1 h2
  exact ⟨h1,h2⟩

variable {X : Type*} [MeasurableSpace X] [CountablySeparated X]

/-- Smoothing the indicators of a countable separating family along
the flow gives a measurable injection with continuous orbit maps. -/
theorem orbit_code (F : ℝ → X → X) (hF : Measurable (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x) (ha : ∀ s t x, F (s+t) x = F s (F t x)) :
    ∃ J : X → ℕ × ℚ → ℝ, Measurable J ∧ Function.Injective J ∧
      ∀ x, Continuous (fun t ↦ J (F t x)) := by
  obtain ⟨f,hf,hj⟩ := measurable_injection_nat_bool_of_countablySeparated X
  let D (n : ℕ) (x : X) := {t | f (F t x) n = true}
  let v (n : ℕ) (t : ℝ) (x : X) := (D n x).indicator (1 : ℝ → ℝ) t
  have hd (n : ℕ) (x : X) : MeasurableSet (D n x) :=
    ((measurable_pi_apply n).comp
      (hf.comp (hF.comp (measurable_id.prodMk measurable_const)))) (measurableSet_singleton true)
  have hv (n : ℕ) : StronglyMeasurable (Function.uncurry (v n)) := by
    let E := {p : ℝ × X | f (F p.1 p.2) n = true}
    have he : MeasurableSet E := ((measurable_pi_apply n).comp (hf.comp hF))
      (measurableSet_singleton true)
    have e : Function.uncurry (v n) = E.indicator (1 : ℝ × X → ℝ) := by
      ext p
      simp [v,Set.indicator,D,E,Function.uncurry]
    rw [e]
    exact (measurable_const.indicator he).stronglyMeasurable
  let J : X → ℕ × ℚ → ℝ := fun x i ↦ ∫ t in (0 : ℝ)..i.2, v i.1 t x
  refine ⟨J,?_,?_,?_⟩
  · apply Measurable.of_eval
    rintro ⟨n,q⟩
    change Measurable fun x ↦ ∫ t in (0 : ℝ)..q, v n t x
    unfold intervalIntegral
    exact ((hv n).integral_prod_left (μ := volume.restrict (Ioc (0 : ℝ) q))).measurable.sub
      ((hv n).integral_prod_left (μ := volume.restrict (Ioc (q : ℝ) 0))).measurable
  · intro x y h
    have e : ∀ᵐ t ∂(volume : Measure ℝ), ∀ n, t ∈ D n x ↔ t ∈ D n y :=
      ae_all_iff.mpr fun n ↦ ae_set_of_primitives (hd n x) (hd n y)
        (fun r ↦ congrFun h (n,r))
    obtain ⟨t,ht⟩ := e.exists
    have hxy : F t x = F t y := by
      apply hj
      funext n
      have hn : f (F t x) n = true ↔ f (F t y) n = true := ht n
      exact Bool.eq_iff_iff.mpr hn
    have hh := congrArg (F (-t)) hxy
    rwa [← ha,← ha,neg_add_cancel,h0,h0] at hh
  · intro x
    apply continuous_pi
    rintro ⟨n,q⟩
    let g := fun t ↦ v n t x
    have hi (a b : ℝ) : IntervalIntegrable g volume a b := indicator_ii (hd n x) a b
    have hc := continuous_primitive hi 0
    have e : (fun s ↦ J (F s x) (n,q)) =
        fun s ↦ (∫ t in (0 : ℝ)..(q : ℝ) + s, g t) - ∫ t in (0 : ℝ)..(0 : ℝ) + s, g t := by
      funext s
      rw [integral_interval_sub_left (hi _ _) (hi _ _),← integral_comp_add_right]
      change (∫ t in (0 : ℝ)..q, v n t (F s x)) = _
      have hgs : (fun t ↦ v n t (F s x)) = (fun t ↦ g (t+s)) := by
        funext t
        simp [g,v,Set.indicator,D,ha]
      rw [hgs]
    change Continuous (fun s ↦ J (F s x) (n,q))
    rw [e]
    exact (hc.comp (continuous_const.add continuous_id)).sub
      (hc.comp (continuous_const.add continuous_id))

end LightMixing.Flow
end

/-! ## LightMixing.ExamplesFlowAverage -/

/-! # Recovering all events from one compactly supported orbit average

Instead of constructing local suspension charts we smooth a countable separating
family of indicators with oriented intervals.  The resulting coding is injective
and continuous on each orbit.  The support tests recover the compact translated
time support in those coordinates, which uniquely identifies the starting point.
This works for every jointly measurable, essentially free real flow.
-/

section

namespace LightMixing.Flow

open MeasureTheory Set Filter Mixing
open scoped ENNReal Topology

variable {G X : Type*} [CommGroup G] [MeasurableSpace X]

/-- Pass from rectangle convergence, i.e. weak operator convergence
on pairs of indicators, to the almost-everywhere kernel formula. -/
theorem limit_average (S : Mixing.System G X) (p : Ultrafilter G)
    (F : ℝ → X → X) (hF : Measurable (Function.uncurry F))
    (τ : Measure ℝ) [IsProbabilityMeasure τ]
    (hl : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun g ↦ S.measure.real (B ∩ S.act g ⁻¹' A)) (p : Filter G)
        (𝓝 ((S.measure.prod τ).real {u | u.1 ∈ B ∧ F u.2 u.1 ∈ A})))
    {A : Set X} (hA : MeasurableSet A) :
    S.eventLimit p hA =ᵐ[S.measure] fun x ↦ τ.real {t | F t x ∈ A} := by
  let D := {u : X × ℝ | F u.2 u.1 ∈ A}
  have hd : MeasurableSet D := hF.comp measurable_swap hA
  let v := D.indicator (1 : X × ℝ → ℝ)
  have hv : Integrable v (S.measure.prod τ) :=
    (integrable_const (1 : ℝ)).indicator hd
  have e : (fun x ↦ τ.real {t | F t x ∈ A}) =
      fun x ↦ ∫ t, v (x,t) ∂τ := by
    funext x
    have hm : MeasurableSet {t | F t x ∈ A} :=
      (hF.comp (measurable_id.prodMk measurable_const)) hA
    rw [← integral_indicator_one hm]
    apply integral_congr_ae
    filter_upwards with t
    simp [v,Set.indicator,D]
  rw [e]
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun _ _ _ ↦ (S.integrable_eventLimit p hA).integrableOn
  · exact fun _ _ _ ↦ hv.integral_prod_left.integrableOn
  intro B hB _
  have hi : Integrable v ((S.measure.restrict B).prod τ) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hv.integrableOn
  rw [← integral_prod v hi,Measure.restrict_prod_eq_prod_univ]
  unfold v
  rw [integral_indicator_one hd,measureReal_def,Measure.restrict_apply hd,inter_comm]
  have ee : B ×ˢ (Set.univ : Set ℝ) ∩ D = {u : X × ℝ | u.1 ∈ B ∧ F u.2 u.1 ∈ A} := by
    ext u
    simp [D]
  rw [ee]
  exact tendsto_nhds_unique (S.tendsto_eventLimit p hB hA) (hl _ _ hA hB)

variable [StandardBorelSpace X]

theorem full_of_average (S : Mixing.System G X) (P : Set (Ultrafilter G))
    {p : Ultrafilter G} (hp : p ∈ P)
    (F : ℝ → X → X) (hF : Measurable (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x) (ha : ∀ s t x, F (s+t) x = F s (F t x))
    (hfree : ∀ᵐ x ∂S.measure, Function.Injective (fun t ↦ F t x))
    (τ : Measure ℝ) [IsProbabilityMeasure τ] (hk : IsCompact τ.support)
    (hl : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun g ↦ S.measure.real (B ∩ S.act g ⁻¹' A)) (p : Filter G)
        (𝓝 ((S.measure.prod τ).real {u | u.1 ∈ B ∧ F u.2 u.1 ∈ A}))) :
    S.IsSupportGenerated P := by
  obtain ⟨J,hm,hj,hc⟩ := orbit_code F hF h0 ha
  exact full_of_continuous_orbit S P hp F h0 ha hfree J hm hj hc τ hk
    (fun hA ↦ limit_average S p F hF τ hl hA)

/-- Lemma 5.10, in the stronger form for any essentially free measurable
real flow.  An escaping sequence and the weak limit on pairs of indicators
give an individual free ultrafilter generating the entire support factor. -/
theorem lemma5_10 (S : Mixing.System G X)
    (F : ℝ → X → X) (hF : Measurable (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x) (ha : ∀ s t x, F (s+t) x = F s (F t x))
    (hfree : ∀ᵐ x ∂S.measure, Function.Injective (fun t ↦ F t x))
    (τ : Measure ℝ) [IsProbabilityMeasure τ] (hk : IsCompact τ.support)
    (n : ℕ → G) (hn : Tendsto n atTop cofinite)
    (hl : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun k ↦ S.measure.real (B ∩ S.act (n k) ⁻¹' A)) atTop
        (𝓝 ((S.measure.prod τ).real {u | u.1 ∈ B ∧ F (-u.2) u.1 ∈ A}))) :
    ∃ p ∈ freeUltrafilters G, S.IsSupportGenerated {p} ∧
      S.IsSupportGenerated (freeUltrafilters G) := by
  let q : Ultrafilter ℕ := Ultrafilter.of atTop
  let p := q.map n
  have hq : (q : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hp : p ∈ freeUltrafilters G := hn.mono_left hq
  have h (P : Set (Ultrafilter G)) (hP : p ∈ P) : S.IsSupportGenerated P := by
    refine full_of_average S P hP (fun t ↦ F (-t)) ?_ ?_ ?_ ?_ τ hk ?_
    · exact hF.comp (measurable_fst.neg.prodMk measurable_snd)
    · simpa using h0
    · intro s t x
      rw [neg_add,ha]
    · filter_upwards [hfree] with x hx
      exact hx.comp neg_injective
    · intro A B hA hB
      exact tendsto_map'_iff.mpr ((hl A B hA hB).mono_left hq)
  exact ⟨p,hp,h _ rfl,h _ hp⟩

end LightMixing.Flow
end

/-! ## LightMixing.ExamplesFlowSuspension -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {X Y G : Type*} [MeasurableSpace X]

/-- In suspension coordinates, returning to the starting point requires
a zero crossing index by aperiodicity. At zero crossings the accumulated
roof is zero, so the elapsed time also vanishes. -/
theorem free_suspension (μ : Measure X)
    (F : ℝ → X → X) (h0 : ∀ x, F 0 x = x) (ha : ∀ s t x, F (s+t) x = F s (F t x))
    (R : ℤ → Y → Y) (base : X → Y) (height : X → ℝ) (roofSum : ℤ → Y → ℝ)
    (hs : ∀ y, roofSum 0 y = 0)
    (hbase : ∀ᵐ x ∂μ, ∀ n : ℤ, R n (base x) = base x → n = 0)
    (hcross : ∀ t x, ∃ n, base (F t x) = R n (base x) ∧
      height (F t x) = height x + t - roofSum n (base x)) :
    ∀ᵐ x ∂μ, Function.Injective (fun t ↦ F t x) := by
  filter_upwards [hbase] with x hx
  intro s t h
  have he : F (-t+s) x = x := by
    change F s x = F t x at h
    rw [ha,h,← ha,neg_add_cancel,h0]
  obtain ⟨n,hn,hh⟩ := hcross (-t+s) x
  rw [he] at hn hh
  rw [hx n hn.symm,hs] at hh
  linarith

/-- Lemma 5.10 in suspension coordinates. The distribution of the base
point need only give full mass to aperiodic orbits. -/
theorem lemma5_10_suspension [CommGroup G] [StandardBorelSpace X] (S : Mixing.System G X)
    (F : ℝ → X → X) (hF : Measurable (Function.uncurry F))
    (h0 : ∀ x, F 0 x = x) (ha : ∀ s t x, F (s+t) x = F s (F t x))
    (R : ℤ → Y → Y) (base : X → Y) (height : X → ℝ) (roofSum : ℤ → Y → ℝ)
    (hs : ∀ y, roofSum 0 y = 0)
    (hbase : ∀ᵐ x ∂S.measure, ∀ n : ℤ, R n (base x) = base x → n = 0)
    (hcross : ∀ t x, ∃ n, base (F t x) = R n (base x) ∧
      height (F t x) = height x + t - roofSum n (base x))
    (τ : Measure ℝ) [IsProbabilityMeasure τ] (hk : IsCompact τ.support)
    (n : ℕ → G) (hn : Tendsto n atTop cofinite)
    (hl : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun k ↦ S.measure.real (B ∩ S.act (n k) ⁻¹' A)) atTop
        (𝓝 ((S.measure.prod τ).real {u | u.1 ∈ B ∧ F (-u.2) u.1 ∈ A}))) :
    ∃ p ∈ freeUltrafilters G, S.IsSupportGenerated {p} ∧
      S.IsSupportGenerated (freeUltrafilters G) :=
  lemma5_10 S F hF h0 ha (free_suspension S.measure F h0 ha R base height roofSum hs
    hbase hcross) τ hk n hn hl

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowEstimates -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

def ShearBound (s : Measure (Z × Z)) (F : ℝ → Z ≃ᵐ Z) : Prop :=
  ∀ t, |t| ≤ 1 → ∀ H : Z × Z → ℝ, Measurable H →
    (∀ z, |H z| ≤ 1) → |(∫ z, H (z.1,F t z.2) ∂s) - ∫ z, H z ∂s| ≤ 6 * |t|

theorem ShearBound.tv {s : Measure (Z × Z)} {F : ℝ → Z ≃ᵐ Z}
    (h : ShearBound s F) : TVAtZero s F := by
  intro ε hε
  have hδ : 0 < min 1 (ε/6) := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,lt_min_iff] at ht
  intro H hm hb
  exact (h t ht.1.le H hm hb).trans (by linarith [ht.2])

variable [StandardBorelSpace Z] {T : Mixing.System (Multiplicative ℤ) Z}

/-- The implications in Theorem 5.6 after the flow estimates.
An escaping graph average gives the full support factor, and the shear
bound gives the multiplier property for arbitrary partial rigidity sequences. -/
theorem consequences_of_flow_estimates
    (F : ℝ → Z ≃ᵐ Z) (hF : Measurable (fun u : ℝ × Z ↦ F u.1 u.2))
    (h0 : ∀ z, F 0 z = z) (hadd : ∀ s t z, F (s+t) z = F s (F t z))
    (hact : ∀ g z, T.act g z = F (g.toAdd : ℝ) z)
    (hfree : ∀ᵐ z ∂T.measure, Function.Injective (fun t ↦ F t z))
    (herg : ∀ t, t ≠ 0 → Ergodic (F t) T.measure)
    (hTV : ∀ s, PositiveLimit T s → ShearBound s F)
    (τ : Measure ℝ) [IsProbabilityMeasure τ] (hk : IsCompact τ.support)
    (n : ℕ → Multiplicative ℤ) (hn : Tendsto n atTop cofinite)
    (hl : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun k ↦ T.measure.real (B ∩ T.act (n k) ⁻¹' A)) atTop
        (𝓝 ((T.measure.prod τ).real {u | u.1 ∈ B ∧ F (-u.2) u.1 ∈ A}))) :
    T.IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
    ∀ (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X]
      [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
      (U : Mixing.System (Multiplicative ℤ) X) (R : Mixing.System (Multiplicative ℤ) Y),
      ∀ a, 0 < a → PartialRigiditySequence U a → Mixing.Disjoint R T →
        ∀ ξ (hXY : IsJoining U R ξ), Mixing.Disjoint hXY.system T := by
  obtain ⟨_,_,_,hh⟩ := lemma5_10 T (fun t ↦ F t) hF h0 hadd hfree τ hk n hn hl
  refine ⟨hh,?_⟩
  intro X Y mX mY sX sY nx ny U R a ha hp hy ξ hXY
  obtain ⟨z,_⟩ := (show ∀ᵐ _ ∂T.measure, True from Eventually.of_forall fun _ ↦ trivial).exists
  have : Nonempty Z := ⟨z⟩
  have hc (t : ℝ) (g : Multiplicative ℤ) : F t ∘ T.act g = T.act g ∘ F t := by
    funext z
    simp only [Function.comp_apply,hact,← hadd]
    rw [add_comm]
  exact proposition5_8 F hadd hc herg (fun s hs ↦ (hTV s hs).tv) ha hp hy hXY

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowSegment -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X : Type*} [MeasurableSpace X] (R : Mixing.System (Multiplicative ℝ) X)

def run (t : ℝ) := R.act (ofAdd t)

theorem run_zero (x : X) : run R 0 x = x := congrFun R.act_one x

theorem run_add (s t : ℝ) (x : X) : run R (s+t) x = run R s (run R t x) :=
  congrFun (R.act_mul (ofAdd s) (ofAdd t)) x

theorem run_preserves (t : ℝ) : MeasurePreserving (run R t) R.measure R.measure :=
  R.preserves _

def asEquiv (t : ℝ) : X ≃ᵐ X where
  toFun := run R t
  invFun := run R (-t)
  left_inv x := by rw [← run_add,neg_add_cancel,run_zero]
  right_inv x := by rw [← run_add,add_neg_cancel,run_zero]
  measurable_toFun := (run_preserves R _).measurable
  measurable_invFun := (run_preserves R _).measurable

def timeMap (t : ℝ) : Mixing.System (Multiplicative ℤ) X where
  measure := R.measure
  probability := inferInstance
  act g := run R (g.toAdd * t)
  act_one := by funext x; simp [run_zero]
  act_mul g h := by funext x; simp [add_mul,run_add]
  preserves _ := run_preserves _ _

def Joint : Prop := Measurable (Function.uncurry (run R))

def Free : Prop := ∀ᵐ x ∂R.measure, Function.Injective (fun t ↦ run R t x)

def misses (K : Set ℝ) (A : Set X) : Set X :=
  {x | ∀ t ∈ K, run R t x ∉ A}

/-- A bounded displacement can bring a point of a graph back to the
original event, except on sets of vanishing measure. -/
def ReturnsWithin (t : ℝ) (n : ℕ → Multiplicative ℤ) (u : Ultrafilter ℕ) (K : Set ℝ) : Prop :=
  ∀ A, MeasurableSet A → Tendsto (fun j ↦ R.measure
    (A ∩ (timeMap R t).act (n j) ⁻¹' misses R K A)) (u : Filter ℕ) (𝓝 0)


theorem measurable_misses {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (J : X → Y) (hm : Measurable J)
    (hc : ∀ x, Continuous (fun s ↦ J (run R s x)))
    {V : Set Y} (hv : IsOpen V) {K : Set ℝ} (hne : K.Nonempty) :
    MeasurableSet (misses R K (J ⁻¹' V)) := by
  have : Nonempty K := hne.to_subtype
  have h : misses R K (J ⁻¹' V) =
      ⋂ i, (run R (denseSeq K i) ⁻¹' (J ⁻¹' V))ᶜ := by
    ext x
    rw [mem_iInter]
    constructor
    · exact fun hx i ↦ hx _ (denseSeq K i).2
    · intro hx t ht he
      have hy : ((fun s : K ↦ J (run R s x)) ⁻¹' V).Nonempty := ⟨⟨t,ht⟩,he⟩
      obtain ⟨i,hi⟩ := (denseRange_denseSeq K).exists_mem_open
        (hv.preimage ((hc x).comp continuous_subtype_val)) hy
      exact hx i hi
  rw [h]
  exact MeasurableSet.iInter fun i ↦
    ((run_preserves R _).measurable (hm hv.measurableSet)).compl

variable [StandardBorelSpace X] {R}

/-- A compact interval of allowed return displacements confines every
limiting graph law to the corresponding orbit segments. -/
theorem segment_limit (hR : Joint R) {t : ℝ} {n : ℕ → Multiplicative ℤ}
    {u : Ultrafilter ℕ} {q : Measure (X × X)}
    (hq : (timeMap R t).LimitCoupling (u.map n) q)
    {K : Set ℝ} (hk : IsCompact K) (hne : K.Nonempty)
    (hr : ReturnsWithin R t n u K) :
    ∀ᵐ z ∂q, ∃ s ∈ K, run R s z.2 = z.1 := by
  obtain ⟨J,hm,hi,hc⟩ := orbit_code (run R) hR (run_zero R) (run_add R)
  let Y := ℕ × ℚ → ℝ
  have he (V : Set Y) (hv : V ∈ countableBasis Y) :
      ∀ᵐ z ∂q, z ∉ (J ⁻¹' V) ×ˢ misses R K (J ⁻¹' V) := by
    have ho := isOpen_of_mem_countableBasis hv
    have ha := hm ho.measurableSet
    apply measure_eq_zero_iff_ae_notMem.mp
    have hl := hq.limit _ _ ha (measurable_misses R J hm hc ho hne)
    rw [Ultrafilter.coe_map,tendsto_map'_iff] at hl
    exact tendsto_nhds_unique hl (hr _ ha)
  filter_upwards [(ae_ball_iff (countable_countableBasis Y)).mpr he] with z hz
  let v : ℝ → Y := fun s ↦ J (run R s z.2)
  have hx : J z.1 ∈ v '' K := by
    by_contra hn
    obtain ⟨V,hV,hx,hs⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp
      ((hk.image (hc z.2)).isClosed.isOpen_compl.mem_nhds hn)
    exact hz V hV ⟨hx,fun s hsk h ↦ hs h ⟨s,hsk,rfl⟩⟩
  obtain ⟨s,hs,h⟩ := hx
  exact ⟨s,hs,hi h⟩

/-- For an essentially free measurable action, the time separating two
points on the same orbit is measurable on a common conull domain. -/
theorem measurable_gap (hR : Joint R) (hf : Free R) :
    ∃ d : X × X → ℝ, Measurable d ∧
      ∀ᵐ x ∂R.measure, ∀ s : ℝ, d (x,run R (-s) x) = s := by
  obtain ⟨N,hN,hmN,hμ⟩ := exists_measurable_superset_of_null (ae_iff.mp hf)
  have : StandardBorelSpace (Nᶜ : Set X) := hmN.compl.standardBorel
  let e : (Nᶜ : Set X) × ℝ → X × X := fun z ↦ (z.1, run R (-z.2) z.1)
  have hm : Measurable e := (measurable_subtype_coe.comp measurable_fst).prodMk
    ((show Measurable (Function.uncurry (run R)) from hR).comp
      (measurable_snd.neg.prodMk (measurable_subtype_coe.comp measurable_fst)))
  have hi : Function.Injective e := by
    rintro ⟨x,s⟩ ⟨y,t⟩ h
    have he : x = y := Subtype.ext (congrArg Prod.fst h)
    subst y
    have hx : Function.Injective (fun a ↦ run R a x) :=
      Classical.byContradiction fun h' ↦ x.2 (hN h')
    exact Prod.ext rfl (neg_injective (hx (congrArg Prod.snd h)))
  let d := Function.extend e Prod.snd (fun _ ↦ (0 : ℝ))
  refine ⟨d,(hm.measurableEmbedding hi).measurable_extend measurable_snd measurable_const,?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμ] with x hx
  intro s
  exact hi.extend_apply Prod.snd (fun _ ↦ (0 : ℝ)) (⟨x,hx⟩,s)

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowGap -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
  {t : ℝ} {p : Ultrafilter (Multiplicative ℤ)} {q : Measure (X × X)}

/-- Each graph commutes with the entire real flow, so the limit does too. -/
theorem invariant_flow (hq : (timeMap R t).LimitCoupling p q) (s : ℝ) :
    MeasurePreserving (Prod.map (run R s) (run R s)) q q := by
  have := hq.joining.probability
  let H : FactorMap (timeMap R t) (timeMap R t) :=
    ⟨run R s,run_preserves R s,fun g ↦ by
      funext x
      change run R s (run R _ x) = run R _ (run R s x)
      rw [← run_add,← run_add,add_comm]⟩
  exact ⟨(run_preserves R s).measurable.prodMap (run_preserves R s).measurable,
    (hq.factor H).unique hq⟩

theorem product_from_invariance (he : R.IsErgodic) {V : Type*} [MeasurableSpace V]
    (ρ : Measure (X × V)) [IsProbabilityMeasure ρ] (hf : ρ.fst = R.measure)
    (hv : ∀ s, MeasurePreserving (Prod.map (run R s) (id : V → V)) ρ ρ) :
    ρ = R.measure.prod ρ.snd := by
  apply Measure.ext_prod
  intro A B hA hB
  let D := (Prod.snd : X × V → V) ⁻¹' B
  let ν := ρ.restrict D
  have hd : MeasurableSet D := measurable_snd hB
  have hle : ν.fst ≤ R.measure := (Measure.fst_mono Measure.restrict_le_self).trans hf.le
  have hi (g : Multiplicative ℝ) : MeasurePreserving (R.act g) ν.fst ν.fst := by
    have h : MeasurePreserving (Prod.map (R.act g) (id : V → V)) ν ν :=
      (hv g.toAdd).restrict_preimage hd
    refine ⟨(R.preserves _).measurable,?_⟩
    rw [Measure.fst,Measure.map_map (R.preserves _).measurable measurable_fst]
    have h' := congrArg (fun m : Measure (X × V) ↦ m.map Prod.fst) h.map_eq
    rw [Measure.map_map measurable_fst h.measurable] at h'
    exact h'
  have h := Mixing.System.eq_smul_of_invariant_absolutelyContinuous he _ hi
    (Measure.absolutelyContinuous_of_le hle)
  have h' := congrArg (fun m : Measure X ↦ m A) h
  unfold ν at h'
  rw [Measure.fst_apply hA,Measure.fst_univ,Measure.restrict_apply_univ,
    Measure.restrict_apply (measurable_fst hA),Measure.smul_apply,smul_eq_mul,mul_comm] at h'
  rw [Measure.prod_prod,Measure.snd_apply hB]
  exact h'


variable [StandardBorelSpace X]

/-- An orbit displacement of a limiting graph is independent of its
starting point. This avoids a continuity assumption on the roof. -/
theorem gap_product (hR : Joint R) (hf : Free R) (he : R.IsErgodic)
    (hq : (timeMap R t).LimitCoupling p q)
    {K : Set ℝ} (hk : IsCompact K)
    (hseg : ∀ᵐ z ∂q, ∃ s ∈ K, run R s z.2 = z.1) :
    ∃ τ : Measure ℝ, IsProbabilityMeasure τ ∧ τ.support ⊆ K ∧
      (R.measure.prod τ).map (fun z : X × ℝ ↦ (z.1,run R (-z.2) z.1)) = q := by
  have := hq.joining.probability
  obtain ⟨d,hd,hgap⟩ := measurable_gap hR hf
  let V : X × X → X × ℝ := fun z ↦ (z.1,d z)
  let U : X × ℝ → X × X := fun z ↦ (z.1,run R (-z.2) z.1)
  have hv : Measurable V := measurable_fst.prodMk hd
  have hu : Measurable U := measurable_fst.prodMk
    ((show Measurable (Function.uncurry (run R)) from hR).comp
      (measurable_snd.neg.prodMk measurable_fst))
  have h₁ : MeasurePreserving Prod.fst q R.measure := hq.joining.fst
  have hprop : ∀ᵐ z ∂q, d z ∈ K ∧ run R (-d z) z.1 = z.2 := by
    filter_upwards [h₁.quasiMeasurePreserving.ae hgap,hseg] with z hz h
    obtain ⟨s,hs,h⟩ := h
    have hx : run R (-s) z.1 = z.2 := by rw [← h,← run_add,neg_add_cancel,run_zero]
    have hd' := hz s
    rw [hx,Prod.mk.eta] at hd'
    rw [hd']
    exact ⟨hs,hx⟩
  let ρ := q.map V
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance
  have hr : ρ.fst = R.measure := by
    unfold ρ
    rw [Measure.fst,Measure.map_map measurable_fst hv]
    exact h₁.map_eq
  have hi (s : ℝ) : MeasurePreserving (Prod.map (run R s) (id : ℝ → ℝ)) ρ ρ := by
    have h := invariant_flow hq s
    have hm := (run_preserves R s).measurable.prodMap (measurable_id (α := ℝ))
    refine ⟨hm,?_⟩
    unfold ρ
    rw [Measure.map_map hm hv]
    refine Eq.trans (b := q.map (V ∘ Prod.map (run R s) (run R s))) ?_
      (by rw [← Measure.map_map hv h.measurable,h.map_eq])
    apply Measure.map_congr
    filter_upwards [hprop,(h₁.comp h).quasiMeasurePreserving.ae hgap] with z hz h'
    have hd' := h' (d z)
    change d (run R s z.1,run R (-d z) (run R s z.1)) = _ at hd'
    rw [← run_add,add_comm,run_add,hz.2] at hd'
    exact Prod.ext rfl hd'.symm
  refine ⟨ρ.snd,inferInstance,?_,?_⟩
  · have hτ : ρ.snd Kᶜ = 0 := by
      rw [Measure.snd_apply hk.isClosed.measurableSet.compl]
      unfold ρ
      rw [Measure.map_apply hv (measurable_snd hk.isClosed.measurableSet.compl)]
      exact measure_eq_zero_iff_ae_notMem.mpr (hprop.mono fun _ h h' ↦ h' h.1)
    intro s hs
    by_contra hn
    exact (Measure.mem_support_iff_forall s |>.mp hs _ (hk.isClosed.isOpen_compl.mem_nhds hn)).ne' hτ
  · rw [← product_from_invariance he ρ hr hi]
    change (q.map V).map U = q
    rw [Measure.map_map hu hv]
    exact (Measure.map_congr (show U ∘ V =ᵐ[q] id from
      hprop.mono fun _ h ↦ Prod.ext rfl h.2)).trans Measure.map_id

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowClass -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {t : ℝ} {p : Ultrafilter (Multiplicative ℤ)} {q : Measure (X × X)}

def CompactAverage (R : Mixing.System (Multiplicative ℝ) X) (t : ℝ)
    (p : Ultrafilter (Multiplicative ℤ)) (τ : Measure ℝ) : Prop :=
  ∀ A B, MeasurableSet A → MeasurableSet B →
    Tendsto (fun g ↦ R.measure.real (B ∩ (timeMap R t).act g ⁻¹' A))
      (p : Filter (Multiplicative ℤ))
      (𝓝 ((R.measure.prod τ).real {u | u.1 ∈ B ∧ run R (-u.2) u.1 ∈ A}))

theorem gap_average (hR : Joint R) (hq : (timeMap R t).LimitCoupling p q)
    {τ : Measure ℝ}
    (h : (R.measure.prod τ).map (fun z : X × ℝ ↦ (z.1,run R (-z.2) z.1)) = q) :
    CompactAverage R t p τ := by
  intro A B hA hB
  have hm : Measurable (fun z : X × ℝ ↦ (z.1,run R (-z.2) z.1)) :=
    measurable_fst.prodMk
      ((show Measurable (Function.uncurry (run R)) from hR).comp
        (measurable_snd.neg.prodMk measurable_fst))
  have hl := hq.real_limit hB hA
  rw [measureReal_def,← h,Measure.map_apply hm (hB.prod hA)] at hl
  exact hl

/-- The finite convex combination of flow automorphisms required for
membership in the manuscript's class C. -/
def FiniteTimeLimit (R : Mixing.System (Multiplicative ℝ) X) (t : ℝ)
    (p : Ultrafilter (Multiplicative ℤ)) : Prop :=
  ∃ (E : Finset ℝ) (w : E → ℝ), (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
    (∀ i : E, MeasurePreserving (asEquiv R (-i.1)) R.measure R.measure) ∧
    ∀ f, ultrafilterOperator (timeMap R t).koopmanRep p f =
      ∑ i : E, w i • Lp.compMeasurePreserving (run R (-i.1)) (run_preserves R _) f

theorem finite_of_average {τ : Measure ℝ} [IsProbabilityMeasure τ]
    (h : CompactAverage R t p τ) (hk : τ.support.Finite) :
    FiniteTimeLimit R t p := by
  classical
  let V := {s ∈ τ.support | 0 < τ {s}}
  have hv : V.Finite := hk.subset fun _ h ↦ h.1
  let E := hv.toFinset
  have he : ∀ᵐ s ∂τ, s ∈ E := by
    let W := τ.support \ V
    have hW : τ W = 0 := by
      refine (measure_null_iff_singleton (hk.countable.mono (show W ⊆ τ.support from
        sdiff_subset))).mpr fun s hs ↦ ?_
      exact nonpos_iff_eq_zero.mp (not_lt.mp fun h' ↦ hs.2 ⟨hs.1,h'⟩)
    filter_upwards [Measure.support_mem_ae,measure_eq_zero_iff_ae_notMem.mp hW] with s hs hs'
    exact hv.mem_toFinset.mpr (Classical.byContradiction fun h' ↦ hs' ⟨hs,h'⟩)
  let w : E → ℝ := fun i ↦ τ.real {i.1}
  have hw (i : E) : 0 < w i :=
    ENNReal.toReal_pos (hv.mem_toFinset.mp i.2).2.ne' (measure_ne_top _ _)
  have hd : Pairwise (fun i j : E ↦ _root_.Disjoint ({i.1} : Set ℝ) {j.1}) := by
    intro i j hij
    exact Set.disjoint_singleton.mpr (fun e ↦ hij (Subtype.ext e))
  have hsum : ∑ i, w i = 1 := by
    unfold w
    rw [← measureReal_iUnion_fintype hd (fun i ↦ measurableSet_singleton _)]
    refine Eq.trans (measureReal_congr ?_) probReal_univ
    rw [eventuallyEqSet_iff]
    filter_upwards [he] with s hs
    exact iff_of_true (mem_iUnion.mpr ⟨⟨s,hs⟩,rfl⟩) (mem_univ s)
  refine ⟨E,w,hw,hsum,fun i ↦ run_preserves R _,?_⟩
  have hl : FiniteRectangleLimit (timeMap R t) p w (fun i ↦ run R (-i.1)) := by
    intro A B hA hB
    suffices heq : (R.measure.prod τ).real {u | u.1 ∈ A ∧ run R (-u.2) u.1 ∈ B} =
        ∑ i : E, w i * R.measure.real (A ∩ run R (-i.1) ⁻¹' B) by
      have hh := h B A hB hA
      rw [heq] at hh
      exact hh
    let D (i : E) := A ∩ run R (-i.1) ⁻¹' B
    have hm (i) : MeasurableSet (D i) := hA.inter ((run_preserves R _).measurable hB)
    let U (i : E) := D i ×ˢ ({i.1} : Set ℝ)
    have hU (i) : MeasurableSet (U i) := (hm i).prod (measurableSet_singleton _)
    have hdis : Pairwise (fun i j ↦ _root_.Disjoint (U i) (U j)) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun _ hi hj ↦ Set.disjoint_left.mp (hd hij) hi.2 hj.2
    have heq : {u : X × ℝ | u.1 ∈ A ∧ run R (-u.2) u.1 ∈ B} =ᵐ[R.measure.prod τ] ⋃ i, U i := by
      rw [eventuallyEqSet_iff]
      have hs : MeasurePreserving Prod.snd (R.measure.prod τ) τ := measurePreserving_snd
      filter_upwards [hs.quasiMeasurePreserving.ae he] with z hz
      constructor
      · exact fun h' ↦ mem_iUnion.mpr ⟨⟨z.2,hz⟩,h',rfl⟩
      · intro h'
        obtain ⟨i,hi⟩ := mem_iUnion.mp h'
        rw [show z.2 = i.1 from hi.2]
        exact hi.1
    rw [measureReal_congr heq,measureReal_iUnion_fintype hdis hU]
    exact Finset.sum_congr rfl fun i _ ↦ (measureReal_prod_prod _ _).trans (mul_comm _ _)
  exact hl.operator (fun i ↦ run_preserves R _)

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowDisplacement -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {t : ℝ} {n : ℕ → Multiplicative ℤ} {u : Ultrafilter ℕ} {q : Measure (X × X)}

def Displacement (R : Mixing.System (Multiplicative ℝ) X) (t : ℝ)
    (n : ℕ → Multiplicative ℤ) (d : ℕ → X → ℝ) : Prop :=
  ∀ A : Set X, MeasurableSet A → Tendsto (fun j ↦
    R.measure {x ∈ A | run R (d j x) ((timeMap R t).act (n j) x) ∉ A}) atTop (𝓝 0)

def FiniteValues (μ : Measure X) (d : ℕ → X → ℝ) : Prop :=
  ∃ (k : ℕ) (v : ℕ → Fin k → ℝ), ∀ j, ∀ᵐ x ∂μ, d j x ∈ range (v j)

theorem Displacement.returnsWithin {d : ℕ → X → ℝ} (hd : Displacement R t n d)
    (hu : (u : Filter ℕ) ≤ atTop) {K : Set ℝ}
    (hk : ∀ᶠ j in (u : Filter ℕ), ∀ᵐ x ∂R.measure, d j x ∈ K) :
    ReturnsWithin R t n u K := by
  intro A hA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((hd A hA).mono_left hu) (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hk] with j hj
  apply measure_mono_ae
  filter_upwards [hj] with x hx
  exact fun h ↦ ⟨h.1,h.2 (d j x) hx⟩


/-- A uniform bound on the cardinalities of the essential ranges
turns a segment restriction into a finite orbit restriction. -/
theorem finite_segments [StandardBorelSpace X] (hR : Joint R) (hf : Free R)
    {d : ℕ → X → ℝ} (hd : Displacement R t n d) (hu : (u : Filter ℕ) ≤ atTop)
    (hq : (timeMap R t).LimitCoupling (u.map n) q)
    {K : Set ℝ} (hk : IsCompact K)
    (hK : ∀ j, ∀ᵐ x ∂R.measure, d j x ∈ K)
    (hfin : FiniteValues R.measure d) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ᵐ z ∂q, ∃ s ∈ E, run R s z.2 = z.1 := by
  classical
  obtain ⟨k,v,hv⟩ := hfin
  obtain ⟨x,hx,hy⟩ := ((hK 0).and (hv 0)).exists
  obtain ⟨i₀,_⟩ := hy
  have : Nonempty (Fin k) := ⟨i₀⟩
  let f (i : Fin k) (j : ℕ) := if v j i ∈ K then v j i else d 0 x
  have hm (i : Fin k) (j : ℕ) : f i j ∈ K := by
    unfold f
    split <;> assumption
  have he (i : Fin k) : ∃ s ∈ K, Tendsto (f i) (u : Filter ℕ) (𝓝 s) := by
    obtain ⟨s,hs,ht⟩ := hk.ultrafilter_le_nhds' (u.map (f i))
      (show K ∈ u.map (f i) from (Eventually.of_forall (hm i) : ∀ᶠ j in (u : Filter ℕ),
        f i j ∈ K))
    exact ⟨s,hs,ht⟩
  choose b hb ht using he
  let r (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)
  let E (m : ℕ) := ⋃ i, Metric.closedBall (b i) (r m)
  have hE (m : ℕ) : ∀ᵐ z ∂q, ∃ s ∈ E m, run R s z.2 = z.1 := by
    refine segment_limit hR hq (isCompact_iUnion fun _ ↦ isCompact_closedBall _ _) ?_
      (hd.returnsWithin hu ?_)
    · exact ⟨b i₀,mem_iUnion.mpr ⟨i₀,Metric.mem_closedBall_self (by unfold r; positivity)⟩⟩
    · have h' (i : Fin k) : ∀ᶠ j in (u : Filter ℕ),
          f i j ∈ Metric.closedBall (b i) (r m) :=
        (ht i).eventually (Metric.closedBall_mem_nhds _ (by unfold r; positivity))
      filter_upwards [eventually_all.mpr h'] with j hj
      filter_upwards [hv j,hK j] with z hz hzk
      obtain ⟨i,hi⟩ := hz
      refine mem_iUnion.mpr ⟨i,?_⟩
      have hi' := hj i
      simpa [f,hi,hzk] using hi'
  refine ⟨range b,finite_range _,?_⟩
  have hs : MeasurePreserving Prod.snd q R.measure := hq.joining.snd
  filter_upwards [ae_all_iff.mpr hE,hs.quasiMeasurePreserving.ae hf] with z hz hfree
  obtain ⟨s,_,hs⟩ := hz 0
  refine ⟨s,?_,hs⟩
  by_contra hn
  have hfar (i : Fin k) : ∀ᶠ m in atTop, r m < dist s (b i) := by
    have hdist : 0 < dist s (b i) := dist_pos.mpr (fun h ↦ hn ⟨i,h.symm⟩)
    have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact hlim.eventually (gt_mem_nhds hdist)
  obtain ⟨m,hm⟩ := (eventually_all.mpr hfar).exists
  obtain ⟨s',hs',hs''⟩ := hz m
  obtain ⟨i,hi⟩ := mem_iUnion.mp hs'
  have eq : s' = s := hfree (hs''.trans hs.symm)
  subst s'
  exact (hm i).not_ge (Metric.mem_closedBall.mp hi)

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesFlowBounded -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {t : ℝ} {n : ℕ → Multiplicative ℤ} {u : Ultrafilter ℕ} {q : Measure (X × X)}


variable [StandardBorelSpace X]

/-- One family of bounded return displacements suffices to generate all
supports. A uniform finite cardinality bound gives class C at the very
same free ultrafilter. -/
theorem bounded_displacements (hR : Joint R) (hf : Free R) (he : R.IsErgodic)
    {d : ℕ → X → ℝ} (hd : Displacement R t n d)
    (hn : Tendsto n atTop cofinite)
    {K : Set ℝ} (hk : IsCompact K)
    (hK : ∀ j, ∀ᵐ x ∂R.measure, d j x ∈ K) :
    ∃ p ∈ freeUltrafilters (Multiplicative ℤ),
      (timeMap R t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      (∃ τ : Measure ℝ, IsProbabilityMeasure τ ∧ τ.support ⊆ K ∧ CompactAverage R t p τ) ∧
      (FiniteValues R.measure d → FiniteTimeLimit R t p) := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let p := u.map n
  have hp : p ∈ freeUltrafilters (Multiplicative ℤ) := (Filter.map_mono hu).trans hn
  obtain ⟨q,hq⟩ := (timeMap R t).exists_limitCoupling p
  obtain ⟨x,hx⟩ := (hK 0).exists
  have hs := segment_limit hR hq hk ⟨_,hx⟩
    (hd.returnsWithin hu (Eventually.of_forall hK))
  obtain ⟨τ,hτ,hsub,hq'⟩ := gap_product hR hf he hq hk hs
  have hl := gap_average hR hq hq'
  refine ⟨p,hp,?_,⟨τ,hτ,hsub,hl⟩,?_⟩
  · refine full_of_average _ _ hp (fun s ↦ run R (-s)) ?_ ?_ ?_ ?_ τ
      (hk.of_isClosed_subset Measure.isClosed_support hsub) hl
    · exact (show Measurable (Function.uncurry (run R)) from hR).comp
        (measurable_fst.neg.prodMk measurable_snd)
    · simp [run_zero]
    · intro a b z
      rw [neg_add,run_add]
    · filter_upwards [hf] with z hz
      exact hz.comp neg_injective
  · intro hfin
    obtain ⟨E,hE,hseg⟩ := finite_segments hR hf hd hu hq hk hK hfin
    obtain ⟨τ',hτ',hsub',h'⟩ := gap_product hR hf he hq hE.isCompact hseg
    exact finite_of_average (gap_average hR hq h') (hE.subset hsub')

end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesSuspension -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : Mixing.System (Multiplicative ℝ) X} {μ : Measure Y} {T : Y → Y} {f : Y → ℝ}

def totalRoof (T : Y → Y) (f : Y → ℝ) (n : ℕ) (y : Y) :=
  ∑ i ∈ Finset.range n, f (T^[i] y)

/-- The defining coordinates of a special flow.  Domination of the chart
law by a constant times product measure is enough for the return argument.
This includes normalized restricted product measure. -/
structure Suspension (R : Mixing.System (Multiplicative ℝ) X) (μ : Measure Y)
    (T : Y → Y) (f : Y → ℝ) where
  joint : Joint R
  chart : X → Y × ℝ
  embedding : MeasurableEmbedding chart
  base : Y → X
  base_measurable : Measurable base
  floor : ∀ y, chart (base y) = (y,0)
  coords : ∀ z, (chart z).2 ∈ Ico 0 (f (chart z).1)
  rise : ∀ y u, u ∈ Ico 0 (f y) → chart (run R u (base y)) = (y,u)
  cross : ∀ y, run R (f y) (base y) = base (T y)
  bounded : ∃ m M, 0 < m ∧ ∀ y, m ≤ f y ∧ f y ≤ M
  dominated : ∃ c : ℝ≥0∞, c ≠ ∞ ∧ R.measure.map chart ≤ c • (μ.prod volume)

namespace Suspension

variable (S : Suspension R μ T f)

theorem chart_inverse (z : X) :
    run R (S.chart z).2 (S.base (S.chart z).1) = z := by
  apply S.embedding.injective
  rw [S.rise _ _ (S.coords z)]

theorem successive_crossings (y : Y) (n : ℕ) :
    run R (totalRoof T f n y) (S.base y) = S.base (T^[n] y) := by
  induction n with
  | zero => simp [totalRoof,run_zero]
  | succ n ih =>
    rw [show totalRoof T f (n+1) y = totalRoof T f n y + f (T^[n] y)
      from Finset.sum_range_succ _ _,add_comm,run_add,ih,S.cross,Function.iterate_succ_apply']

theorem relocate (z : X) (n : ℕ) :
    run R (totalRoof T f n (S.chart z).1) z =
      run R (S.chart z).2 (S.base (T^[n] (S.chart z).1)) := by
  rw [← S.successive_crossings,← run_add,add_comm,run_add,S.chart_inverse]

theorem project_ae {P : Y → Prop} (h : ∀ᵐ y ∂μ, P y) :
    ∀ᵐ z ∂R.measure, P (S.chart z).1 := by
  obtain ⟨c,_,hc⟩ := S.dominated
  have hh : ∀ᵐ z ∂μ.prod (volume : Measure ℝ), P z.1 :=
    Measure.quasiMeasurePreserving_fst.ae h
  have hs : QuasiMeasurePreserving S.chart R.measure (μ.prod volume) :=
    ⟨S.embedding.measurable,fun A hA ↦ le_antisymm
      ((hc A).trans (by rw [Measure.smul_apply,hA,smul_zero])) bot_le⟩
  exact hs.ae hh

end Suspension
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesSuspensionDisplacement -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : Mixing.System (Multiplicative ℝ) X} {μ : Measure Y} {T : Y → Y} {f : Y → ℝ}
namespace Suspension
variable (S : Suspension R μ T f)

open scoped symmDiff

def displace (t : ℝ) (n : ℕ → Multiplicative ℤ) (q : ℕ → ℕ) (j : ℕ) (z : X) : ℝ :=
  totalRoof T f (q j) (S.chart z).1 - ((n j).toAdd : ℝ) * t

variable [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] [IsProbabilityMeasure μ]

/-- The translated base coordinate is close to the identity in measure
on each event of finite height. Thus the exact roof sum, after rounding
to a multiple of the chosen time, gives a return displacement. -/
theorem displacement (hT : MeasurePreserving T μ μ)
    {q : ℕ → ℕ} (g : ℕ → C(Y,Y)) (hg : ∀ j, ⇑(g j) = T^[q j])
    (hconv : Tendsto g atTop (𝓝 (ContinuousMap.id Y)))
    (t : ℝ) (n : ℕ → Multiplicative ℤ) :
    Displacement R t n (S.displace t n q) := by
  intro A hA
  let D := S.chart '' A
  have hD : MeasurableSet D := S.embedding.measurableSet_image' hA
  obtain ⟨m,M,_,hb⟩ := S.bounded
  have hDf : (μ.prod volume) D ≠ ∞ := by
    have hsub : D ⊆ univ ×ˢ Ico 0 M := by
      rintro _ ⟨z,_,rfl⟩
      exact ⟨trivial,(S.coords z).1,lt_of_lt_of_le (S.coords z).2 (hb _).2⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    simp [Measure.prod_prod,Real.volume_Ico]
  let G := fun h : C(Y,Y) ↦ h.prodMap (ContinuousMap.id ℝ)
  have hGc : Continuous G := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_fst.eval continuous_snd.fst).prodMk continuous_snd.snd
  have hG : ∀ j, MeasurePreserving (G (g j)) (μ.prod volume) (μ.prod volume) := by
    intro j
    change MeasurePreserving (Prod.map ⇑(g j) id) _ _
    rw [hg]
    exact (hT.iterate _).prod (MeasurePreserving.id _)
  have h0 := tendsto_measure_symmDiff_preimage_nhds_zero (hGc.continuousAt.tendsto.comp hconv)
    (Eventually.of_forall hG) (MeasurePreserving.id _)
    hD.nullMeasurableSet hDf
  obtain ⟨c,hc,hdom⟩ := S.dominated
  have h1 := ENNReal.Tendsto.const_mul (a := c) h0 (.inr hc)
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun _ ↦ bot_le) ?_
  intro j
  let E := (G (g j) ⁻¹' D) ∆ D
  have hh : (R.measure.map S.chart) E ≤ c * (μ.prod volume) E := by
    simpa only [Measure.smul_apply,smul_eq_mul] using hdom E
  rw [S.embedding.map_apply] at hh
  refine (measure_mono ?_).trans hh
  rintro z ⟨hz,hr⟩
  refine Or.inr ⟨⟨z,hz,rfl⟩,?_⟩
  change ((g j) (S.chart z).1,(S.chart z).2) ∉ D
  rw [hg]
  rintro ⟨w,hw,he⟩
  apply hr
  change run R (totalRoof T f (q j) (S.chart z).1 - ((n j).toAdd : ℝ) * t)
    (run R (((n j).toAdd : ℝ) * t) z) ∈ A
  rw [← run_add,sub_add_cancel,S.relocate]
  have hx := S.chart_inverse w
  rw [he] at hx
  exact hx.symm ▸ hw

end Suspension
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesSuspensionErgodic -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : Mixing.System (Multiplicative ℝ) X} {μ : Measure Y} {T : Y → Y} {f : Y → ℝ}
namespace Suspension
variable (S : Suspension R μ T f)

/-- An invariant event has a strictly invariant representative obtained
by taking the almost everywhere intersection along a whole time orbit. -/
theorem strict_invariant (hj : Joint R) {A : Set X} (hA : MeasurableSet A)
    (hi : ∀ s, run R s ⁻¹' A =ᵐ[R.measure] A) :
    ∃ D : Set X, MeasurableSet D ∧ D =ᵐ[R.measure] A ∧
      ∀ t z, run R t z ∈ D ↔ z ∈ D := by
  let D := {z | ∀ᵐ s : ℝ ∂volume, run R s z ∈ A}
  have hm : Measurable (Function.uncurry (run R)) := hj
  refine ⟨D,?_,?_,?_⟩
  · let F := {p : X × ℝ | run R p.2 p.1 ∉ A}
    have hF : MeasurableSet F := hA.compl.preimage (hm.comp measurable_swap)
    have hmF : Measurable (fun z ↦ volume (Prod.mk z ⁻¹' F)) :=
      measurable_measure_prodMk_left hF
    have he : D = {z | volume (Prod.mk z ⁻¹' F) = 0} := by
      ext z
      exact ae_iff
    rw [he]
    exact measurableSet_eq_fun hmF measurable_const
  · have he : ∀ᵐ p ∂(volume : Measure ℝ).prod R.measure, run R p.1 p.2 ∈ A ↔ p.2 ∈ A := by
      apply (Measure.ae_prod_iff_ae_ae (MeasurableSet.iff (hA.preimage hm)
        (hA.preimage measurable_snd))).mpr
      refine Eventually.of_forall fun t ↦ ?_
      filter_upwards [hi t] with z hz
      exact iff_of_eq hz
    have hs : ∀ᵐ p ∂R.measure.prod (volume : Measure ℝ), run R p.2 p.1 ∈ A ↔ p.1 ∈ A :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae he
    filter_upwards [Measure.ae_ae_of_ae_prod hs] with z hz
    apply propext
    constructor
    · intro hd
      obtain ⟨t,ht,ht'⟩ := (hz.and hd).exists
      exact ht.mp ht'
    · intro ha
      exact hz.mono fun _ h ↦ h.mpr ha
  · have h : ∀ t z, z ∈ D → run R t z ∈ D := by
      intro t z hz
      filter_upwards [(measurePreserving_add_right volume t).quasiMeasurePreserving.ae hz] with s hs
      rw [← run_add]
      exact hs
    intro t z
    refine ⟨fun hz ↦ ?_,h t z⟩
    simpa only [← run_add,neg_add_cancel,run_zero] using h (-t) _ hz

include S in
theorem ergodic (he : Ergodic T μ) : R.IsErgodic := by
  intro A hA hi
  obtain ⟨D,hD,hd,ht⟩ := strict_invariant S.joint hA (fun s ↦ hi (ofAdd s))
  let Q := S.base ⁻¹' D
  have hQ : MeasurableSet Q := hD.preimage S.base_measurable
  have hT : T ⁻¹' Q = Q := by
    ext y
    change S.base (T y) ∈ D ↔ S.base y ∈ D
    rw [← S.cross,ht]
  have hx : ∀ z, (S.chart z).1 ∈ Q ↔ z ∈ D := by
    intro z
    change S.base (S.chart z).1 ∈ D ↔ z ∈ D
    rw [← ht (S.chart z).2,S.chart_inverse]
  rw [eventuallyEmptyOrUniv_iff]
  rcases he.ae_empty_or_univ hQ.nullMeasurableSet (by rw [hT]) with h | h
  · right
    filter_upwards [S.project_ae h,hd] with z hz hz'
    rw [← hz']
    intro hdz
    exact (iff_of_eq hz).mp ((hx z).mpr hdz)
  · left
    filter_upwards [S.project_ae h,hd] with z hz hz'
    rw [← hz']
    exact (hx z).mp ((iff_of_eq hz).mpr trivial)

end Suspension
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesSuspensionFree -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : Mixing.System (Multiplicative ℝ) X} {μ : Measure Y} {T : Y → Y} {f : Y → ℝ}
namespace Suspension
variable (S : Suspension R μ T f)

include S in
theorem free (ha : ∀ᵐ y ∂μ, ∀ n : ℕ, 0 < n → T^[n] y ≠ y) : Free R := by
  classical
  filter_upwards [S.project_ae ha] with z hz
  have hp : ∀ s : ℝ, 0 < s → run R s z ≠ z := by
    intro s hs hsz
    let y := (S.chart z).1
    let u := (S.chart z).2
    obtain ⟨m,M,hm,hM⟩ := S.bounded
    have hex : ∃ k : ℕ, s + u < totalRoof T f (k+1) y := by
      obtain ⟨k,hk⟩ := exists_nat_gt ((s+u) / m)
      refine ⟨k,?_⟩
      have hh : ((k+1 : ℕ) : ℝ) * m ≤ totalRoof T f (k+1) y := by
        simpa [totalRoof] using
          (Finset.sum_le_sum (s := Finset.range (k+1))
            (fun i _ ↦ (hM (T^[i] y)).1) :
              ∑ _i ∈ Finset.range (k+1), m ≤ ∑ i ∈ Finset.range (k+1), f (T^[i] y))
      apply lt_of_lt_of_le _ hh
      rw [Nat.cast_add,Nat.cast_one,add_mul]
      linarith [(div_lt_iff₀ hm).mp hk]
    let n := Nat.find hex
    have hlo : totalRoof T f n y ≤ s+u := by
      by_cases hn : n = 0
      · rw [hn]
        have hu : 0 ≤ u := (S.coords z).1
        simpa [totalRoof] using add_nonneg hs.le hu
      · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [hk]
        exact le_of_not_gt (Nat.find_min hex (show k < n by omega))
    let v := s + u - totalRoof T f n y
    have hv : v ∈ Ico 0 (f (T^[n] y)) := by
      have hh : s + u < totalRoof T f n y + f (T^[n] y) := by
        rw [← show totalRoof T f (n+1) y = totalRoof T f n y + f (T^[n] y) from Finset.sum_range_succ _ _]
        exact Nat.find_spec hex
      exact ⟨sub_nonneg.mpr hlo,sub_lt_iff_lt_add'.mpr hh⟩
    have hc : (T^[n] y,v) = (y,u) := by
      rw [← S.rise _ _ hv,← S.successive_crossings,← run_add,
        show v + totalRoof T f n y = s + u from sub_add_cancel _ _,run_add]
      change S.chart (run R s (run R (S.chart z).2 (S.base (S.chart z).1))) = _
      rw [S.chart_inverse,hsz]
    have hn : n = 0 := by
      by_contra! hn
      exact hz n (Nat.pos_of_ne_zero hn) (congrArg Prod.fst hc)
    have hvu : v = u := congrArg Prod.snd hc
    simp [v,hn,totalRoof] at hvu
    linarith
  intro a b hab
  have h : ∀ r t, run R r z = run R t z → ¬ t < r := by
    intro r t hrt htr
    refine hp (r-t) (sub_pos.mpr htr) ?_
    rw [sub_eq_neg_add,run_add,hrt,← run_add,neg_add_cancel,run_zero]
  exact le_antisymm (le_of_not_gt (h a b hab)) (le_of_not_gt (h b a hab.symm))

end Suspension
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesSuspensionRounding -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : Mixing.System (Multiplicative ℝ) X} {μ : Measure Y} {T : Y → Y} {f : Y → ℝ}
namespace Suspension
variable (S : Suspension R μ T f)

def roundIndex (q : ℕ → ℕ) (a t : ℝ) (j : ℕ) : Multiplicative ℤ :=
  ofAdd ⌊(q j : ℝ) * a / t⌋

theorem round_error (q : ℕ → ℕ) (a : ℝ) {t : ℝ} (ht : t ≠ 0) (j : ℕ) :
    |(q j : ℝ) * a - ((roundIndex q a t j).toAdd : ℝ) * t| ≤ |t| := by
  let u := (q j : ℝ) * a / t
  have h : (q j : ℝ) * a - ((roundIndex q a t j).toAdd : ℝ) * t = Int.fract u * t := by
    rw [Int.fract,sub_mul]
    exact congrArg (· - (⌊u⌋ : ℝ) * t) (div_mul_cancel₀ ((q j : ℝ) * a) ht).symm
  rw [h,abs_mul,abs_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le

theorem round_escape {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    {a t : ℝ} (ha : 0 < a) (ht : t ≠ 0) :
    Tendsto (roundIndex q a t) atTop cofinite := by
  have hq' : Tendsto (fun j ↦ (q j : ℝ) * a) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hq).atTop_mul_const ha
  have hne : ∀ g : Multiplicative ℤ, ∀ᶠ j in atTop, roundIndex q a t j ≠ g := by
    intro g
    filter_upwards [hq'.eventually (eventually_gt_atTop ((g.toAdd : ℝ) * t + |t|))] with j hj
    intro he
    have he' := le_trans (le_abs_self _) (round_error q a ht j)
    rw [he] at he'
    linarith
  apply hasBasis_cofinite.tendsto_right_iff.mpr
  intro E hE
  filter_upwards [hE.eventually_all.mpr (fun g _ ↦ hne g)] with j hj
  exact fun h ↦ hj _ h rfl

end Suspension
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesSuspensionReturns -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : Mixing.System (Multiplicative ℝ) X} {μ : Measure Y} {T : Y → Y} {f : Y → ℝ}
namespace Suspension
variable (S : Suspension R μ T f)

variable [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] [IsProbabilityMeasure μ] [StandardBorelSpace X]

def BoundedDeviation (μ : Measure Y) (T : Y → Y) (f : Y → ℝ)
    (q : ℕ → ℕ) (a : ℝ) : Prop :=
  ∃ B : ℝ, ∀ j, ∀ᵐ y ∂μ, |totalRoof T f (q j) y - (q j : ℝ) * a| ≤ B

include S in
theorem full_and_finite (he : Ergodic T μ)
    (hap : ∀ᵐ y ∂μ, ∀ n : ℕ, 0 < n → T^[n] y ≠ y)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (g : ℕ → C(Y,Y)) (hg : ∀ j, ⇑(g j) = T^[q j])
    (hconv : Tendsto g atTop (𝓝 (ContinuousMap.id Y)))
    {a : ℝ} (ha : 0 < a) (hb : BoundedDeviation μ T f q a)
    {t : ℝ} (ht : t ≠ 0) :
    ∃ p ∈ freeUltrafilters (Multiplicative ℤ),
      (timeMap R t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      (∃ τ : Measure ℝ, IsProbabilityMeasure τ ∧ IsCompact τ.support ∧
        CompactAverage R t p τ) ∧
      (FiniteValues μ (fun j ↦ totalRoof T f (q j)) → FiniteTimeLimit R t p) := by
  obtain ⟨B,hB⟩ := hb
  let n := roundIndex q a t
  let d := S.displace t n q
  let K := Icc (-(B + |t|)) (B + |t|)
  have hK : ∀ j, ∀ᵐ z ∂R.measure, d j z ∈ K := by
    intro j
    filter_upwards [S.project_ae (hB j)] with z hz
    apply abs_le.mp
    exact (abs_sub_le _ ((q j : ℝ) * a) _).trans (add_le_add hz (round_error q a ht j))
  obtain ⟨p,hp,hg',⟨τ,hτ,hsub,hav⟩,hl⟩ :=
    bounded_displacements S.joint (S.free hap) (S.ergodic he)
      (S.displacement he.toMeasurePreserving g hg hconv t n)
      (round_escape hq ha ht) isCompact_Icc hK
  refine ⟨p,hp,hg',⟨τ,hτ,isCompact_Icc.of_isClosed_subset Measure.isClosed_support hsub,hav⟩,?_⟩
  rintro ⟨k,v,hv⟩
  apply hl
  refine ⟨k,fun j i ↦ v j i - ((n j).toAdd : ℝ) * t,?_⟩
  intro j
  filter_upwards [S.project_ae (hv j)] with z hz
  obtain ⟨i,hi⟩ := hz
  exact ⟨i,congrArg (· - ((n j).toAdd : ℝ) * t) hi⟩

end Suspension
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesSuspensionMean -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : Mixing.System (Multiplicative ℝ) X} {μ : Measure Y} {T : Y → Y} {f : Y → ℝ}
namespace Suspension
variable (S : Suspension R μ T f)

include S in
theorem positive_slope [IsProbabilityMeasure μ] {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    {a : ℝ} (hb : BoundedDeviation μ T f q a) : 0 < a := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨m,M,hm,hM⟩ := S.bounded
  have hq' : Tendsto (fun j ↦ (q j : ℝ) * m) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hq).atTop_mul_const hm
  obtain ⟨j,hj⟩ := (hq'.eventually (eventually_gt_atTop B)).exists
  obtain ⟨y,hy⟩ := (hB j).exists
  have hh : (q j : ℝ) * m ≤ totalRoof T f (q j) y := by
    simpa [totalRoof] using
      (Finset.sum_le_sum (s := Finset.range (q j))
        (fun i _ ↦ (hM (T^[i] y)).1) :
          ∑ _i ∈ Finset.range (q j), m ≤ ∑ i ∈ Finset.range (q j), f (T^[i] y))
  by_contra! ha
  linarith [le_trans (le_abs_self _) hy,
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (q j)) ha]

variable [AddGroup Y]

omit [MeasurableSpace Y] in
theorem translate_iterate (b y : Y) (n : ℕ) :
    (fun z ↦ z + b)^[n] y = y + n • b := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,add_assoc,succ_nsmul]

end Suspension
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesSuspensionTranslation -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : Mixing.System (Multiplicative ℝ) X} {μ : Measure Y} {T : Y → Y} {f : Y → ℝ}
namespace Suspension
variable (S : Suspension R μ T f)

variable [TopologicalSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
    [Infinite Y] [μ.IsOpenPosMeasure] [AddGroup Y] [ContinuousAdd Y]

theorem translation_free {b : Y} (he : Ergodic (fun y ↦ y + b) μ) :
    ∀ y : Y, ∀ n : ℕ, 0 < n → (fun z ↦ z + b)^[n] y ≠ y := by
  let L : Y → Y := (· + b)
  have hc : Continuous L := continuous_id.add continuous_const
  intro y n hn h
  have hid : ∀ z, L^[n] z = z := by
    intro z
    have comm : Function.Commute (fun x ↦ z - y + x) L := fun x ↦ (add_assoc _ _ _).symm
    have hp := (comm.iterate_right n) y
    change L^[n] y = y at h
    simpa only [h,sub_add_cancel] using hp.symm
  obtain ⟨w,hw⟩ := (finite_range (fun i : Fin n ↦ L^[i.1] y)).exists_notMem
  choose U V hu hv hy hw' hd using
    fun i : Fin n ↦ t2_separation (show L^[i.1] y ≠ w from fun e ↦ hw ⟨i,e⟩)
  let D := ⋃ i, U i
  let E := ⋂ i, V i
  have hD : IsOpen D := isOpen_iUnion hu
  have hE : IsOpen E := isOpen_iInter_of_finite hv
  let A := ⋂ i ∈ Finset.range n, L^[i] ⁻¹' D
  have hA : IsOpen A := isOpen_biInter_finset fun i _ ↦ hD.preimage (hc.iterate i)
  have hay : y ∈ A := by
    refine mem_iInter₂.mpr fun i hi ↦ ?_
    exact mem_iUnion.mpr ⟨⟨i,Finset.mem_range.mp hi⟩,hy _⟩
  have hec : E ⊆ Aᶜ := by
    intro z hz hza
    have hzd : z ∈ D := mem_iInter₂.mp hza 0 (Finset.mem_range.mpr hn)
    obtain ⟨i,hi⟩ := mem_iUnion.mp hzd
    exact Set.disjoint_left.mp (hd i) hi (mem_iInter.mp hz i)
  have hI : L ⁻¹' A = A := by
    ext z
    change L z ∈ A ↔ z ∈ A
    constructor
    · intro hL
      refine mem_iInter₂.mpr fun i hi ↦ ?_
      cases i with
      | zero =>
        have h' := mem_iInter₂.mp hL (n-1) (Finset.mem_range.mpr (by omega))
        change L^[n-1] (L z) ∈ D at h'
        rw [← Function.iterate_succ_apply,show (n-1).succ = n by omega,hid] at h'
        exact h'
      | succ i =>
        exact mem_iInter₂.mp hL i (Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp hi)))
    · intro hz
      refine mem_iInter₂.mpr fun i hi ↦ ?_
      change L^[i] (L z) ∈ D
      rw [← Function.iterate_succ_apply]
      have hi' := Finset.mem_range.mp hi
      by_cases h' : i.succ = n
      · rw [h',hid]
        exact mem_iInter₂.mp hz 0 (Finset.mem_range.mpr hn)
      · exact mem_iInter₂.mp hz _ (Finset.mem_range.mpr (by omega))
  rcases he.ae_empty_or_univ hA.measurableSet.nullMeasurableSet
      (show L ⁻¹' A =ᵐ[μ] A by rw [hI]) with ha | ha
  · exact (hA.measure_pos μ ⟨y,hay⟩).ne' (ae_eq_empty.mp ha)
  · exact (hE.measure_pos μ ⟨w,mem_iInter.mpr hw'⟩).ne'
      (measure_mono_null hec (ae_eq_univ.mp ha))

end Suspension
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesSuspensionProposition -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : Mixing.System (Multiplicative ℝ) X} {μ : Measure Y} {T : Y → Y} {f : Y → ℝ}
namespace Suspension
variable (S : Suspension R μ T f)

variable [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y] [IsProbabilityMeasure μ] [StandardBorelSpace X]
    [Infinite Y] [μ.IsOpenPosMeasure] [AddGroup Y] [ContinuousAdd Y]

/-- Proposition 5.12 for special flows in suspension coordinates. It applies
to translations on any infinite compact metrizable group with an invariant
probability of full support, in particular on every positive-dimensional
torus. Return of the translation to zero is uniform convergence of its
iterates. No regularity of the roof beyond the suspension data is needed. -/
theorem proposition5_12 {b : Y} (P : Suspension R μ (fun y ↦ y + b) f)
    (he : Ergodic (fun y ↦ y + b) μ)
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hconv : Tendsto (fun j ↦ q j • b) atTop (𝓝 0))
    {a : ℝ} (hb : BoundedDeviation μ (fun y ↦ y + b) f q a)
    {t : ℝ} (ht : t ≠ 0) :
    ∃ p ∈ freeUltrafilters (Multiplicative ℤ),
      (timeMap R t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      (∃ τ : Measure ℝ, IsProbabilityMeasure τ ∧ IsCompact τ.support ∧
        CompactAverage R t p τ) ∧
      (FiniteValues μ (fun j ↦ totalRoof (fun y ↦ y + b) f (q j)) → FiniteTimeLimit R t p) := by
  let shift : Y → C(Y,Y) := fun c ↦ ⟨(· + c),continuous_id.add continuous_const⟩
  have hc : Continuous shift :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.add continuous_fst)
  have h0 : shift 0 = ContinuousMap.id Y := by
    ext y
    exact add_zero y
  refine P.full_and_finite he (Eventually.of_forall (translation_free he)) hq
    (fun j ↦ shift (q j • b)) ?_ ?_ (P.positive_slope hq hb) hb ht
  · exact fun j ↦ funext fun y ↦ (translate_iterate b y (q j)).symm
  · rw [← h0]
    exact (hc.tendsto 0).comp hconv

end Suspension
end LightMixing.Flow
end
end
