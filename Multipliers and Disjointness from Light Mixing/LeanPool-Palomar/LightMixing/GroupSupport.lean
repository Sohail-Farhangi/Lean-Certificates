module

public import LightMixing.ConditionalSampling
public import LightMixing.Disjointness
public import LightMixing.SupportFactors
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.GroupTheory.Index
public import Mathlib.Probability.Independence.InfinitePi
public import Mixing.FMZDisintegration

@[expose] public section

/-! ## LightMixing.GroupsOperator -/

/-! # Koopman limits for groups without a commutativity hypothesis -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Mixing

variable {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]

private theorem groups_pullback_congr {μ : Measure X} {ν : Measure Y} {a b : X → Y}
    (ha : MeasurePreserving a μ ν) (hb : MeasurePreserving b μ ν) (hab : a = b)
    (f : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving a ha f = Lp.compMeasurePreserving b hb f := by
  subst b
  rfl

/-- Koopman pullback is composition by the action in the paper's convention. -/
def System.forwardUnitary (S : System G X) (g : G) : Lp ℂ 2 S.measure ≃ₗᵢ[ℂ] Lp ℂ 2 S.measure where
  __ := Lp.compMeasurePreservingₗᵢ ℂ (S.act g) (S.preserves g)
  invFun := Lp.compMeasurePreserving (E := ℂ) (p := 2) (S.act g⁻¹) (S.preserves g⁻¹)
  left_inv x := by
    change Lp.compMeasurePreserving _ (S.preserves g⁻¹)
      (Lp.compMeasurePreserving _ (S.preserves g) x) = x
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact (groups_pullback_congr _ (MeasurePreserving.id S.measure)
      (by rw [← S.act_mul, mul_inv_cancel, S.act_one]) x).trans
      (Lp.compMeasurePreserving_id_apply x)
  right_inv x := by
    change Lp.compMeasurePreserving _ (S.preserves g)
      (Lp.compMeasurePreserving _ (S.preserves g⁻¹) x) = x
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact (groups_pullback_congr _ (MeasurePreserving.id S.measure)
      (by rw [← S.act_mul, inv_mul_cancel, S.act_one]) x).trans
      (Lp.compMeasurePreserving_id_apply x)

/-- The opposite group accounts for the order in composition of pullbacks. -/
def System.opRep (S : System G X) :
    Gᵐᵒᵖ →* (Lp ℂ 2 S.measure ≃ₗᵢ[ℂ] Lp ℂ 2 S.measure) where
  toFun g := S.forwardUnitary g.unop
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    change Lp.compMeasurePreserving _ (S.preserves 1) x = x
    exact (groups_pullback_congr _ (MeasurePreserving.id S.measure) S.act_one x).trans
      (Lp.compMeasurePreserving_id_apply x)
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    change Lp.compMeasurePreserving _ (S.preserves (h.unop * g.unop)) x =
      Lp.compMeasurePreserving _ (S.preserves g.unop)
        (Lp.compMeasurePreserving _ (S.preserves h.unop) x)
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact groups_pullback_congr _ _ (S.act_mul _ _) x

def System.groupLimit (S : System G X) (p : Ultrafilter G) :
    Lp ℂ 2 S.measure →L[ℂ] Lp ℂ 2 S.measure :=
  ultrafilterOperator S.opRep (p.map MulOpposite.op)

theorem System.groupLimit_coeff (S : System G X) (p : Ultrafilter G)
    (x y : Lp ℂ 2 S.measure) :
    Tendsto (fun g ↦ inner ℂ x (S.forwardUnitary g y)) (p : Filter G)
      (𝓝 (inner ℂ x (S.groupLimit p y))) := by
  have h := tendsto_ultrafilterOperator_coeff S.opRep (p.map MulOpposite.op) x y
  rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff] at h
  exact h

/-- The change of variables works for both equivariant factor maps and a
single group element intertwining an action with its conjugate. -/
theorem System.groupLimit_intertwine {S : System G X} {T : System G Y}
    (f : X → Y) (hf : MeasurePreserving f S.measure T.measure)
    (k : G → G) (he : ∀ g, f ∘ S.act (k g) = T.act g ∘ f)
    (p : Ultrafilter G) (v : Lp ℂ 2 T.measure) :
    Lp.compMeasurePreserving f hf (T.groupLimit p v) =
      S.groupLimit (p.map k) (Lp.compMeasurePreserving f hf v) := by
  let J := (Lp.compMeasurePreservingₗᵢ ℂ f hf (E := ℂ) (p := 2)).toContinuousLinearMap
  have hJ (g : G) : J (T.forwardUnitary g v) = S.forwardUnitary (k g) (J v) := by
    change Lp.compMeasurePreserving f hf (Lp.compMeasurePreserving _ (T.preserves g) v) =
      Lp.compMeasurePreserving _ (S.preserves (k g)) (Lp.compMeasurePreserving f hf v)
    rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
    exact groups_pullback_congr _ _ (he g).symm v
  change J (T.groupLimit p v) = S.groupLimit (p.map k) (J v)
  apply ext_inner_left ℂ
  intro w
  have h := T.groupLimit_coeff p (J.adjoint w) v
  simp_rw [ContinuousLinearMap.adjoint_inner_left,hJ] at h
  have h' := S.groupLimit_coeff (p.map k) w (J v)
  rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff] at h'
  exact tendsto_nhds_unique h h'

/-- Conjugation permutes all escaping limits. -/
theorem System.groupLimit_conjugate (S : System G X) (g : G)
    (p : Ultrafilter G) (v : Lp ℂ 2 S.measure) :
    S.forwardUnitary g (S.groupLimit p v) =
      S.groupLimit (p.map (fun k ↦ g⁻¹ * k * g)) (S.forwardUnitary g v) := by
  apply System.groupLimit_intertwine (S.act g) (S.preserves g)
  intro k
  rw [← S.act_mul,← S.act_mul,← mul_assoc,mul_inv_cancel_left]

end Mixing
end
end

/-! ## LightMixing.GroupsCorrelation -/

/-! # Correlations, supports and adjointness for arbitrary groups -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Mixing

variable {G X : Type*} [Group G] [m : MeasurableSpace X]

def groupIndicator (S : System G X) {A : Set X} (hA : MeasurableSet A) :
    Lp ℂ 2 S.measure := indicatorConstLp 2 hA (measure_ne_top _ _) 1

theorem forwardUnitary_event_coeff (S : System G X) (g : G) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    inner ℂ (groupIndicator S hA) (S.forwardUnitary g (groupIndicator S hB)) =
      (S.measure.real (A ∩ S.act g ⁻¹' B) : ℂ) := by
  change inner ℂ (groupIndicator S hA)
    (Lp.compMeasurePreserving (S.act g) (S.preserves g) (groupIndicator S hB)) = _
  rw [groupIndicator, groupIndicator, Lp.indicatorConstLp_compMeasurePreserving]
  exact L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _

namespace System

variable (S : System G X)

/-- Event correlations are bounded away from zero along the filter. -/
def GroupLightAt (l : Filter G) : Prop :=
  ∀ (A B : Set X), MeasurableSet A → MeasurableSet B →
    0 < S.measure A → 0 < S.measure B →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ g in l, c ≤ S.measure.real (A ∩ S.act g ⁻¹' B)

def GroupLightAlong (p : Ultrafilter G) : Prop := S.GroupLightAt p
def GroupLight : Prop := S.GroupLightAt cofinite

/-- Real part of the L² limit on an indicator. -/
def groupEvent (p : Ultrafilter G) {A : Set X} (hA : MeasurableSet A) (x : X) : ℝ :=
  (S.groupLimit p (groupIndicator S hA) x).re

theorem measurable_groupEvent (p : Ultrafilter G) {A : Set X} (hA : MeasurableSet A) :
    Measurable (S.groupEvent p hA) :=
  Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable _).measurable

theorem integrable_groupEvent (p : Ultrafilter G) {A : Set X} (hA : MeasurableSet A) :
    Integrable (S.groupEvent p hA) S.measure :=
  ((Lp.memLp (S.groupLimit p (groupIndicator S hA))).integrable
    (by norm_num)).re

variable (p : Ultrafilter G) {A B : Set X}

theorem setIntegral_groupEvent (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ x in A, S.groupEvent p hB x ∂S.measure =
      (inner ℂ (groupIndicator S hA) (S.groupLimit p (groupIndicator S hB))).re := by
  let w := S.groupLimit p (groupIndicator S hB)
  have hw : Integrable (fun x ↦ w x) S.measure := (Lp.memLp w).integrable (by norm_num)
  change (∫ x in A, RCLike.re (w x) ∂S.measure) = (inner ℂ (groupIndicator S hA) w).re
  rw [integral_re hw.integrableOn, groupIndicator, L2.inner_indicatorConstLp_one]
  rfl

theorem tendsto_groupEvent (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (p : Filter G)
      (𝓝 (∫ x in A, S.groupEvent p hB x ∂S.measure)) := by
  rw [S.setIntegral_groupEvent p hA hB]
  simpa only [Function.comp_def, forwardUnitary_event_coeff, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp
      (S.groupLimit_coeff p (groupIndicator S hA) (groupIndicator S hB))

theorem groupEvent_nonneg (hB : MeasurableSet B) : 0 ≤ᵐ[S.measure] S.groupEvent p hB := by
  apply ae_nonneg_of_forall_setIntegral_nonneg (S.integrable_groupEvent p hB)
  exact fun _ hA _ ↦ ge_of_tendsto (S.tendsto_groupEvent p hA hB)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)

theorem integral_groupEvent (hB : MeasurableSet B) :
    ∫ x, S.groupEvent p hB x ∂S.measure = S.measure.real B := by
  have h := S.tendsto_groupEvent p MeasurableSet.univ hB
  simp only [univ_inter, Measure.restrict_univ,
    fun g ↦ (S.preserves g).measureReal_preimage hB.nullMeasurableSet] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem setIntegral_groupEvent_flip (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ x in A, S.groupEvent p hB x ∂S.measure =
    ∫ x in B, S.groupEvent (inverseUltrafilter p) hA x ∂S.measure := by
  have ht := S.tendsto_groupEvent (inverseUltrafilter p) hB hA
  rw [inverseUltrafilter,Ultrafilter.coe_map,Filter.tendsto_map'_iff] at ht
  apply tendsto_nhds_unique (S.tendsto_groupEvent p hA hB)
  apply ht.congr'
  filter_upwards with g
  change S.measure.real (B ∩ S.act g⁻¹ ⁻¹' A) = _
  rw [← (S.preserves g).measureReal_preimage
    (hB.inter ((S.preserves g⁻¹).measurable hA)).nullMeasurableSet,preimage_inter,
    ← preimage_comp,← S.act_mul,inv_mul_cancel,S.act_one,preimage_id,inter_comm]

/-- A zero rectangle is precisely an a.e. containment in the complementary support. -/
theorem groupZero_iff_misses (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ x in A, S.groupEvent p hB x ∂S.measure) = 0 ↔
      A ≤ᵐ[S.measure] {x | 0 < S.groupEvent p hB x}ᶜ := by
  have hn := S.groupEvent_nonneg p hB
  rw [integral_eq_zero_iff_of_nonneg_ae
    (hn.filter_mono (ae_mono Measure.restrict_le_self))
    (S.integrable_groupEvent p hB).integrableOn]
  change (∀ᵐ x ∂S.measure.restrict A, S.groupEvent p hB x = 0) ↔ _
  rw [ae_restrict_iff' hA]
  constructor
  · intro h
    filter_upwards [h] with x hx
    intro hxA
    exact not_lt_of_ge (hx hxA).le
  · intro h
    filter_upwards [h,hn] with x hx hx0
    intro hxA
    exact le_antisymm (le_of_not_gt (hx hxA)) hx0

theorem groupMisses_iff_flip (hA : MeasurableSet A) (hB : MeasurableSet B) :
    A ≤ᵐ[S.measure] {x | 0 < S.groupEvent p hB x}ᶜ ↔
    B ≤ᵐ[S.measure] {x | 0 < S.groupEvent (inverseUltrafilter p) hA x}ᶜ := by
  rw [← S.groupZero_iff_misses p hA hB, ← S.groupZero_iff_misses _ hB hA,
    S.setIntegral_groupEvent_flip p hA hB]

theorem groupLightAlong_iff_groupEvent :
    S.GroupLightAlong p ↔
      ∀ (B : Set X) (hB : MeasurableSet B), 0 < S.measure B →
        ∀ᵐ x ∂S.measure, 0 < S.groupEvent p hB x := by
  constructor
  · intro h B hB hpos
    by_contra hn
    let A := {x | 0 < S.groupEvent p hB x}ᶜ
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_const (S.measurable_groupEvent p hB)).compl
    have hposA : 0 < S.measure A := pos_iff_ne_zero.mpr fun hz ↦ hn (ae_iff.mpr hz)
    obtain ⟨c,hc,hl⟩ := h A B hA hB hposA hpos
    have hz := (S.groupZero_iff_misses p hA hB).mpr (EventuallyLE.rfl)
    exact hc.not_ge (hz ▸ ge_of_tendsto (S.tendsto_groupEvent p hA hB) hl)
  · intro h A B hA hB ha hb
    have hn : 0 < ∫ x in A, S.groupEvent p hB x ∂S.measure := by
      apply lt_of_le_of_ne (ge_of_tendsto (S.tendsto_groupEvent p hA hB)
        (Eventually.of_forall fun _ ↦ measureReal_nonneg))
      intro he
      have ht := (S.groupZero_iff_misses p hA hB).mp he.symm
      apply ha.ne'
      have hnull : ∀ᵐ x ∂S.measure, x ∉ A := by
        filter_upwards [ht,h B hB hb] with x hx hp using fun hax ↦ hx hax hp
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull
    obtain ⟨c,hc,hl⟩ := exists_between hn
    exact ⟨c,hc,(S.tendsto_groupEvent p hA hB).eventually (le_mem_nhds hl)⟩

theorem groupLight_iff_free :
    S.GroupLight ↔ ∀ q ∈ freeUltrafilters G, S.GroupLightAlong q := by
  constructor
  · intro h q hq A B hA hB ha hb
    obtain ⟨c,hc,hl⟩ := h A B hA hB ha hb
    exact ⟨c,hc,hl.filter_mono hq⟩
  · intro h A B hA hB ha hb
    let u := fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)
    by_contra hn
    have hz : MapClusterPt 0 cofinite u := by
      apply Filter.inf_neBot_iff.mpr
      intro V hV W hW
      obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
      have hf : ∃ᶠ g in cofinite, u g < ε := by
        intro hbad
        exact hn ⟨ε,hε,hbad.mono fun _ hg ↦ le_of_not_gt hg⟩
      obtain ⟨g,hg,hu⟩ := frequently_iff.mp hf (show u ⁻¹' W ∈ cofinite from hW)
      have hu' : u g ∈ Metric.ball (0 : ℝ) ε := by
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg
          (show 0 ≤ u g from measureReal_nonneg)] using hu
      exact ⟨u g,hsub hu',hg⟩
    obtain ⟨q,hq,h0⟩ := mapClusterPt_iff_ultrafilter.mp hz
    obtain ⟨c,hc,hl⟩ := h q hq A B hA hB ha hb
    exact hc.not_ge (ge_of_tendsto h0 hl)

end System

end Mixing
end
end

/-! ## LightMixing.GroupsSupport -/

/-! # Support factors and conjugation-invariant families -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Mixing

variable {G X Y : Type*} [Group G] [m : MeasurableSpace X] [MeasurableSpace Y]

def ConjugationStable (P : Set (Ultrafilter G)) : Prop :=
  ∀ g : G, ∀ p ∈ P, p.map (fun k ↦ g⁻¹ * k * g) ∈ P

theorem free_conjugationStable (G : Type*) [Group G] :
    ConjugationStable (freeUltrafilters G) := by
  intro g p hp
  have hi : Function.Injective (fun k : G ↦ g⁻¹ * k * g) :=
    fun _ _ h ↦ mul_left_cancel (mul_right_cancel h)
  change (p.map (fun k ↦ g⁻¹ * k * g) : Filter G) ≤ cofinite
  rw [Ultrafilter.coe_map]
  exact hi.tendsto_cofinite.mono_left hp

namespace System

variable (S : System G X)

/-- The support algebra for the prescribed family of ultrafilters. -/
@[instance_reducible]
def groupSupports (P : Set (Ultrafilter G)) : MeasurableSpace X :=
  MeasurableSpace.generateFrom {A | (MeasurableSet A ∧ S.measure A = 0) ∨
    ∃ p ∈ P, ∃ B : Set X, ∃ hB : MeasurableSet B, A = {x | 0 < S.groupEvent p hB x}}

def GroupGenerated (P : Set (Ultrafilter G)) : Prop := S.groupSupports P = m

variable (P : Set (Ultrafilter G))

theorem groupSupports_le : S.groupSupports P ≤ m := by
  apply MeasurableSpace.generateFrom_le
  rintro A (⟨hA,_⟩ | ⟨p,_,B,hB,rfl⟩)
  · exact hA
  exact measurableSet_lt measurable_const (S.measurable_groupEvent p hB)

theorem groupSupports_measurableSet_null {A : Set X} (hA : MeasurableSet A)
    (hn : S.measure A = 0) : MeasurableSet[S.groupSupports P] A :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨hA, hn⟩)

theorem groupSupports_measurableSet_pos {p : Ultrafilter G} (hp : p ∈ P)
    {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet[S.groupSupports P] {x | 0 < S.groupEvent p hA x} :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨p,hp,A,hA,rfl⟩)

theorem groupSupports_measurableSet_of_ae_eq {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet[S.groupSupports P] B) (he : A =ᵐ[S.measure] B) :
    MeasurableSet[S.groupSupports P] A := by
  have hBm := S.groupSupports_le P B hB
  have h₁ := S.groupSupports_measurableSet_null P (hA.diff hBm) (ae_le_set.mp he.le)
  have h₂ := S.groupSupports_measurableSet_null P (hBm.diff hA) (ae_le_set.mp he.symm.le)
  rw [show A = (A \ B) ∪ (B \ (B \ A)) by ext; simp; tauto]
  exact h₁.union (hB.diff h₂)

end System

theorem FactorMap.groupEvent_comp {S : System G X} {T : System G Y}
    (f : FactorMap S T) (p : Ultrafilter G) {B : Set Y} (hB : MeasurableSet B) :
    S.groupEvent p (f.preserves.measurable hB) =ᵐ[S.measure]
      (T.groupEvent p hB) ∘ f.toFun := by
  have he := Lp.coeFn_compMeasurePreserving (T.groupLimit p (groupIndicator T hB)) f.preserves
  have hv : Lp.compMeasurePreserving f.toFun f.preserves (groupIndicator T hB) =
      groupIndicator S (f.preserves.measurable hB) := by
    rw [groupIndicator,Lp.indicatorConstLp_compMeasurePreserving]
    rfl
  rw [System.groupLimit_intertwine (S := S) (T := T) f.toFun f.preserves id
    f.equivariant p _,hv,Ultrafilter.map_id] at he
  filter_upwards [he] with x hx using congrArg Complex.re hx

/-- Supports pull back under factor maps, even when the family is enlarged upstairs. -/
theorem FactorMap.measurable_groupSupports {S : System G X} {T : System G Y}
    (f : FactorMap S T) {P Q : Set (Ultrafilter G)} (hPQ : P ⊆ Q) :
    @Measurable X Y (S.groupSupports Q) (T.groupSupports P) f.toFun := by
  apply @measurable_generateFrom _ _ (S.groupSupports Q)
  rintro A (⟨hA,hzero⟩ | ⟨p,hp,B,hB,rfl⟩)
  · apply S.groupSupports_measurableSet_null Q (f.preserves.measurable hA)
    rw [f.preserves.measure_preimage hA.nullMeasurableSet, hzero]
  · apply S.groupSupports_measurableSet_of_ae_eq Q
      (f.preserves.measurable (measurableSet_lt measurable_const (T.measurable_groupEvent p hB)))
      (S.groupSupports_measurableSet_pos Q (hPQ hp) (f.preserves.measurable hB))
    filter_upwards [f.groupEvent_comp p hB] with x hx
    exact congrArg (fun r : ℝ ↦ 0 < r) hx.symm

theorem System.groupEvent_conjugate (S : System G X) (g : G)
    (p : Ultrafilter G) {B : Set X} (hB : MeasurableSet B) :
    S.groupEvent p hB ∘ S.act g =ᵐ[S.measure]
      S.groupEvent (p.map (fun k ↦ g⁻¹ * k * g)) ((S.preserves g).measurable hB) := by
  have he := Lp.coeFn_compMeasurePreserving (S.groupLimit p (groupIndicator S hB)) (S.preserves g)
  have hv : S.forwardUnitary g (groupIndicator S hB) =
      groupIndicator S ((S.preserves g).measurable hB) := by
    change Lp.compMeasurePreserving _ (S.preserves g) (groupIndicator S hB) = _
    rw [groupIndicator,Lp.indicatorConstLp_compMeasurePreserving]
    rfl
  change S.forwardUnitary g (S.groupLimit p (groupIndicator S hB)) =ᵐ[S.measure]
    (S.groupLimit p (groupIndicator S hB)) ∘ S.act g at he
  rw [S.groupLimit_conjugate,hv] at he
  filter_upwards [he] with x hx using congrArg Complex.re hx.symm

theorem System.groupSupports_act_measurable (S : System G X) (P : Set (Ultrafilter G))
    (hs : ConjugationStable P) (g : G) :
    @Measurable X X (S.groupSupports P) (S.groupSupports P) (S.act g) := by
  apply @measurable_generateFrom _ _ (S.groupSupports P)
  rintro A (⟨hA,hzero⟩ | ⟨p,hp,B,hB,rfl⟩)
  · apply S.groupSupports_measurableSet_null P ((S.preserves g).measurable hA)
    rw [(S.preserves g).measure_preimage hA.nullMeasurableSet,hzero]
  apply S.groupSupports_measurableSet_of_ae_eq P
    ((S.preserves g).measurable (measurableSet_lt measurable_const (S.measurable_groupEvent p hB)))
    (S.groupSupports_measurableSet_pos P (hs g p hp) ((S.preserves g).measurable hB))
  filter_upwards [S.groupEvent_conjugate g p hB] with x hx
  exact congrArg (fun r : ℝ ↦ 0 < r) hx

/-- Maximality of the support factor, expressed on every factor map. -/
theorem FactorMap.measurable_of_groupGenerated {S : System G X} {T : System G Y}
    (f : FactorMap S T) {P : Set (Ultrafilter G)} (h : T.GroupGenerated P) :
    @Measurable X Y (S.groupSupports P) _ f.toFun := by
  have hm := f.measurable_groupSupports (Set.Subset.refl P)
  rw [show T.groupSupports P = _ from h] at hm
  exact hm

end Mixing
end
end

/-! ## LightMixing.GroupsIntrinsic -/

/-! # Idempotence using the entire conjugation-invariant family -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Mixing.System

variable {G X : Type*} [Group G] [m : MeasurableSpace X] (S : System G X)
  (P : Set (Ultrafilter G)) (hs : ConjugationStable P)

/-- The action restricted to the support σ-algebra. -/
def groupFactor : System G (WithSigma (S.groupSupports P)) := by
  change @System G X _ (S.groupSupports P)
  let μ' : @Measure X (S.groupSupports P) := S.measure.trim (S.groupSupports_le P)
  refine @System.mk G X _ (S.groupSupports P) μ' ⟨?_⟩ S.act S.act_one S.act_mul ?_
  · rw [trim_measurableSet_eq _ (@MeasurableSet.univ X (S.groupSupports P)), measure_univ]
  · intro g
    let h := S.groupSupports_le P
    have hmeas := S.groupSupports_act_measurable P hs g
    refine @MeasurePreserving.mk X X (S.groupSupports P) (S.groupSupports P)
      (S.act g) μ' μ' hmeas ?_
    refine @Measure.ext X (S.groupSupports P) _ _ ?_
    intro A hA
    rw [@Measure.map_apply X X (S.groupSupports P) (S.groupSupports P) μ' (S.act g) hmeas A hA,
      trim_measurableSet_eq h (hmeas hA), trim_measurableSet_eq h hA,
      (S.preserves g).measure_preimage (h A hA).nullMeasurableSet]

def groupFactorMap : FactorMap S (S.groupFactor P hs) :=
  ⟨id, ⟨measurable_id'' (S.groupSupports_le P), (trim_eq_map (S.groupSupports_le P)).symm⟩,
    fun _ ↦ rfl⟩

include hs in
theorem groupSupports_measurableSet_pos_inside (p : Ultrafilter G) {A : Set X}
    (hA : MeasurableSet[S.groupSupports P] A) :
    MeasurableSet[S.groupSupports P] {x | 0 < S.groupEvent p (S.groupSupports_le P A hA) x} := by
  let T := S.groupFactor P hs
  have he := (S.groupFactorMap P hs).groupEvent_comp p hA
  apply S.groupSupports_measurableSet_of_ae_eq P
    (measurableSet_lt measurable_const (S.measurable_groupEvent p _))
    (measurableSet_lt measurable_const (T.measurable_groupEvent p hA))
  filter_upwards [he] with x hx
  exact congrArg (fun r : ℝ ↦ 0 < r) hx

include hs in
/-- A support can be recovered by applying the operator to an event in the factor. -/
theorem recover_group_support (p : Ultrafilter G) (hp : p ∈ P) {A : Set X} (hA : MeasurableSet A) :
    ∃ C : Set X, ∃ hC : MeasurableSet[S.groupSupports P] C,
      {x | 0 < S.groupEvent p hA x} =ᵐ[S.measure]
        {x | 0 < S.groupEvent p (S.groupSupports_le P C hC) x} := by
  let B := {x | 0 < S.groupEvent p hA x}ᶜ
  have hB : MeasurableSet[S.groupSupports P] B :=
    (S.groupSupports_measurableSet_pos P hp hA).compl
  have hB' := S.groupSupports_le P B hB
  let C := {x | 0 < S.groupEvent (inverseUltrafilter p) hB' x}ᶜ
  have hC : MeasurableSet[S.groupSupports P] C :=
    (S.groupSupports_measurableSet_pos_inside P hs (inverseUltrafilter p) hB).compl
  have hC' := S.groupSupports_le P C hC
  let D := {x | 0 < S.groupEvent p hC' x}ᶜ
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const (S.measurable_groupEvent p hC')).compl
  have hAC : A ≤ᵐ[S.measure] C :=
    (S.groupMisses_iff_flip p hB' hA).mp EventuallyLE.rfl
  have hBD : B ≤ᵐ[S.measure] D :=
    (S.groupMisses_iff_flip p hB' hC').mpr EventuallyLE.rfl
  have hDB : D ≤ᵐ[S.measure] B :=
    (S.groupMisses_iff_flip p hD hA).mpr
      (hAC.trans ((S.groupMisses_iff_flip p hD hC').mp EventuallyLE.rfl))
  refine ⟨C,hC,?_⟩
  filter_upwards [hBD,hDB] with x h₁ h₂
  exact propext (not_iff_not.mp ⟨h₁,h₂⟩)

theorem groupSupports_idempotent : (S.groupFactor P hs).groupSupports P = S.groupSupports P := by
  let T := S.groupFactor P hs
  let F := S.groupFactorMap P hs
  apply le_antisymm (T.groupSupports_le P)
  apply MeasurableSpace.generateFrom_le
  rintro A (⟨hA,hzero⟩ | ⟨p,hp,B,hB,rfl⟩)
  · have hm := S.groupSupports_measurableSet_null P hA hzero
    apply T.groupSupports_measurableSet_null P hm
    exact (trim_measurableSet_eq (S.groupSupports_le P) hm).trans hzero
  · have ha := S.groupSupports_measurableSet_pos P hp hB
    obtain ⟨C,hC,he⟩ := S.recover_group_support P hs p hp hB
    have hc := T.groupSupports_measurableSet_pos P hp hC
    have hm := T.groupSupports_le P _ hc
    apply T.groupSupports_measurableSet_of_ae_eq P ha hc
    have hu : {x | 0 < S.groupEvent p hB x} =ᵐ[S.measure]
        {x : X | 0 < T.groupEvent p hC x} := by
      refine he.trans ?_
      filter_upwards [F.groupEvent_comp p hC] with x hx
      exact congrArg (fun r : ℝ ↦ 0 < r) hx
    rw [ae_eq_set] at hu
    apply ae_eq_set.mpr
    exact ⟨(trim_measurableSet_eq (S.groupSupports_le P) (ha.diff hm)).trans hu.1,
      (trim_measurableSet_eq (S.groupSupports_le P) (hm.diff ha)).trans hu.2⟩

theorem groupFactor_groupGenerated : (S.groupFactor P hs).GroupGenerated P :=
  S.groupSupports_idempotent P hs

end Mixing.System
end
end

/-! ## LightMixing.GroupsJoining -/

/-! # The light mixing criterion and closure under countable joinings -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Mixing

namespace System
variable {G X : Type*} [Group G] [m : MeasurableSpace X] (S : System G X)
  (P : Set (Ultrafilter G))

def TrivialGroupSupports : Prop :=
  ∀ A : Set X, MeasurableSet[S.groupSupports P] A → S.measure A = 0 ∨ S.measure Aᶜ = 0

/-- The zero-one σ-algebra, considered as a collection of subsets of the original space. -/
@[instance_reducible] private def groupsZeroOne (μ : Measure X) : MeasurableSpace X where
  MeasurableSet' A := μ A = 0 ∨ μ Aᶜ = 0
  measurableSet_empty := Or.inl (measure_empty)
  measurableSet_compl A h := by
    rw [compl_compl]
    exact h.symm
  measurableSet_iUnion f hf := by
    by_cases h : ∀ i, μ (f i) = 0
    · exact Or.inl (measure_iUnion_null h)
    · obtain ⟨i,hi⟩ := not_forall.mp h
      exact Or.inr (measure_mono_null (compl_subset_compl.mpr (subset_iUnion f i))
        ((hf i).resolve_left hi))

theorem trivialGroupSupports_iff_along :
    S.TrivialGroupSupports P ↔ ∀ p ∈ P, S.GroupLightAlong p := by
  constructor
  · intro ht p hp
    rw [S.groupLightAlong_iff_groupEvent]
    intro A hA ha
    rcases ht _ (S.groupSupports_measurableSet_pos P hp hA) with h|h
    · have hz : (univ : Set X) ≤ᵐ[S.measure] {x | 0 < S.groupEvent p hA x}ᶜ := by
        apply ae_le_set.mpr
        simpa using h
      have hzero := (S.groupZero_iff_misses p MeasurableSet.univ hA).mpr hz
      rw [Measure.restrict_univ,S.integral_groupEvent, measureReal_eq_zero_iff] at hzero
      exact (ha.ne' hzero).elim
    · exact ae_iff.mpr h
  · intro hl
    change S.groupSupports P ≤ groupsZeroOne S.measure
    apply MeasurableSpace.generateFrom_le
    rintro A (⟨_,hzero⟩ | ⟨p,hp,B,hB,rfl⟩)
    · exact Or.inl hzero
    · rcases eq_or_ne (S.measure B) 0 with h|h
      · have hz := S.integral_groupEvent p hB
        rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h] at hz
        have he := (integral_eq_zero_iff_of_nonneg_ae (S.groupEvent_nonneg p hB)
          (S.integrable_groupEvent p hB)).mp hz
        left
        have hzero : ∀ᵐ x ∂S.measure, ¬0 < S.groupEvent p hB x := by
          filter_upwards [he] with x hx using not_lt_of_ge hx.le
        simpa only [not_not] using ae_iff.mp hzero
      · exact Or.inr (ae_iff.mp ((S.groupLightAlong_iff_groupEvent p).mp (hl p hp)
          B hB (pos_iff_ne_zero.mpr h)))

theorem trivialGroupSupports_iff_light :
    S.TrivialGroupSupports (freeUltrafilters G) ↔ S.GroupLight :=
  (S.trivialGroupSupports_iff_along _).trans S.groupLight_iff_free.symm

end System



open MeasureTheory Set

section
variable {G ι : Type*} [Group G] {X : ι → Type*} [mX : ∀ i, MeasurableSpace (X i)]

/-- A joining of a family of systems is an invariant probability measure on the
product space with the given coordinate marginals. -/
structure GroupFamilyJoining (S : ∀ i, System G (X i)) (μ : Measure (∀ i, X i)) : Prop where
  probability : IsProbabilityMeasure μ
  coordinate : ∀ i, MeasurePreserving (fun x : ∀ j, X j ↦ x i) μ (S i).measure
  invariant : ∀ g, MeasurePreserving (fun x i ↦ (S i).act g (x i)) μ μ

variable {S : ∀ i, System G (X i)} {μ : Measure (∀ i, X i)}

def GroupFamilyJoining.system (h : GroupFamilyJoining S μ) : System G (∀ i, X i) where
  measure := μ
  probability := h.probability
  act g x i := (S i).act g (x i)
  act_one := by
    funext x i
    exact congrFun (S i).act_one (x i)
  act_mul g k := by
    funext x i
    exact congrFun ((S i).act_mul g k) (x i)
  preserves := h.invariant

def GroupFamilyJoining.coordinateFactor (h : GroupFamilyJoining S μ) (i : ι) :
    FactorMap h.system (S i) :=
  ⟨fun x ↦ x i, h.coordinate i, fun _ ↦ rfl⟩

end

variable {G : Type*} [Group G]

/-- Proposition 2.3. Support generation is preserved under countable joinings.
The measurable product formulation works without any restriction on the index type. -/
theorem GroupFamilyJoining.groupGenerated {ι : Type*} {W : ι → Type*}
    [∀ i, MeasurableSpace (W i)] {T : ∀ i, System G (W i)} {μ : Measure (∀ i, W i)}
    (h : GroupFamilyJoining T μ) {P : Set (Ultrafilter G)}
    (hg : ∀ i, (T i).GroupGenerated P) : h.system.GroupGenerated P := by
  apply le_antisymm (h.system.groupSupports_le P)
  have hid : @Measurable (∀ i, W i) (∀ i, W i) (h.system.groupSupports P) _ id :=
    @Measurable.of_eval _ _ _ (h.system.groupSupports P) _ _
      (fun i ↦ (h.coordinateFactor i).measurable_of_groupGenerated (hg i))
  simpa only [measurable_iff_comap_le, MeasurableSpace.comap_id] using hid

end Mixing
end
end

/-! ## LightMixing.GroupsFamily -/

/-! # Lifting countable joinings through factor maps

Take the product of the conditional probabilities over each point of the
given joining. Countability lets us impose the equivariance and fibre
conditions on every coordinate simultaneously. -/

section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ProbabilityTheory

namespace Mixing
variable {G ι : Type*} [Group G] {X Y : ι → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
  [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
  {T : ∀ i, System G (X i)} {S : ∀ i, System G (Y i)}
  (f : ∀ i, FactorMap (T i) (S i))

def groupFamilyKernel : Kernel (∀ i, Y i) (∀ i, X i) where
  toFun y := Measure.infinitePi (fun i ↦ (f i).conditionalKernel (y i))
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_squareCylinders.symm
      (isPiSystem_squareCylinders (fun _ : ι ↦ by
        intro a ha b hb _
        exact ha.inter hb) (fun _ ↦ .univ))
    rintro _ ⟨s,t,ht,rfl⟩
    have h (i : ι) : MeasurableSet (t i) := ht i (mem_univ i)
    simp_rw [Measure.infinitePi_pi _ (fun i _ ↦ h i)]
    exact s.measurable_prod fun i _ ↦
      ((f i).conditionalKernel.measurable_coe (h i)).comp (measurable_pi_apply i)

instance : IsMarkovKernel (groupFamilyKernel f) :=
  ⟨fun y ↦ by
    change IsProbabilityMeasure (Measure.infinitePi (fun i ↦ (f i).conditionalKernel (y i)))
    infer_instance⟩

theorem groupFamilyKernel_eval (y : ∀ i, Y i) (i : ι) :
    (groupFamilyKernel f y).map (fun x ↦ x i) = (f i).conditionalKernel (y i) :=
  Measure.infinitePi_map_eval _ i

variable {σ : Measure (∀ i, Y i)} (h : GroupFamilyJoining S σ)

include h in
theorem groupFamilyLift_marginal (i : ι) :
    MeasurePreserving (fun x : ∀ i, X i ↦ x i) (groupFamilyKernel f ∘ₘ σ) (T i).measure := by
  refine ⟨measurable_pi_apply i,?_⟩
  rw [Measure.map_comp _ _ (measurable_pi_apply i)]
  calc
    _ = (f i).conditionalKernel ∘ₘ (σ.map fun y ↦ y i) := by
      rw [Measure.bind_map (measurable_pi_apply i).aemeasurable
        (f i).conditionalKernel.aemeasurable]
      congr
      funext y
      rw [Kernel.map_apply _ (measurable_pi_apply i)]
      exact groupFamilyKernel_eval f y i
    _ = _ := by rw [(h.coordinate i).map_eq, (f i).comp_conditionalKernel]

variable [Countable ι]
include h in
theorem groupFamilyLift_invariant (g : G) :
    MeasurePreserving (fun x : ∀ i, X i ↦ fun i ↦ (T i).act g (x i))
      (groupFamilyKernel f ∘ₘ σ) (groupFamilyKernel f ∘ₘ σ) := by
  let a := fun (x : ∀ i, X i) i ↦ (T i).act g (x i)
  have ha : Measurable a := Measurable.of_eval fun i ↦
    ((T i).preserves g).measurable.comp (measurable_pi_apply i)
  refine ⟨ha,?_⟩
  rw [Measure.map_comp _ _ ha]
  let b := fun (y : ∀ i, Y i) i ↦ (S i).act g (y i)
  have hb : MeasurePreserving b σ σ := h.invariant g
  have he : ∀ᵐ y ∂σ, ∀ i, ((f i).conditionalKernel (y i)).map ((T i).act g) =
      (f i).conditionalKernel (b y i) := ae_all_iff.mpr fun i ↦
        (h.coordinate i).quasiMeasurePreserving.ae ((f i).ae_conditionalKernel_equivariant g)
  calc
    _ = (σ.map b).bind (groupFamilyKernel f) := by
      rw [Measure.bind_map hb.measurable.aemeasurable (groupFamilyKernel f).aemeasurable]
      apply Measure.bind_congr_right
      filter_upwards [he] with y hy
      rw [Kernel.map_apply _ ha]
      exact (Measure.infinitePi_map_pi (fun i ↦ (f i).conditionalKernel (y i))
        (f := fun i ↦ (T i).act g) (fun i ↦ ((T i).preserves g).measurable)).trans
        (by simp_rw [hy]; rfl)
    _ = _ := by rw [hb.map_eq]

variable [∀ i, StandardBorelSpace (Y i)]

include h in
theorem groupFamilyLift_projection :
    MeasurePreserving (fun x : ∀ i, X i ↦ fun i ↦ (f i).toFun (x i))
      (groupFamilyKernel f ∘ₘ σ) σ := by
  let a := fun (x : ∀ i, X i) i ↦ (f i).toFun (x i)
  have ha : Measurable a := Measurable.of_eval fun i ↦
    (f i).preserves.measurable.comp (measurable_pi_apply i)
  refine ⟨ha,?_⟩
  rw [Measure.map_comp _ _ ha]
  have he : ∀ᵐ y ∂σ, ∀ i, ∀ᵐ x ∂(f i).conditionalKernel (y i), (f i).toFun x = y i :=
    ae_all_iff.mpr fun i ↦ (h.coordinate i).quasiMeasurePreserving.ae
      (f i).ae_conditionalKernel_fibre
  refine Eq.trans (Measure.bind_congr_right (g := Measure.dirac) ?_) Measure.bind_dirac
  filter_upwards [he] with y hy
  rw [Kernel.map_apply _ ha]
  have he' : a =ᵐ[groupFamilyKernel f y] fun _ ↦ y := by
    have h' : ∀ᵐ x ∂groupFamilyKernel f y, ∀ i, a x i = y i := by
      apply ae_all_iff.mpr
      intro i
      have hm : MeasurePreserving (fun x : ∀ i, X i ↦ x i) (groupFamilyKernel f y)
          ((f i).conditionalKernel (y i)) :=
        ⟨measurable_pi_apply i, groupFamilyKernel_eval f y i⟩
      exact hm.quasiMeasurePreserving.ae (hy i)
    filter_upwards [h'] with x hx using funext hx
  rw [Measure.map_congr he',Measure.map_const,measure_univ,one_smul]

include h f in
theorem GroupFamilyJoining.exists_lift :
    ∃ (τ : Measure (∀ i, X i)) (j : GroupFamilyJoining T τ),
      Nonempty (FactorMap j.system h.system) := by
  have := h.probability
  let j : GroupFamilyJoining T (groupFamilyKernel f ∘ₘ σ) :=
    ⟨inferInstance,groupFamilyLift_marginal f h,groupFamilyLift_invariant f h⟩
  refine ⟨_,j,⟨⟨_,groupFamilyLift_projection f h,?_⟩⟩⟩
  intro g
  funext x i
  exact congrFun ((f i).equivariant g) (x i)

end Mixing
end
end

/-! ## LightMixing.GroupsClosure -/

/-! # The characteristic class generated by support-generated systems

The witness for membership is a standard Borel support-generated extension.
Products indexed by countable types remain within the chosen universe. -/

section
noncomputable section

open MeasureTheory Set
namespace Mixing
universe u

variable {G : Type*} [Group G]

/-- A standard Borel presentation of an extension witnessing membership in
the factor closure of the support-generated systems. -/
structure GroupCover (P : Set (Ultrafilter G)) {Y : Type u} [MeasurableSpace Y]
    (S : System G Y) where
  space : Type u
  [meas : MeasurableSpace space]
  [standard : StandardBorelSpace space]
  [inh : Nonempty space]
  extension : System G space
  generated : extension.GroupGenerated P
  factor : FactorMap extension S

attribute [instance] GroupCover.meas GroupCover.standard GroupCover.inh

def System.InGroupClosure {Y : Type u} [MeasurableSpace Y] (S : System G Y)
    (P : Set (Ultrafilter G)) : Prop := Nonempty (GroupCover P S)

variable {P : Set (Ultrafilter G)}
  {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
  {T : System G X} {S : System G Y}

theorem System.inGroupClosure_of_generated [StandardBorelSpace X]
    (hg : T.GroupGenerated P) : T.InGroupClosure P := by
  have : Nonempty X := ⟨(Filter.Eventually.exists (Filter.Eventually.of_forall (f := ae T.measure) (fun _ ↦ True.intro))).choose⟩
  exact ⟨{ space := X, extension := T, generated := hg
           factor := ⟨id,MeasurePreserving.id _,fun _ ↦ rfl⟩ }⟩

theorem FactorMap.inGroupClosure (f : FactorMap T S) (ht : T.InGroupClosure P) :
    S.InGroupClosure P := by
  obtain ⟨c⟩ := ht
  exact ⟨{ space := c.space, extension := c.extension, generated := c.generated
           factor := f.comp c.factor }⟩

/-- Closure under arbitrary countable invariant joinings, including dependent
families of distinct phase spaces. -/
theorem GroupFamilyJoining.inGroupClosure {ι : Type u} [Countable ι]
    {Z : ι → Type u} [∀ i, MeasurableSpace (Z i)] [∀ i, StandardBorelSpace (Z i)]
    {V : ∀ i, System G (Z i)} {σ : Measure (∀ i, Z i)} (h : GroupFamilyJoining V σ)
    (hc : ∀ i, (V i).InGroupClosure P) : h.system.InGroupClosure P := by
  let c (i : ι) : GroupCover P (V i) := Classical.choice (hc i)
  obtain ⟨τ,j,⟨f⟩⟩ := GroupFamilyJoining.exists_lift (fun i ↦ (c i).factor) h
  exact f.inGroupClosure (System.inGroupClosure_of_generated
    (j.groupGenerated (fun i ↦ (c i).generated)))

/-- Minimality already follows from closure under factors alone. Together
with the two closure theorems this identifies the characteristic closure. -/
theorem System.InGroupClosure.minimal
    (D : ∀ {W : Type u} [MeasurableSpace W], System G W → Prop)
    (hg : ∀ {W : Type u} [MeasurableSpace W] [StandardBorelSpace W] (R : System G W),
      R.GroupGenerated P → D R)
    (hf : ∀ {W : Type u} [MeasurableSpace W] [StandardBorelSpace W] {R : System G W},
      FactorMap R S → D R → D S)
    (hs : S.InGroupClosure P) : D S := by
  obtain ⟨c⟩ := hs
  exact hf c.factor (hg c.extension c.generated)

end Mixing
end
end

/-! ## LightMixing.GroupsOrbit -/

/-! # Orbit names for general acting groups -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Mixing

def FactorMap.groupPullback {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]
    {S : System G X} {T : System G Y} (f : FactorMap S T) :
    Lp ℂ 2 T.measure →ₗᵢ[ℂ] Lp ℂ 2 S.measure :=
  Lp.compMeasurePreservingₗᵢ ℂ f.toFun f.preserves

variable {G X : Type*} [Group G] [MeasurableSpace X]

/-- The orbit observations associated with a sequence of L² functions. -/
def System.groupObserve (S : System G X) (v : ℕ → Lp ℂ 2 S.measure) :
    X → (G × ℕ → ℂ) :=
  fun x i ↦ v i.2 (S.act i.1 x)

theorem System.groupObserve_measurable (S : System G X) (v : ℕ → Lp ℂ 2 S.measure) :
    Measurable (S.groupObserve v) := by
  apply Measurable.of_eval
  intro i
  exact (Lp.stronglyMeasurable (v i.2)).measurable.comp (S.preserves i.1).measurable

/-- Translation of the group coordinate of an orbit observation. -/
def groupShiftObservation (g : G) (y : G × ℕ → ℂ) : G × ℕ → ℂ :=
  fun i ↦ y (i.1 * g, i.2)

theorem System.groupObserve_equivariant (S : System G X) (v : ℕ → Lp ℂ 2 S.measure) (g : G) :
    S.groupObserve v ∘ S.act g = groupShiftObservation g ∘ S.groupObserve v := by
  funext x i
  change v i.2 (S.act i.1 (S.act g x)) = v i.2 (S.act (i.1 * g) x)
  rw [S.act_mul]
  rfl

/-- The shift system of the observed names of a sequence of L² functions.
Its underlying space is standard Borel because the coordinate set is countable. -/
def System.groupObservationSystem (S : System G X) (v : ℕ → Lp ℂ 2 S.measure) :
    System G (G × ℕ → ℂ) where
  measure := S.measure.map (S.groupObserve v)
  probability := (Measure.isProbabilityMeasure_map_iff (S.groupObserve_measurable v).aemeasurable).2
    S.probability
  act := groupShiftObservation
  act_one := by funext y i; simp [groupShiftObservation]
  act_mul g h := by funext y i; simp [groupShiftObservation, mul_assoc]
  preserves g := by
    have hm : Measurable (groupShiftObservation (G := G) g) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i.1 * g, i.2)
    refine ⟨hm, ?_⟩
    rw [Measure.map_map hm (S.groupObserve_measurable v), ← S.groupObserve_equivariant v g,
      ← Measure.map_map (S.groupObserve_measurable v) (S.preserves g).measurable,
      (S.preserves g).map_eq]

def System.groupObservationFactor (S : System G X) (v : ℕ → Lp ℂ 2 S.measure) :
    FactorMap S (S.groupObservationSystem v) :=
  ⟨S.groupObserve v, ⟨S.groupObserve_measurable v, rfl⟩, S.groupObserve_equivariant v⟩

theorem System.groupObservation_mem_range (S : System G X) (v : ℕ → Lp ℂ 2 S.measure)
    (n : ℕ) : v n ∈ Set.range (S.groupObservationFactor v).groupPullback := by
  let F := S.groupObservationFactor v
  let f : (G × ℕ → ℂ) → ℂ := fun y ↦ y (1, n)
  have hf : Measurable f := measurable_pi_apply (1, n)
  have hcomp : f ∘ F.toFun = (v n : X → ℂ) := by
    funext x
    change v n (S.act 1 x) = v n x
    rw [S.act_one]
    rfl
  have hm : MemLp f 2 (S.groupObservationSystem v).measure := by
    have hh : MemLp (f ∘ F.toFun) 2 S.measure := hcomp.symm ▸ Lp.memLp (v n)
    change MemLp f 2 (S.measure.map F.toFun)
    exact (memLp_map_measure_iff hf.aestronglyMeasurable F.preserves.aemeasurable).2 hh
  refine ⟨hm.toLp f, Lp.ext ?_⟩
  exact (Lp.coeFn_compMeasurePreserving (hm.toLp f) F.preserves).trans
    ((F.preserves.quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp).trans
      (EventuallyEq.of_eq hcomp))


end Mixing
end
end

/-! ## LightMixing.GroupsStandard -/

/-! # A standard Borel support model and separating witness -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Mixing

open TopologicalSpace

variable {G X Y : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]
  {S : System G X} {T : System G Y}

theorem System.groupEvent_congr (S : System G X) (p : Ultrafilter G)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (he : A =ᵐ[S.measure] B) : S.groupEvent p hA = S.groupEvent p hB := by
  have hv : groupIndicator S hA = groupIndicator S hB := by
    apply Lp.ext
    filter_upwards [he, indicatorConstLp_coeFn (p := 2) (hs := hA)
      (hμs := measure_ne_top S.measure A) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (hs := hB)
      (hμs := measure_ne_top S.measure B) (c := (1 : ℂ))] with x hx ha hb
    refine ha.trans (Eq.trans ?_ hb.symm)
    have : x ∈ A ↔ x ∈ B := Iff.of_eq hx
    by_cases h : x ∈ A
    · simp [h,this.mp h]
    · simp [h,mt this.mpr h]
  unfold groupEvent
  rw [hv]

/-- Surjectivity on L² realizes every event modulo null sets. -/
theorem FactorMap.groupEvent_of_surjective (F : FactorMap S T) (hs : Function.Surjective F.groupPullback)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ B : Set Y, MeasurableSet B ∧ A =ᵐ[S.measure] F.toFun ⁻¹' B := by
  obtain ⟨w,hw⟩ := hs (groupIndicator S hA)
  refine ⟨{y | w y = 1},measurableSet_eq_fun (Lp.stronglyMeasurable w).measurable
    measurable_const,?_⟩
  have he : (groupIndicator S hA : X → ℂ) =ᵐ[S.measure] w ∘ F.toFun := by
    rw [← hw]
    exact Lp.coeFn_compMeasurePreserving w F.preserves
  filter_upwards [he, indicatorConstLp_coeFn (p := 2) (hs := hA)
    (hμs := measure_ne_top S.measure A) (c := (1 : ℂ))] with x hx ha
  change (x ∈ A) = (w (F.toFun x) = 1)
  rw [show w (F.toFun x) = _ from hx.symm.trans ha]
  by_cases h : x ∈ A <;> simp [h]

theorem FactorMap.groupGenerated_of_surjective (F : FactorMap S T) (hs : Function.Surjective F.groupPullback)
    {P : Set (Ultrafilter G)} (hg : S.GroupGenerated P) : T.GroupGenerated P := by
  have hi : S.groupSupports P ≤ aePullback S.measure F.toFun (T.groupSupports P) := by
    apply MeasurableSpace.generateFrom_le
    rintro A (⟨_,hzero⟩|⟨p,hp,B,hB,rfl⟩)
    · refine ⟨∅,@MeasurableSet.empty _ (T.groupSupports P),?_⟩
      simpa [ae_eq_set] using hzero
    · obtain ⟨C,hC,he⟩ := F.groupEvent_of_surjective hs hB
      refine ⟨_, T.groupSupports_measurableSet_pos P hp hC,?_⟩
      rw [S.groupEvent_congr p hB (F.preserves.measurable hC) he]
      filter_upwards [F.groupEvent_comp p hC] with x hx
      exact congrArg (fun z : ℝ ↦ 0 < z) hx
  rw [show S.groupSupports P = _ from hg] at hi
  apply le_antisymm (T.groupSupports_le P)
  intro A hA
  obtain ⟨B,hB,he⟩ := hi _ (F.preserves.measurable hA)
  apply T.groupSupports_measurableSet_of_ae_eq P hA hB
  have hm := T.groupSupports_le P B hB
  rw [ae_eq_set] at he ⊢
  rw [← F.preserves.measure_preimage (hA.diff hm).nullMeasurableSet,
      ← F.preserves.measure_preimage (hm.diff hA).nullMeasurableSet]
  exact he

theorem System.dense_groupObservation_surjective (S : System G X)
    [SeparableSpace (Lp ℂ 2 S.measure)] :
    Function.Surjective (S.groupObservationFactor (denseSeq _)).groupPullback := by
  let F := S.groupObservationFactor (denseSeq _)
  have hr : range (denseSeq (Lp ℂ 2 S.measure)) ⊆ range F.groupPullback := by
    rintro _ ⟨n,rfl⟩
    exact S.groupObservation_mem_range _ n
  exact fun v ↦ closure_minimal hr F.groupPullback.isometry.isClosedEmbedding.isClosed_range
    (denseRange_denseSeq _ v)

/-- A countable system can use this standard Borel shift model even when
the original support σ-algebra includes all ambient measurable null sets. -/
theorem System.exists_standard_groupSupport (S : System G X)
    [SecondCountableTopology (Lp ℂ 2 S.measure)] (P : Set (Ultrafilter G))
    (hst : ConjugationStable P) :
    ∃ (U : System G (G × ℕ → ℂ)) (F : FactorMap S U),
      U.GroupGenerated P ∧
      @Measurable X _ (S.groupSupports P) _ F.toFun ∧
      ∀ A : Set X, MeasurableSet[S.groupSupports P] A →
        ∃ B, MeasurableSet B ∧ A =ᵐ[S.measure] F.toFun ⁻¹' B := by
  let R := S.groupFactor P hst
  let H := S.groupFactorMap P hst
  have : SeparableSpace (Lp ℂ 2 R.measure) := H.groupPullback.isometry.isEmbedding.separableSpace
  let F := R.groupObservationFactor (denseSeq _)
  have hs : Function.Surjective F.groupPullback := R.dense_groupObservation_surjective
  refine ⟨_,F.comp H,F.groupGenerated_of_surjective hs (S.groupFactor_groupGenerated P hst),
    F.preserves.measurable,?_⟩
  intro A hA
  obtain ⟨B,hB,he⟩ := F.groupEvent_of_surjective hs (A := A) hA
  exact ⟨B,hB,H.preserves.quasiMeasurePreserving.ae_eq_comp he⟩

end Mixing


namespace Mixing.System
variable {G X : Type*} [Group G] [MeasurableSpace X] (S : System G X)
  [MeasurableSpace.CountablyGenerated X]

theorem exists_groupSupport_witness (P : Set (Ultrafilter G)) (hst : ConjugationStable P)
    (h : ¬ S.TrivialGroupSupports P) :
    ∃ (U : System G (G × ℕ → ℂ)) (F : FactorMap S U), U.GroupGenerated P ∧
      @Measurable X _ (S.groupSupports P) _ F.toFun ∧ ¬ Mixing.Disjoint S U := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by finiteness⟩
  obtain ⟨U,F,hg,hF,hpull⟩ := S.exists_standard_groupSupport P hst
  unfold TrivialGroupSupports at h
  push Not at h
  obtain ⟨A,hA,ha,hc⟩ := h
  obtain ⟨B,hB,he⟩ := hpull A hA
  refine ⟨U,F,hg,hF,F.not_disjoint_of_event hB ?_ ?_⟩
  · rw [← F.preserves.measure_preimage hB.nullMeasurableSet, ← measure_congr he]
    exact pos_iff_ne_zero.mpr ha
  · refine lt_of_le_of_ne prob_le_one fun hb ↦ hc ?_
    have he' : Aᶜ =ᵐ[S.measure] F.toFun ⁻¹' Bᶜ := by
      filter_upwards [he] with x hx using congrArg Not hx
    rw [measure_congr he', F.preserves.measure_preimage hB.compl.nullMeasurableSet,
      prob_compl_eq_one_sub hB,hb,tsub_self]

theorem groupLight_of_disjoint_all_standard
    (hd : ∀ U : System G (G × ℕ → ℂ), U.GroupGenerated (freeUltrafilters G) →
      Mixing.Disjoint S U) : S.GroupLight := by
  rw [← S.trivialGroupSupports_iff_light]
  by_contra hn
  obtain ⟨U,_,hg,_,h⟩ := S.exists_groupSupport_witness _ (free_conjugationStable _) hn
  exact h (hd U hg)

end Mixing.System
end
end

/-! ## LightMixing.GroupsClasses -/

/-! # General group classes and necessity of light mixing -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Mixing

variable {G X Z : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Z]

theorem IsJoining.groupSwap {T : System G X} {R : System G Z}
    {ξ : Measure (Z × X)} (hξ : IsJoining R T ξ) : IsJoining T R (ξ.map Prod.swap) := by
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 hξ.probability,
    ⟨measurable_fst, ?_⟩, ⟨measurable_snd, ?_⟩, fun g => ⟨?_, ?_⟩⟩
  · rw [Measure.map_map measurable_fst measurable_swap]
    exact hξ.snd.map_eq
  · rw [Measure.map_map measurable_snd measurable_swap]
    exact hξ.fst.map_eq
  · exact (T.preserves g).measurable.prodMap (R.preserves g).measurable
  · have hact : Measurable (T.prodAct R g) :=
      (T.preserves g).measurable.prodMap (R.preserves g).measurable
    have he : T.prodAct R g ∘ Prod.swap = Prod.swap ∘ R.prodAct T g := rfl
    rw [Measure.map_map hact measurable_swap, he,
      ← Measure.map_map measurable_swap (hξ.invariant g).measurable, (hξ.invariant g).map_eq]

/-- Disjointness is symmetric. -/
theorem Disjoint.groupSymm {T : System G X} {R : System G Z} (hd : Disjoint T R) :
    Disjoint R T := by
  intro ξ hξ
  have he := hd _ hξ.groupSwap
  calc
    ξ = (ξ.map Prod.swap).map Prod.swap := by
      rw [Measure.map_map measurable_swap measurable_swap]
      exact Measure.map_id.symm
    _ = (T.measure.prod R.measure).map Prod.swap := congrArg (Measure.map Prod.swap) he
    _ = R.measure.prod T.measure := Measure.prod_swap

end Mixing

namespace LightMixing.Groups

open Mixing

universe u
variable {G X Y Z : Type u} [Group G] [Countable G]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
  {S : Mixing.System G X} {R : Mixing.System G Y} {T : Mixing.System G Z}
  {P : Set (Ultrafilter G)}

def AgainstLight (S : Mixing.System G X) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
    R.GroupLight → Mixing.Disjoint S R

def AgainstGenerated (S : Mixing.System G X) (P : Set (Ultrafilter G)) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
    R.GroupGenerated P → Mixing.Disjoint S R

def AgainstClosure (S : Mixing.System G X) (P : Set (Ultrafilter G)) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
    R.InGroupClosure P → Mixing.Disjoint S R

theorem family_necessity (hs : ConjugationStable P) (hd : AgainstGenerated S P) :
    ∀ p ∈ P, S.GroupLightAlong p := by
  apply (S.trivialGroupSupports_iff_along P).mp
  by_contra hn
  obtain ⟨U,_,hg,_,h⟩ := S.exists_groupSupport_witness P hs hn
  exact h (hd _ U hg)

end LightMixing.Groups
end
end

/-! ## LightMixing.GroupsCosets -/

/-! # Finite-index restrictions, without normality -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Mixing

variable {G X Y : Type*} [Group G] (H : Subgroup G) [MeasurableSpace X] [MeasurableSpace Y]

/-- Restrict a probability preserving action to a subgroup. -/
def System.onSubgroup (S : System G X) : System H X where
  measure := S.measure
  probability := S.probability
  act k := S.act k.val
  act_one := S.act_one
  act_mul g h := S.act_mul g h
  preserves k := S.preserves k

variable {S : System G X} {T : System G Y}

def FactorMap.onSubgroup (F : FactorMap S T) :
    FactorMap (S.onSubgroup H) (T.onSubgroup H) :=
  ⟨F.toFun,F.preserves,fun g ↦ F.equivariant g⟩

theorem IsJoining.onSubgroup {q : Measure (X × Y)} (h : IsJoining S T q) :
    IsJoining (S.onSubgroup H) (T.onSubgroup H) q :=
  ⟨h.probability,h.fst,h.snd,fun g ↦ h.invariant g⟩

theorem coset_free (g : G) {q : Ultrafilter H} (hq : q ∈ freeUltrafilters H) :
    q.map (fun k ↦ g * k.val) ∈ freeUltrafilters G := by
  have hi : Function.Injective (fun k : H ↦ g * k.val) :=
    fun _ _ e ↦ Subtype.ext (mul_left_cancel e)
  change (q.map (fun k ↦ g * k.val) : Filter G) ≤ cofinite
  rw [Ultrafilter.coe_map]
  exact hi.tendsto_cofinite.mono_left hq

/-- A free ultrafilter has a single coset of full mass. -/
theorem coset_descent [H.FiniteIndex] {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G) :
    ∃ (g : G) (q : Ultrafilter H), q ∈ freeUltrafilters H ∧
      p = q.map (fun k ↦ g * k.val) := by
  have he : ∀ᶠ x : G in (p : Filter G), ∃ c : G ⧸ H, c = (x : G ⧸ H) :=
    Eventually.of_forall fun _ ↦ ⟨_,rfl⟩
  obtain ⟨c,hc⟩ := Ultrafilter.eventually_exists_iff.mp he
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective c
  let f := fun k : H ↦ g * k.val
  let r := Function.invFun f
  have hfr : f ∘ r =ᶠ[(p : Filter G)] id := by
    filter_upwards [hc] with x hx
    exact Function.invFun_eq ⟨⟨g⁻¹ * x, QuotientGroup.eq.mp hx⟩,mul_inv_cancel_left g x⟩
  have hpq : p = (p.map r).map f := by
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map,Ultrafilter.coe_map,Filter.map_map,Filter.map_congr hfr,Filter.map_id]
  refine ⟨g,p.map r,?_,hpq⟩
  have hi : Function.Injective f := fun _ _ h ↦ Subtype.ext (mul_left_cancel h)
  change (p.map r : Filter H) ≤ cofinite
  rw [← hi.comap_cofinite_eq,← Filter.map_le_iff_le_comap,← Ultrafilter.coe_map,← hpq]
  exact hp

open scoped IsMulCommutative

variable [IsMulCommutative H]

/-- Every coset limit is the corresponding subgroup limit preceded by a
single Koopman pullback. -/
theorem System.coset_groupLimit (S : System G X) (g : G) (q : Ultrafilter H)
    (v : Lp ℂ 2 S.measure) :
    S.groupLimit (q.map (fun k ↦ g * k.val)) v =
      ultrafilterOperator (S.onSubgroup H).koopmanRep q (S.forwardUnitary g v) := by
  apply ext_inner_left ℂ
  intro w
  have ht := S.groupLimit_coeff (q.map (fun k ↦ g * k.val)) w v
  rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff] at ht
  apply tendsto_nhds_unique ht
  apply (tendsto_ultrafilterOperator_coeff (S.onSubgroup H).koopmanRep q w
    (S.forwardUnitary g v)).congr'
  filter_upwards with k
  apply congrArg (inner ℂ w)
  change Lp.compMeasurePreserving (S.act k.val) (S.preserves k.val)
    (Lp.compMeasurePreserving (S.act g) (S.preserves g) v) =
      Lp.compMeasurePreserving _ (S.preserves (g * k.val)) v
  rw [← Lp.compMeasurePreserving_comp_apply]
  have hc {f f' : X → X} (h : MeasurePreserving f S.measure S.measure)
      (h' : MeasurePreserving f' S.measure S.measure) (he : f = f') :
      Lp.compMeasurePreserving f h v = Lp.compMeasurePreserving f' h' v := by subst f'; rfl
  exact hc _ _ (S.act_mul _ _).symm

end Mixing
end
end

/-! ## LightMixing.GroupsRestriction -/

/-! # Equality of the support algebras and of the light mixing tests -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Mixing.System

open scoped IsMulCommutative

variable {G X : Type*} [Group G] (H : Subgroup G) [IsMulCommutative H]
    [MeasurableSpace X] (S : System G X)

theorem coset_groupEvent (g : G) (q : Ultrafilter H)
    {B : Set X} (hB : MeasurableSet B) :
    S.groupEvent (q.map (fun k ↦ g * k.val)) hB =
      (S.onSubgroup H).eventLimit q ((S.preserves g).measurable hB) := by
  have hv : S.forwardUnitary g (groupIndicator S hB) =
      eventVector (S.onSubgroup H) ((S.preserves g).measurable hB) := by
    change Lp.compMeasurePreserving _ (S.preserves g) (groupIndicator S hB) = _
    rw [groupIndicator,Lp.indicatorConstLp_compMeasurePreserving]
    rfl
  funext x
  unfold groupEvent eventLimit
  rw [S.coset_groupLimit H g q,hv]
  rfl

theorem subgroup_groupEvent (q : Ultrafilter H) {B : Set X} (hB : MeasurableSet B) :
    S.groupEvent (q.map (fun k ↦ (1 : G) * k.val)) hB =
      (S.onSubgroup H).eventLimit q hB := by
  rw [S.coset_groupEvent H]
  congr 1
  rw [S.act_one,preimage_id]

theorem subgroup_groupSupports_le :
    (S.onSubgroup H).supportSigma (freeUltrafilters H) ≤
      S.groupSupports (freeUltrafilters G) := by
  apply MeasurableSpace.generateFrom_le
  rintro A (⟨hA,hzero⟩|⟨q,hq,B,hB,rfl⟩)
  · exact S.groupSupports_measurableSet_null _ hA hzero
  rw [← S.subgroup_groupEvent H q hB]
  exact S.groupSupports_measurableSet_pos _ (coset_free H 1 hq) hB

variable [H.FiniteIndex]

theorem finite_index_supports :
    S.groupSupports (freeUltrafilters G) =
      (S.onSubgroup H).supportSigma (freeUltrafilters H) := by
  refine le_antisymm ?_ (S.subgroup_groupSupports_le H)
  apply MeasurableSpace.generateFrom_le
  rintro A (⟨hA,hzero⟩|⟨p,hp,B,hB,rfl⟩)
  · exact (S.onSubgroup H).supportSigma_measurableSet_null _ hA hzero
  obtain ⟨g,q,hq,rfl⟩ := coset_descent H hp
  rw [S.coset_groupEvent H]
  exact (S.onSubgroup H).supportSigma_measurableSet_pos _ hq _

theorem finite_index_light :
    S.GroupLight ↔ (S.onSubgroup H).IsLightlyMixing := by
  rw [← S.trivialGroupSupports_iff_light,← (S.onSubgroup H).trivialSupport_iff_light]
  unfold TrivialGroupSupports TrivialSupport
  rw [S.finite_index_supports H]
  rfl

theorem finite_index_generated :
    S.GroupGenerated (freeUltrafilters G) ↔
      (S.onSubgroup H).IsSupportGenerated (freeUltrafilters H) := by
  unfold GroupGenerated IsSupportGenerated
  rw [S.finite_index_supports H]

end Mixing.System
end
end

/-! ## LightMixing.GroupsPrescribed -/

/-! # Restriction of a prescribed family, and agreement with the abelian definitions -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Mixing

open scoped IsMulCommutative

section Abelian

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] (S : System G X)

theorem System.groupLimit_eq (p : Ultrafilter G) :
    S.groupLimit p = ultrafilterOperator S.koopmanRep p := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  exact tendsto_nhds_unique (S.groupLimit_coeff p w v)
    (tendsto_ultrafilterOperator_coeff S.koopmanRep p w v)

theorem System.groupSupports_eq (P : Set (Ultrafilter G)) :
    S.groupSupports P = S.supportSigma P := by
  unfold groupSupports supportSigma groupEvent eventLimit
  simp_rw [S.groupLimit_eq]
  rfl

end Abelian

variable {G X : Type*} [Group G] (H : Subgroup G) [IsMulCommutative H]
    [MeasurableSpace X] (S : System G X)

def subgroupFamily (P : Set (Ultrafilter G)) : Set (Ultrafilter H) :=
  {q | ∃ g : G, q.map (fun k ↦ g * k.val) ∈ P}

omit [IsMulCommutative H] in
theorem subgroupFamily_free {P : Set (Ultrafilter G)} (hP : P ⊆ freeUltrafilters G) :
    subgroupFamily H P ⊆ freeUltrafilters H := by
  rintro q ⟨g,hg⟩
  have hi : Function.Injective (fun k : H ↦ g*k.val) := fun _ _ h ↦ Subtype.ext (mul_left_cancel h)
  change (q : Filter H) ≤ cofinite
  rw [← hi.comap_cofinite_eq,← Filter.map_le_iff_le_comap,← Ultrafilter.coe_map]
  exact hP hg

variable [H.FiniteIndex] {P : Set (Ultrafilter G)}

theorem System.family_subgroup_supports (hP : P ⊆ freeUltrafilters G) :
    S.groupSupports P = (S.onSubgroup H).supportSigma (subgroupFamily H P) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro A (⟨hA,hzero⟩|⟨p,hp,B,hB,rfl⟩)
    · exact (S.onSubgroup H).supportSigma_measurableSet_null _ hA hzero
    obtain ⟨g,q,_,rfl⟩ := coset_descent H (hP hp)
    rw [S.coset_groupEvent H]
    exact (S.onSubgroup H).supportSigma_measurableSet_pos (subgroupFamily H P) (p := q) ⟨g,hp⟩ _
  apply MeasurableSpace.generateFrom_le
  rintro A (⟨hA,hzero⟩|⟨q,⟨g,hg⟩,B,hB,rfl⟩)
  · exact S.groupSupports_measurableSet_null _ hA hzero
  have he : S.groupEvent (q.map (fun k ↦ g * k.val)) ((S.preserves g⁻¹).measurable hB) =
      (S.onSubgroup H).eventLimit q hB := by
    rw [S.coset_groupEvent H]
    congr 1
    rw [← preimage_comp,← S.act_mul,inv_mul_cancel,S.act_one,preimage_id]
  rw [← he]
  exact S.groupSupports_measurableSet_pos _ hg _

theorem System.family_subgroup_light (hP : P ⊆ freeUltrafilters G) :
    (∀ p ∈ P, S.GroupLightAlong p) ↔
      ∀ q ∈ subgroupFamily H P, (S.onSubgroup H).IsLightlyMixingAlong q := by
  rw [← S.trivialGroupSupports_iff_along,← (S.onSubgroup H).trivialSupport_iff_along]
  unfold TrivialGroupSupports TrivialSupport
  rw [S.family_subgroup_supports H hP]
  rfl

theorem System.family_subgroup_generated (hP : P ⊆ freeUltrafilters G) :
    S.GroupGenerated P ↔ (S.onSubgroup H).IsSupportGenerated (subgroupFamily H P) := by
  unfold GroupGenerated IsSupportGenerated
  rw [S.family_subgroup_supports H hP]

end Mixing
end
end

/-! ## LightMixing.GroupsRelative -/

/-! # Relative independence over finite-index abelian subgroups -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.Groups

open Mixing
open scoped IsMulCommutative

universe u
variable {G X Y Z : Type u} [Group G] [Countable G]
    {D : MeasurableSpace X} [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    {S : Mixing.System G X} {R : Mixing.System G Y} {T : Mixing.System G Z}
    (H : Subgroup G) [H.FiniteIndex] [IsMulCommutative H]

variable {P : Set (Ultrafilter G)}
include H

/-- Theorem 2.5 in the finite-index setting. The hypotheses and
conclusion concern the original action and the original measure. -/
theorem family_relative (hP : P ⊆ freeUltrafilters G) (F : FactorMap S T)
    (hd : D ≤ mX)
    (hi : ∀ g, @Measurable X X D D (@Mixing.System.act G X _ mX S g))
    (he : ∀ A B, MeasurableSet[D] A → MeasurableSet B →
      S.measure (A ∩ F.toFun ⁻¹' B) = S.measure A * T.measure B)
    (hl : ∀ p ∈ P, T.GroupLightAlong p) :
    ∀ A B, MeasurableSet[D ⊔ S.groupSupports P] A → MeasurableSet B →
      S.measure (A ∩ F.toFun ⁻¹' B) = S.measure A * T.measure B := by
  rw [S.family_subgroup_supports H hP]
  have hi' : InvariantSigma (S.onSubgroup H) D := ⟨hd,fun k ↦ hi k.val⟩
  exact LightMixing.theorem2_5_family (F.onSubgroup H) hi' he ((T.family_subgroup_light H hP).mp hl)

theorem family_disjoint_generated (hP : P ⊆ freeUltrafilters G) (hg : S.GroupGenerated P)
    (hl : ∀ p ∈ P, T.GroupLightAlong p) : Mixing.Disjoint S T := by
  intro q j
  have h := LightMixing.disjoint_generated ((S.family_subgroup_generated H hP).mp hg)
    ((T.family_subgroup_light H hP).mp hl)
  exact h q (j.onSubgroup H)

/-- The given disjointness is used only on a genuine G-joining.
Its independent pair of factors stays independent when restricting. -/
theorem family_multiplier_generated (hP : P ⊆ freeUltrafilters G) (hg : S.GroupGenerated P)
    (hl : ∀ p ∈ P, T.GroupLightAlong p) (hd : Mixing.Disjoint R T)
    {η : Measure (X × Y)} (hj : IsJoining S R η) : Mixing.Disjoint hj.system T := by
  intro q j
  let A := (hj.fstFactor.comp j.fstFactor).onSubgroup H
  let B := (hj.sndFactor.comp j.fstFactor).onSubgroup H
  let F := j.sndFactor.onSubgroup H
  have hi : IndependentFactors B F :=
    hd _ (j.map hj.sndFactor (show FactorMap T T from
      ⟨id,MeasurePreserving.id _,fun _ ↦ rfl⟩))
  have hs := LightMixing.theorem2_5_family F B.comapInvariant hi.separate
    ((T.family_subgroup_light H hP).mp hl)
  have ha : @Measurable _ X (mY.comap B.toFun ⊔ (j.system.onSubgroup H).supportSigma (subgroupFamily H P)) mX A.toFun :=
    Measurable.of_comap_le (le_trans (measurable_iff_comap_le.mp
      (A.measurable_of_supportGenerated ((S.family_subgroup_generated H hP).mp hg))) le_sup_right)
  have hb : @Measurable _ Y (mY.comap B.toFun ⊔ (j.system.onSubgroup H).supportSigma (subgroupFamily H P)) mY B.toFun := Measurable.of_comap_le le_sup_left
  have he := hs.independent (j.fstFactor.onSubgroup H) (ha.prodMk hb)
  change q.map id = η.prod T.measure at he
  rwa [Measure.map_id] at he

theorem relative_independence (F : FactorMap S T)
    (hd : D ≤ mX)
    (hi : ∀ g, @Measurable X X D D (@Mixing.System.act G X _ mX S g))
    (he : ∀ A B, MeasurableSet[D] A → MeasurableSet B →
      S.measure (A ∩ F.toFun ⁻¹' B) = S.measure A * T.measure B)
    (hl : T.GroupLight) :
    ∀ A B, MeasurableSet[D ⊔ S.groupSupports (freeUltrafilters G)] A → MeasurableSet B →
      S.measure (A ∩ F.toFun ⁻¹' B) = S.measure A * T.measure B := by
  exact family_relative H (Subset.refl _) F hd hi he (T.groupLight_iff_free.mp hl)

theorem disjoint_generated (hg : S.GroupGenerated (freeUltrafilters G))
    (hl : T.GroupLight) : Mixing.Disjoint S T :=
  family_disjoint_generated H (Subset.refl _) hg (T.groupLight_iff_free.mp hl)

theorem multiplier_generated (hg : S.GroupGenerated (freeUltrafilters G))
    (hl : T.GroupLight) (hd : Mixing.Disjoint R T)
    {η : Measure (X × Y)} (hj : IsJoining S R η) : Mixing.Disjoint hj.system T :=
  family_multiplier_generated H (Subset.refl _) hg (T.groupLight_iff_free.mp hl) hd hj

end LightMixing.Groups
end
end

/-! ## LightMixing.GroupsVirtuallyAbelian -/

/-! # Duality and the multiplier inclusions for virtually abelian groups -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.Groups

open Mixing
open scoped IsMulCommutative

universe u
variable {G X Y Z : Type u} [Group G] [Countable G]
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    {S : Mixing.System G X} {R : Mixing.System G Y} {T : Mixing.System G Z}
    (H : Subgroup G) [H.FiniteIndex] [IsMulCommutative H]

variable {P : Set (Ultrafilter G)}
include H

theorem family_disjoint_closure (hP : P ⊆ freeUltrafilters G) (hc : S.InGroupClosure P)
    (hl : ∀ p ∈ P, T.GroupLightAlong p) : Mixing.Disjoint S T := by
  have : Nonempty Z := ⟨(Eventually.exists (Eventually.of_forall (f := ae T.measure)
    (fun _ ↦ True.intro))).choose⟩
  obtain ⟨c⟩ := hc
  intro q j
  obtain ⟨r,hr,hpush⟩ := c.factor.exists_joining_lift j
  rw [← hpush,family_disjoint_generated H hP c.generated hl r hr]
  exact (c.factor.preserves.prod (MeasurePreserving.id T.measure)).map_eq

theorem family_multiplier_closure (hP : P ⊆ freeUltrafilters G) (hc : S.InGroupClosure P)
    (hl : ∀ p ∈ P, T.GroupLightAlong p) (hd : Mixing.Disjoint R T)
    {η : Measure (X × Y)} (hj : IsJoining S R η) : Mixing.Disjoint hj.system T := by
  have : Nonempty Y := ⟨(Eventually.exists (Eventually.of_forall (f := ae R.measure)
    (fun _ ↦ True.intro))).choose⟩
  obtain ⟨c⟩ := hc
  exact c.factor.disjoint_joining_of_extension
    (fun _ j ↦ family_multiplier_generated H hP c.generated hl hd j) hj

theorem family_duality (hP : P ⊆ freeUltrafilters G) (hs : ConjugationStable P) (S : Mixing.System G X) :
    ((∀ p ∈ P, S.GroupLightAlong p) ↔ AgainstGenerated S P) ∧
    ((∀ p ∈ P, S.GroupLightAlong p) ↔ AgainstClosure S P) := by
  have hn : AgainstGenerated S P → ∀ p ∈ P, S.GroupLightAlong p := by
    intro hd
    exact family_necessity hs hd
  refine ⟨⟨?_,hn⟩,⟨?_,?_⟩⟩
  · intro hl Y _ _ R hr
    exact (family_disjoint_generated H hP hr hl).groupSymm
  · intro hl Y _ _ R hr
    exact (family_disjoint_closure H hP hr hl).groupSymm
  intro hd
  apply hn
  intro Y _ _ R hr
  exact hd _ R (Mixing.System.inGroupClosure_of_generated hr)

theorem disjoint_closure (hc : S.InGroupClosure (freeUltrafilters G))
    (hl : T.GroupLight) : Mixing.Disjoint S T :=
  family_disjoint_closure H (Subset.refl _) hc (T.groupLight_iff_free.mp hl)

theorem multiplier_closure (hc : S.InGroupClosure (freeUltrafilters G))
    (hl : T.GroupLight) (hd : Mixing.Disjoint R T)
    {η : Measure (X × Y)} (hj : IsJoining S R η) : Mixing.Disjoint hj.system T :=
  family_multiplier_closure H (Subset.refl _) hc (T.groupLight_iff_free.mp hl) hd hj

theorem theoremA_duality (S : Mixing.System G X) :
    (S.GroupLight ↔ AgainstGenerated S (freeUltrafilters G)) ∧
    (S.GroupLight ↔ AgainstClosure S (freeUltrafilters G)) := by
  rw [S.groupLight_iff_free]
  exact family_duality H (Subset.refl _) (free_conjugationStable G) S

def InIndividualMultipliers (S : Mixing.System G X) : Prop :=
  ∀ (Z : Type u) [MeasurableSpace Z] [StandardBorelSpace Z] (T : Mixing.System G Z),
    T.GroupLight →
    ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
      Mixing.Disjoint R T → ∀ (η : Measure (X × Y)) (hj : IsJoining S R η),
        Mixing.Disjoint hj.system T

def InLightComplementMultipliers (S : Mixing.System G X) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
    AgainstLight R → ∀ (η : Measure (X × Y)) (hj : IsJoining S R η), AgainstLight hj.system

theorem theoremA_inclusions (S : Mixing.System G X) :
    (S.InGroupClosure (freeUltrafilters G) → InIndividualMultipliers S) ∧
    (InIndividualMultipliers S → InLightComplementMultipliers S) := by
  constructor
  · intro hc Z _ _ T hl Y _ _ R hd η hj
    exact multiplier_closure H hc hl hd hj
  · intro h Y _ _ R hd η hj Z _ _ T hl
    exact h Z T hl Y R (hd Z T hl) η hj

theorem double_complement (S : Mixing.System G X) :
    S.GroupLight ↔
      ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
        AgainstLight R → Mixing.Disjoint S R := by
  constructor
  · intro hl Y _ _ R hr
    exact (hr X S hl).groupSymm
  · intro h
    apply (theoremA_duality H S).1.mpr
    intro Y _ _ R hr
    apply h _ R
    intro Z _ _ T ht
    exact disjoint_generated H hr ht

end LightMixing.Groups
end
end

/-! ## LightMixing.GroupsFamilyMultipliers -/

/-! # Multiplier inclusions for prescribed families -/

section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace LightMixing.Groups

open Mixing
open scoped IsMulCommutative

universe u
variable {G X Y Z : Type u} [Group G] [Countable G]
    [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    {S : Mixing.System G X} {R : Mixing.System G Y} {T : Mixing.System G Z}
    (H : Subgroup G) [H.FiniteIndex] [IsMulCommutative H]

variable {P : Set (Ultrafilter G)}

def AgainstFamily (S : Mixing.System G X) (P : Set (Ultrafilter G)) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
    (∀ p ∈ P, R.GroupLightAlong p) → Mixing.Disjoint S R

def InFamilyMultipliers (S : Mixing.System G X) (P : Set (Ultrafilter G)) : Prop :=
  ∀ (Z : Type u) [MeasurableSpace Z] [StandardBorelSpace Z] (T : Mixing.System G Z),
    (∀ p ∈ P, T.GroupLightAlong p) →
    ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
      Mixing.Disjoint R T → ∀ (η : Measure (X × Y)) (hj : IsJoining S R η),
        Mixing.Disjoint hj.system T

def InFamilyComplementMultipliers (S : Mixing.System G X) (P : Set (Ultrafilter G)) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
    AgainstFamily R P → ∀ (η : Measure (X × Y)) (hj : IsJoining S R η),
      AgainstFamily hj.system P

include H

theorem family_inclusions (hP : P ⊆ freeUltrafilters G) (S : Mixing.System G X) :
    (S.InGroupClosure P → InFamilyMultipliers S P) ∧
    (InFamilyMultipliers S P → InFamilyComplementMultipliers S P) := by
  constructor
  · intro hc Z _ _ T hl Y _ _ R hd η hj
    exact family_multiplier_closure H hP hc hl hd hj
  · intro h Y _ _ R hd η hj Z _ _ T hl
    exact h Z T hl Y R (hd Z T hl) η hj

theorem family_double_complement (hP : P ⊆ freeUltrafilters G)
    (hs : ConjugationStable P) (S : Mixing.System G X) :
    (∀ p ∈ P, S.GroupLightAlong p) ↔
      ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
        AgainstFamily R P → Mixing.Disjoint S R := by
  constructor
  · intro hl Y _ _ R hr
    exact (hr X S hl).groupSymm
  · intro h
    apply (family_duality H hP hs S).1.mpr
    intro Y _ _ R hr
    apply h _ R
    intro Z _ _ T ht
    exact family_disjoint_generated H hP hr ht

end LightMixing.Groups
end
end
