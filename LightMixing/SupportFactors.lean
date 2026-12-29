module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Probability.Independence.InfinitePi
public import Mixing.FMZDisintegration
public import Mixing.FMZGeneration

@[expose] public section

/-! ## LightMixing.Support -/

/-!
# Support factors and positive correlations

We use the FMZ conventions: the acting group is written multiplicatively and
Koopman operators act by forward composition. All generated σ-algebras
include the measurable null sets of the ambient probability space.
-/

section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Mixing

variable {G X Y : Type*} [CommGroup G] [m : MeasurableSpace X] [MeasurableSpace Y]

namespace System

variable (S : System G X)

/-- Event correlations are bounded away from zero along the filter. -/
def LightAt (l : Filter G) : Prop :=
  ∀ (A B : Set X), MeasurableSet A → MeasurableSet B →
    0 < S.measure A → 0 < S.measure B →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ g in l, c ≤ S.measure.real (A ∩ S.act g ⁻¹' B)

def IsLightlyMixingAlong (p : Ultrafilter G) : Prop := S.LightAt p
def IsLightlyMixing : Prop := S.LightAt cofinite

/-- Real part of the L² limit on an indicator. -/
def eventLimit (p : Ultrafilter G) {A : Set X} (hA : MeasurableSet A) (x : X) : ℝ :=
  (ultrafilterOperator S.koopmanRep p (eventVector S hA) x).re

theorem measurable_eventLimit (p : Ultrafilter G) {A : Set X} (hA : MeasurableSet A) :
    Measurable (S.eventLimit p hA) :=
  Complex.continuous_re.measurable.comp (Lp.stronglyMeasurable _).measurable

theorem integrable_eventLimit (p : Ultrafilter G) {A : Set X} (hA : MeasurableSet A) :
    Integrable (S.eventLimit p hA) S.measure :=
  ((Lp.memLp (ultrafilterOperator S.koopmanRep p (eventVector S hA))).integrable
    (by norm_num)).re

/-- The support algebra for the prescribed family of ultrafilters. -/
@[instance_reducible]
def supportSigma (P : Set (Ultrafilter G)) : MeasurableSpace X :=
  MeasurableSpace.generateFrom {A | (MeasurableSet A ∧ S.measure A = 0) ∨
    ∃ p ∈ P, ∃ B : Set X, ∃ hB : MeasurableSet B, A = {x | 0 < S.eventLimit p hB x}}

def IsSupportGenerated (P : Set (Ultrafilter G)) : Prop := S.supportSigma P = m

variable (P : Set (Ultrafilter G))

theorem supportSigma_le_generatedSigma : S.supportSigma P ≤ S.generatedSigma P := by
  apply MeasurableSpace.generateFrom_le
  rintro A (⟨hA,h0⟩ | ⟨p,hp,B,hB,rfl⟩)
  · exact S.generatedSigma_measurableSet_null P hA h0
  · exact S.generatedSigma_measurable_image P hp (eventVector S hB)
      (measurableSet_lt measurable_const Complex.continuous_re.measurable :
        MeasurableSet {z : ℂ | 0 < z.re})

theorem supportSigma_le : S.supportSigma P ≤ m :=
  (S.supportSigma_le_generatedSigma P).trans (S.generatedSigma_le P)

/-- Remark 2.4, with arbitrary prescribed ultrafilters. -/
theorem isUGenerated_of_support (h : S.IsSupportGenerated P) : S.IsUGenerated P := by
  apply (S.isUGenerated_iff_generatedSigma_eq P).mpr
  exact le_antisymm (S.generatedSigma_le P)
    (le_trans (le_of_eq (Eq.symm h)) (S.supportSigma_le_generatedSigma P))

theorem supportSigma_measurableSet_null {A : Set X} (hA : MeasurableSet A)
    (hn : S.measure A = 0) : MeasurableSet[S.supportSigma P] A :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨hA, hn⟩)

theorem supportSigma_measurableSet_pos {p : Ultrafilter G} (hp : p ∈ P)
    {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet[S.supportSigma P] {x | 0 < S.eventLimit p hA x} :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨p,hp,A,hA,rfl⟩)

theorem supportSigma_measurableSet_of_ae_eq {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet[S.supportSigma P] B) (he : A =ᵐ[S.measure] B) :
    MeasurableSet[S.supportSigma P] A := by
  have hBm := S.supportSigma_le P B hB
  have h₁ := S.supportSigma_measurableSet_null P (hA.diff hBm) (ae_le_set.mp he.le)
  have h₂ := S.supportSigma_measurableSet_null P (hBm.diff hA) (ae_le_set.mp he.symm.le)
  rw [show A = (A \ B) ∪ (B \ (B \ A)) by ext; simp; tauto]
  exact h₁.union (hB.diff h₂)

end System

theorem FactorMap.eventLimit_comp {S : System G X} {T : System G Y}
    (f : FactorMap S T) (p : Ultrafilter G) {B : Set Y} (hB : MeasurableSet B) :
    S.eventLimit p (f.preserves.measurable hB) =ᵐ[S.measure]
      (T.eventLimit p hB) ∘ f.toFun := by
  have he := Lp.coeFn_compMeasurePreserving
    (ultrafilterOperator T.koopmanRep p (eventVector T hB)) f.preserves
  change f.pullback (ultrafilterOperator T.koopmanRep p (eventVector T hB)) =ᵐ[S.measure]
      (ultrafilterOperator T.koopmanRep p (eventVector T hB)) ∘ f.toFun at he
  have hev : f.pullback (eventVector T hB) = eventVector S (f.preserves.measurable hB) := by
    change Lp.compMeasurePreserving f.toFun f.preserves (eventVector T hB) = _
    rw [eventVector, Lp.indicatorConstLp_compMeasurePreserving]; rfl
  have hcomm : f.pullback (ultrafilterOperator T.koopmanRep p (eventVector T hB)) =
      ultrafilterOperator S.koopmanRep p (f.pullback (eventVector T hB)) :=
    f.intertwines_pullback.ultrafilter p _
  rw [hcomm, hev] at he
  filter_upwards [he] with x hx using congrArg Complex.re hx

/-- Supports pull back under factor maps, even when the family is enlarged upstairs. -/
theorem FactorMap.measurable_supportSigma {S : System G X} {T : System G Y}
    (f : FactorMap S T) {P Q : Set (Ultrafilter G)} (hPQ : P ⊆ Q) :
    @Measurable X Y (S.supportSigma Q) (T.supportSigma P) f.toFun := by
  apply @measurable_generateFrom _ _ (S.supportSigma Q)
  rintro A (⟨hA,hzero⟩ | ⟨p,hp,B,hB,rfl⟩)
  · apply S.supportSigma_measurableSet_null Q (f.preserves.measurable hA)
    rw [f.preserves.measure_preimage hA.nullMeasurableSet, hzero]
  · apply S.supportSigma_measurableSet_of_ae_eq Q
      (f.preserves.measurable (measurableSet_lt measurable_const (T.measurable_eventLimit p hB)))
      (S.supportSigma_measurableSet_pos Q (hPQ hp) (f.preserves.measurable hB))
    filter_upwards [f.eventLimit_comp p hB] with x hx
    exact congrArg (fun r : ℝ ↦ 0 < r) hx.symm

theorem System.supportSigma_act_measurable (S : System G X) (P : Set (Ultrafilter G)) (g : G) :
    @Measurable X X (S.supportSigma P) (S.supportSigma P) (S.act g) := by
  let f : FactorMap S S := ⟨S.act g, S.preserves g, fun k ↦ by
    rw [← S.act_mul, ← S.act_mul, mul_comm]⟩
  exact f.measurable_supportSigma (Subset.refl P)

/-- Maximality of the support factor, expressed on every factor map. -/
theorem FactorMap.measurable_of_supportGenerated {S : System G X} {T : System G Y}
    (f : FactorMap S T) {P : Set (Ultrafilter G)} (h : T.IsSupportGenerated P) :
    @Measurable X Y (S.supportSigma P) _ f.toFun := by
  have hm := f.measurable_supportSigma (Set.Subset.refl P)
  rw [show T.supportSigma P = _ from h] at hm
  exact hm

/-- Proposition 2.3. Support generation is preserved under countable joinings.
The measurable product formulation works without any restriction on the index type. -/
theorem IsFamilyJoining.isSupportGenerated {ι : Type*} {W : ι → Type*}
    [∀ i, MeasurableSpace (W i)] {T : ∀ i, System G (W i)} {μ : Measure (∀ i, W i)}
    (h : IsFamilyJoining T μ) {P : Set (Ultrafilter G)}
    (hg : ∀ i, (T i).IsSupportGenerated P) : h.system.IsSupportGenerated P := by
  apply le_antisymm (h.system.supportSigma_le P)
  have hid : @Measurable (∀ i, W i) (∀ i, W i) (h.system.supportSigma P) _ id :=
    @Measurable.of_eval _ _ _ (h.system.supportSigma P) _ _
      (fun i ↦ (h.coordinateFactor i).measurable_of_supportGenerated (hg i))
  simpa only [measurable_iff_comap_le, MeasurableSpace.comap_id] using hid

end Mixing
end
end

/-! ## LightMixing.Correlation -/

/-! # Event correlations and the support of the limiting operator -/
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Mixing.System
variable {G X : Type*} [CommGroup G] [m : MeasurableSpace X] (S : System G X)
variable (p : Ultrafilter G) {A B : Set X}

theorem setIntegral_eventLimit (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ x in A, S.eventLimit p hB x ∂S.measure =
      (inner ℂ (eventVector S hA) (ultrafilterOperator S.koopmanRep p (eventVector S hB))).re := by
  let w := ultrafilterOperator S.koopmanRep p (eventVector S hB)
  have hw : Integrable (fun x ↦ w x) S.measure := (Lp.memLp w).integrable (by norm_num)
  change (∫ x in A, RCLike.re (w x) ∂S.measure) = (inner ℂ (eventVector S hA) w).re
  rw [integral_re hw.integrableOn, eventVector, L2.inner_indicatorConstLp_one]
  rfl

theorem tendsto_eventLimit (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (p : Filter G)
      (𝓝 (∫ x in A, S.eventLimit p hB x ∂S.measure)) := by
  rw [S.setIntegral_eventLimit p hA hB]
  simpa only [Function.comp_def, koopman_event_coeff, Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp
      (tendsto_ultrafilterOperator_coeff S.koopmanRep p (eventVector S hA) (eventVector S hB))

theorem eventLimit_nonneg (hB : MeasurableSet B) : 0 ≤ᵐ[S.measure] S.eventLimit p hB := by
  apply ae_nonneg_of_forall_setIntegral_nonneg (S.integrable_eventLimit p hB)
  exact fun _ hA _ ↦ ge_of_tendsto (S.tendsto_eventLimit p hA hB)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)

theorem integral_eventLimit (hB : MeasurableSet B) :
    ∫ x, S.eventLimit p hB x ∂S.measure = S.measure.real B := by
  have h := S.tendsto_eventLimit p MeasurableSet.univ hB
  simp only [univ_inter, Measure.restrict_univ,
    fun g ↦ (S.preserves g).measureReal_preimage hB.nullMeasurableSet] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem setIntegral_eventLimit_flip (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ x in A, S.eventLimit p hB x ∂S.measure =
    ∫ x in B, S.eventLimit (inverseUltrafilter p) hA x ∂S.measure := by
  rw [S.setIntegral_eventLimit p hA hB, S.setIntegral_eventLimit _ hB hA,
    ultrafilterOperator_inverse, ContinuousLinearMap.adjoint_inner_right]
  exact inner_re_symm (𝕜 := ℂ) _ _

/-- A zero rectangle is precisely an a.e. containment in the complementary support. -/
theorem zero_iff_misses (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ x in A, S.eventLimit p hB x ∂S.measure) = 0 ↔
      A ≤ᵐ[S.measure] {x | 0 < S.eventLimit p hB x}ᶜ := by
  have hn := S.eventLimit_nonneg p hB
  rw [integral_eq_zero_iff_of_nonneg_ae
    (hn.filter_mono (ae_mono Measure.restrict_le_self))
    (S.integrable_eventLimit p hB).integrableOn]
  change (∀ᵐ x ∂S.measure.restrict A, S.eventLimit p hB x = 0) ↔ _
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

theorem misses_iff_flip (hA : MeasurableSet A) (hB : MeasurableSet B) :
    A ≤ᵐ[S.measure] {x | 0 < S.eventLimit p hB x}ᶜ ↔
    B ≤ᵐ[S.measure] {x | 0 < S.eventLimit (inverseUltrafilter p) hA x}ᶜ := by
  rw [← S.zero_iff_misses p hA hB, ← S.zero_iff_misses _ hB hA,
    S.setIntegral_eventLimit_flip p hA hB]

theorem isLightlyMixingAlong_iff_eventLimit :
    S.IsLightlyMixingAlong p ↔
      ∀ (B : Set X) (hB : MeasurableSet B), 0 < S.measure B →
        ∀ᵐ x ∂S.measure, 0 < S.eventLimit p hB x := by
  constructor
  · intro h B hB hpos
    by_contra hn
    let A := {x | 0 < S.eventLimit p hB x}ᶜ
    have hA : MeasurableSet A :=
      (measurableSet_lt measurable_const (S.measurable_eventLimit p hB)).compl
    have hposA : 0 < S.measure A := pos_iff_ne_zero.mpr fun hz ↦ hn (ae_iff.mpr hz)
    obtain ⟨c,hc,hl⟩ := h A B hA hB hposA hpos
    have hz := (S.zero_iff_misses p hA hB).mpr (EventuallyLE.rfl)
    exact hc.not_ge (hz ▸ ge_of_tendsto (S.tendsto_eventLimit p hA hB) hl)
  · intro h A B hA hB ha hb
    have hn : 0 < ∫ x in A, S.eventLimit p hB x ∂S.measure := by
      apply lt_of_le_of_ne (ge_of_tendsto (S.tendsto_eventLimit p hA hB)
        (Eventually.of_forall fun _ ↦ measureReal_nonneg))
      intro he
      have ht := (S.zero_iff_misses p hA hB).mp he.symm
      apply ha.ne'
      have hnull : ∀ᵐ x ∂S.measure, x ∉ A := by
        filter_upwards [ht,h B hB hb] with x hx hp using fun hax ↦ hx hax hp
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull
    obtain ⟨c,hc,hl⟩ := exists_between hn
    exact ⟨c,hc,(S.tendsto_eventLimit p hA hB).eventually (le_mem_nhds hl)⟩

theorem isLightlyMixing_iff_free :
    S.IsLightlyMixing ↔ ∀ q ∈ freeUltrafilters G, S.IsLightlyMixingAlong q := by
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

end Mixing.System
end
end

/-! ## LightMixing.Intrinsic -/

/-! # The intrinsic support factor (Proposition 2.3 and §6.1)

The inverse ultrafilter only acts on an event already in the factor.
The family itself need not be closed under inversion.
-/
section
noncomputable section
open MeasureTheory Filter Set

namespace Mixing.System
variable {G X : Type*} [CommGroup G] [m : MeasurableSpace X] (S : System G X)
  (P : Set (Ultrafilter G))

/-- The action restricted to the support σ-algebra. -/
def supportFactor : System G (WithSigma (S.supportSigma P)) := by
  change @System G X _ (S.supportSigma P)
  let μ' : @Measure X (S.supportSigma P) := S.measure.trim (S.supportSigma_le P)
  refine @System.mk G X _ (S.supportSigma P) μ' ⟨?_⟩ S.act S.act_one S.act_mul ?_
  · rw [trim_measurableSet_eq _ (@MeasurableSet.univ X (S.supportSigma P)), measure_univ]
  · intro g
    let h := S.supportSigma_le P
    have hmeas := S.supportSigma_act_measurable P g
    refine @MeasurePreserving.mk X X (S.supportSigma P) (S.supportSigma P)
      (S.act g) μ' μ' hmeas ?_
    refine @Measure.ext X (S.supportSigma P) _ _ ?_
    intro A hA
    rw [@Measure.map_apply X X (S.supportSigma P) (S.supportSigma P) μ' (S.act g) hmeas A hA,
      trim_measurableSet_eq h (hmeas hA), trim_measurableSet_eq h hA,
      (S.preserves g).measure_preimage (h A hA).nullMeasurableSet]

def supportFactorMap : FactorMap S (S.supportFactor P) :=
  ⟨id, ⟨measurable_id'' (S.supportSigma_le P), (trim_eq_map (S.supportSigma_le P)).symm⟩,
    fun _ ↦ rfl⟩

theorem supportSigma_measurableSet_pos_inside (p : Ultrafilter G) {A : Set X}
    (hA : MeasurableSet[S.supportSigma P] A) :
    MeasurableSet[S.supportSigma P] {x | 0 < S.eventLimit p (S.supportSigma_le P A hA) x} := by
  let T := S.supportFactor P
  have he := (S.supportFactorMap P).eventLimit_comp p hA
  apply S.supportSigma_measurableSet_of_ae_eq P
    (measurableSet_lt measurable_const (S.measurable_eventLimit p _))
    (measurableSet_lt measurable_const (T.measurable_eventLimit p hA))
  filter_upwards [he] with x hx
  exact congrArg (fun r : ℝ ↦ 0 < r) hx

/-- A support can be recovered by applying the operator to an event in the factor. -/
theorem recover_support (p : Ultrafilter G) (hp : p ∈ P) {A : Set X} (hA : MeasurableSet A) :
    ∃ C : Set X, ∃ hC : MeasurableSet[S.supportSigma P] C,
      {x | 0 < S.eventLimit p hA x} =ᵐ[S.measure]
        {x | 0 < S.eventLimit p (S.supportSigma_le P C hC) x} := by
  let B := {x | 0 < S.eventLimit p hA x}ᶜ
  have hB : MeasurableSet[S.supportSigma P] B :=
    (S.supportSigma_measurableSet_pos P hp hA).compl
  have hB' := S.supportSigma_le P B hB
  let C := {x | 0 < S.eventLimit (inverseUltrafilter p) hB' x}ᶜ
  have hC : MeasurableSet[S.supportSigma P] C :=
    (S.supportSigma_measurableSet_pos_inside P (inverseUltrafilter p) hB).compl
  have hC' := S.supportSigma_le P C hC
  let D := {x | 0 < S.eventLimit p hC' x}ᶜ
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const (S.measurable_eventLimit p hC')).compl
  have hAC : A ≤ᵐ[S.measure] C :=
    (S.misses_iff_flip p hB' hA).mp EventuallyLE.rfl
  have hBD : B ≤ᵐ[S.measure] D :=
    (S.misses_iff_flip p hB' hC').mpr EventuallyLE.rfl
  have hDB : D ≤ᵐ[S.measure] B :=
    (S.misses_iff_flip p hD hA).mpr
      (hAC.trans ((S.misses_iff_flip p hD hC').mp EventuallyLE.rfl))
  refine ⟨C,hC,?_⟩
  filter_upwards [hBD,hDB] with x h₁ h₂
  exact propext (not_iff_not.mp ⟨h₁,h₂⟩)

theorem supportSigma_idempotent : (S.supportFactor P).supportSigma P = S.supportSigma P := by
  let T := S.supportFactor P
  let F := S.supportFactorMap P
  apply le_antisymm (T.supportSigma_le P)
  apply MeasurableSpace.generateFrom_le
  rintro A (⟨hA,hzero⟩ | ⟨p,hp,B,hB,rfl⟩)
  · have hm := S.supportSigma_measurableSet_null P hA hzero
    apply T.supportSigma_measurableSet_null P hm
    exact (trim_measurableSet_eq (S.supportSigma_le P) hm).trans hzero
  · have ha := S.supportSigma_measurableSet_pos P hp hB
    obtain ⟨C,hC,he⟩ := S.recover_support P p hp hB
    have hc := T.supportSigma_measurableSet_pos P hp hC
    have hm := T.supportSigma_le P _ hc
    apply T.supportSigma_measurableSet_of_ae_eq P ha hc
    have hu : {x | 0 < S.eventLimit p hB x} =ᵐ[S.measure]
        {x : X | 0 < T.eventLimit p hC x} := by
      refine he.trans ?_
      filter_upwards [F.eventLimit_comp p hC] with x hx
      exact congrArg (fun r : ℝ ↦ 0 < r) hx
    rw [ae_eq_set] at hu
    apply ae_eq_set.mpr
    exact ⟨(trim_measurableSet_eq (S.supportSigma_le P) (ha.diff hm)).trans hu.1,
      (trim_measurableSet_eq (S.supportSigma_le P) (hm.diff ha)).trans hu.2⟩

theorem supportFactor_isSupportGenerated : (S.supportFactor P).IsSupportGenerated P :=
  S.supportSigma_idempotent P

end Mixing.System
end
end

/-! ## LightMixing.Trivial -/

/-! # Detecting light mixing by the triviality of the support factor -/

section
noncomputable section
open MeasureTheory Filter Set

namespace Mixing.System
variable {G X : Type*} [CommGroup G] [m : MeasurableSpace X] (S : System G X)
  (P : Set (Ultrafilter G))

def TrivialSupport : Prop :=
  ∀ A : Set X, MeasurableSet[S.supportSigma P] A → S.measure A = 0 ∨ S.measure Aᶜ = 0

/-- The zero-one σ-algebra, considered as a collection of subsets of the original space. -/
@[instance_reducible] private def zeroOne (μ : Measure X) : MeasurableSpace X where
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

theorem trivialSupport_iff_along :
    S.TrivialSupport P ↔ ∀ p ∈ P, S.IsLightlyMixingAlong p := by
  constructor
  · intro ht p hp
    rw [S.isLightlyMixingAlong_iff_eventLimit]
    intro A hA ha
    rcases ht _ (S.supportSigma_measurableSet_pos P hp hA) with h|h
    · have hz : (univ : Set X) ≤ᵐ[S.measure] {x | 0 < S.eventLimit p hA x}ᶜ := by
        apply ae_le_set.mpr
        simpa using h
      have hzero := (S.zero_iff_misses p MeasurableSet.univ hA).mpr hz
      rw [Measure.restrict_univ,S.integral_eventLimit, measureReal_eq_zero_iff] at hzero
      exact (ha.ne' hzero).elim
    · exact ae_iff.mpr h
  · intro hl
    change S.supportSigma P ≤ zeroOne S.measure
    apply MeasurableSpace.generateFrom_le
    rintro A (⟨_,hzero⟩ | ⟨p,hp,B,hB,rfl⟩)
    · exact Or.inl hzero
    · rcases eq_or_ne (S.measure B) 0 with h|h
      · have hz := S.integral_eventLimit p hB
        rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h] at hz
        have he := (integral_eq_zero_iff_of_nonneg_ae (S.eventLimit_nonneg p hB)
          (S.integrable_eventLimit p hB)).mp hz
        left
        have hzero : ∀ᵐ x ∂S.measure, ¬0 < S.eventLimit p hB x := by
          filter_upwards [he] with x hx using not_lt_of_ge hx.le
        simpa only [not_not] using ae_iff.mp hzero
      · exact Or.inr (ae_iff.mp ((S.isLightlyMixingAlong_iff_eventLimit p).mp (hl p hp)
          B hB (pos_iff_ne_zero.mpr h)))

theorem trivialSupport_iff_light :
    S.TrivialSupport (freeUltrafilters G) ↔ S.IsLightlyMixing :=
  (S.trivialSupport_iff_along _).trans S.isLightlyMixing_iff_free.symm

/-- A failure of light mixing produces a specific nontrivial support-generated
factor together with its nonproduct graph joining. -/
theorem not_disjoint_supportFactor_of_nontrivial (hn : ¬ S.TrivialSupport P) :
    ¬ Mixing.Disjoint S (S.supportFactor P) := by
  unfold TrivialSupport at hn
  push Not at hn
  obtain ⟨A,hA,h₀,h₁⟩ := hn
  apply (S.supportFactorMap P).not_disjoint_of_event hA
  · rw [show (S.supportFactor P).measure A = S.measure A from
      trim_measurableSet_eq (S.supportSigma_le P) hA]
    exact pos_iff_ne_zero.mpr h₀
  · have he : (S.supportFactor P).measure A = S.measure A :=
      trim_measurableSet_eq (S.supportSigma_le P) hA
    rw [he]
    exact lt_of_le_of_ne prob_le_one (fun h ↦ h₁ (by
      rw [prob_compl_eq_one_sub (S.supportSigma_le P A hA), h, tsub_self]))

theorem not_disjoint_supportFactor_of_not_light (hn : ¬ S.IsLightlyMixing) :
    ¬ Mixing.Disjoint S (S.supportFactor (freeUltrafilters G)) :=
  S.not_disjoint_supportFactor_of_nontrivial _ (mt S.trivialSupport_iff_light.mp hn)

universe u
/-- The necessity direction of the duality, including prescribed families. -/
theorem lightAlong_of_disjoint_supportGenerated {W : Type u} [MeasurableSpace W]
    (T : System G W)
    (hd : ∀ (Y : Type u) [MeasurableSpace Y] (V : System G Y),
      V.IsSupportGenerated P → Mixing.Disjoint T V) :
    ∀ p ∈ P, T.IsLightlyMixingAlong p := by
  apply (T.trivialSupport_iff_along P).mp
  by_contra hn
  exact T.not_disjoint_supportFactor_of_nontrivial P hn
    (hd _ (T.supportFactor P) (T.supportFactor_isSupportGenerated P))

end Mixing.System
end
end

/-! ## LightMixing.Rigid -/

/-! # Rigidity and the comparison with the FMZ classes -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace Mixing
variable {G X X' Y Z : Type*} [CommGroup G]
  [m : MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] [MeasurableSpace Z]

theorem System.supportGenerated_of_identity (S : System G X) {P : Set (Ultrafilter G)}
    {p : Ultrafilter G} (hp : p ∈ P) (he : ultrafilterOperator S.koopmanRep p = 1) :
    S.IsSupportGenerated P := by
  apply le_antisymm (S.supportSigma_le P)
  intro A hA
  refine S.supportSigma_measurableSet_of_ae_eq P hA
    (S.supportSigma_measurableSet_pos P hp hA) ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA)
    (hμs := measure_ne_top S.measure A) (c := (1 : ℂ))] with x hx
  change (x ∈ A) = (0 < (ultrafilterOperator S.koopmanRep p (eventVector S hA) x).re)
  rw [he]
  change (x ∈ A) = (0 < (eventVector S hA x).re)
  change eventVector S hA x = _ at hx
  rw [hx]
  by_cases ha : x ∈ A <;> simp [ha]

theorem System.supportGenerated_of_rigid (S : System G X)
    (hr : IsRigidRepresentation S.koopmanRep) :
    S.IsSupportGenerated (freeUltrafilters G) := by
  obtain ⟨_,hp,he⟩ := exists_freeIdempotent_operator_eq_one_of_rigid _ hr
  exact S.supportGenerated_of_identity hp.1 he

theorem System.light_of_mixing_along (S : System G X) {P : Set (Ultrafilter G)}
    (hm : S.IsUMixing P) {p : Ultrafilter G} (hp : p ∈ P) : S.IsLightlyMixingAlong p := by
  intro A B hA hB ha hb
  have hl := (S.isUMixing_iff_events P).mp hm p hp A B hA hB
  have h : 0 < S.measure.real A * S.measure.real B :=
    mul_pos (ENNReal.toReal_pos ha.ne' (measure_ne_top _ _))
      (ENNReal.toReal_pos hb.ne' (measure_ne_top _ _))
  obtain ⟨c,hc,hc'⟩ := exists_between h
  exact ⟨c,hc,(hl.eventually (lt_mem_nhds hc')).mono fun _ hx ↦ le_of_lt hx⟩

theorem System.light_of_strong (S : System G X) (hm : IsStronglyMixing S.koopmanZeroRep) :
    S.IsLightlyMixing :=
  S.isLightlyMixing_iff_free.mpr fun _ hp ↦ S.light_of_mixing_along
    ((isStronglyMixing_iff_isUMixing_free _).mp hm) hp

theorem FactorMap.support_multiplier_strong [StandardBorelSpace X] [Nonempty X]
    [StandardBorelSpace X'] [StandardBorelSpace Y] [Nonempty Y]
    {T : System G X} {T' : System G X'} {S : System G Y} {R : System G Z}
    (f : FactorMap T T') (hg : T.IsSupportGenerated (freeUltrafilters G))
    (hm : IsStronglyMixing R.koopmanZeroRep) (hd : Disjoint S R)
    {σ : Measure (X' × Y)} (hσ : IsJoining T' S σ) : Disjoint hσ.system R :=
  corollary7_i_stronglyMixing f (T.isUGenerated_of_support _ hg) hm hd hσ

end Mixing
end
end

/-! ## LightMixing.Family -/

/-! # Lifting countable joinings through factor maps

Take the product of the conditional probabilities over each point of the
given joining. Countability lets us impose the equivariance and fibre
conditions on every coordinate simultaneously. -/

section
noncomputable section
open MeasureTheory Set ProbabilityTheory
open scoped ProbabilityTheory

namespace Mixing
variable {G ι : Type*} [CommGroup G] {X Y : ι → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
  [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
  {T : ∀ i, System G (X i)} {S : ∀ i, System G (Y i)}
  (f : ∀ i, FactorMap (T i) (S i))

def familyKernel : Kernel (∀ i, Y i) (∀ i, X i) where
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

instance : IsMarkovKernel (familyKernel f) :=
  ⟨fun y ↦ by
    change IsProbabilityMeasure (Measure.infinitePi (fun i ↦ (f i).conditionalKernel (y i)))
    infer_instance⟩

theorem familyKernel_eval (y : ∀ i, Y i) (i : ι) :
    (familyKernel f y).map (fun x ↦ x i) = (f i).conditionalKernel (y i) :=
  Measure.infinitePi_map_eval _ i

variable {σ : Measure (∀ i, Y i)} (h : IsFamilyJoining S σ)

include h in
theorem familyLift_marginal (i : ι) :
    MeasurePreserving (fun x : ∀ i, X i ↦ x i) (familyKernel f ∘ₘ σ) (T i).measure := by
  refine ⟨measurable_pi_apply i,?_⟩
  rw [Measure.map_comp _ _ (measurable_pi_apply i)]
  calc
    _ = (f i).conditionalKernel ∘ₘ (σ.map fun y ↦ y i) := by
      rw [Measure.bind_map (measurable_pi_apply i).aemeasurable
        (f i).conditionalKernel.aemeasurable]
      congr
      funext y
      rw [Kernel.map_apply _ (measurable_pi_apply i)]
      exact familyKernel_eval f y i
    _ = _ := by rw [(h.coordinate i).map_eq, (f i).comp_conditionalKernel]

variable [Countable ι]
include h in
theorem familyLift_invariant (g : G) :
    MeasurePreserving (fun x : ∀ i, X i ↦ fun i ↦ (T i).act g (x i))
      (familyKernel f ∘ₘ σ) (familyKernel f ∘ₘ σ) := by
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
    _ = (σ.map b).bind (familyKernel f) := by
      rw [Measure.bind_map hb.measurable.aemeasurable (familyKernel f).aemeasurable]
      apply Measure.bind_congr_right
      filter_upwards [he] with y hy
      rw [Kernel.map_apply _ ha]
      exact (Measure.infinitePi_map_pi (fun i ↦ (f i).conditionalKernel (y i))
        (f := fun i ↦ (T i).act g) (fun i ↦ ((T i).preserves g).measurable)).trans
        (by simp_rw [hy]; rfl)
    _ = _ := by rw [hb.map_eq]

variable [∀ i, StandardBorelSpace (Y i)]

include h in
theorem familyLift_projection :
    MeasurePreserving (fun x : ∀ i, X i ↦ fun i ↦ (f i).toFun (x i))
      (familyKernel f ∘ₘ σ) σ := by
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
  have he' : a =ᵐ[familyKernel f y] fun _ ↦ y := by
    have h' : ∀ᵐ x ∂familyKernel f y, ∀ i, a x i = y i := by
      apply ae_all_iff.mpr
      intro i
      have hm : MeasurePreserving (fun x : ∀ i, X i ↦ x i) (familyKernel f y)
          ((f i).conditionalKernel (y i)) :=
        ⟨measurable_pi_apply i, familyKernel_eval f y i⟩
      exact hm.quasiMeasurePreserving.ae (hy i)
    filter_upwards [h'] with x hx using funext hx
  rw [Measure.map_congr he',Measure.map_const,measure_univ,one_smul]

include h f in
theorem IsFamilyJoining.exists_lift :
    ∃ (τ : Measure (∀ i, X i)) (j : IsFamilyJoining T τ),
      Nonempty (FactorMap j.system h.system) := by
  have := h.probability
  let j : IsFamilyJoining T (familyKernel f ∘ₘ σ) :=
    ⟨inferInstance,familyLift_marginal f h,familyLift_invariant f h⟩
  refine ⟨_,j,⟨⟨_,familyLift_projection f h,?_⟩⟩⟩
  intro g
  funext x i
  exact congrFun ((f i).equivariant g) (x i)

end Mixing
end
end

/-! ## LightMixing.Characteristic -/

/-! # The characteristic class generated by support-generated systems

The witness for membership is a standard Borel support-generated extension.
Products indexed by countable types remain within the chosen universe. -/

section
noncomputable section

open MeasureTheory Set
namespace Mixing
universe u

variable {G : Type*} [CommGroup G]

/-- A standard Borel presentation of an extension witnessing membership in
the factor closure of the support-generated systems. -/
structure SupportCover (P : Set (Ultrafilter G)) {Y : Type u} [MeasurableSpace Y]
    (S : System G Y) where
  space : Type u
  [meas : MeasurableSpace space]
  [standard : StandardBorelSpace space]
  [inh : Nonempty space]
  extension : System G space
  generated : extension.IsSupportGenerated P
  factor : FactorMap extension S

attribute [instance] SupportCover.meas SupportCover.standard SupportCover.inh

def System.InSupportClosure {Y : Type u} [MeasurableSpace Y] (S : System G Y)
    (P : Set (Ultrafilter G)) : Prop := Nonempty (SupportCover P S)

variable {P : Set (Ultrafilter G)}
  {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
  {T : System G X} {S : System G Y}

theorem System.inSupportClosure_of_generated [StandardBorelSpace X]
    (hg : T.IsSupportGenerated P) : T.InSupportClosure P := by
  have : Nonempty X := ⟨(Filter.Eventually.exists (Filter.Eventually.of_forall (f := ae T.measure) (fun _ ↦ True.intro))).choose⟩
  exact ⟨{ space := X, extension := T, generated := hg
           factor := ⟨id,MeasurePreserving.id _,fun _ ↦ rfl⟩ }⟩

theorem FactorMap.inSupportClosure (f : FactorMap T S) (ht : T.InSupportClosure P) :
    S.InSupportClosure P := by
  obtain ⟨c⟩ := ht
  exact ⟨{ space := c.space, extension := c.extension, generated := c.generated
           factor := f.comp c.factor }⟩

/-- Closure under arbitrary countable invariant joinings, including dependent
families of distinct phase spaces. -/
theorem IsFamilyJoining.inSupportClosure {ι : Type u} [Countable ι]
    {Z : ι → Type u} [∀ i, MeasurableSpace (Z i)] [∀ i, StandardBorelSpace (Z i)]
    {V : ∀ i, System G (Z i)} {σ : Measure (∀ i, Z i)} (h : IsFamilyJoining V σ)
    (hc : ∀ i, (V i).InSupportClosure P) : h.system.InSupportClosure P := by
  let c (i : ι) : SupportCover P (V i) := Classical.choice (hc i)
  obtain ⟨τ,j,⟨f⟩⟩ := IsFamilyJoining.exists_lift (fun i ↦ (c i).factor) h
  exact f.inSupportClosure (System.inSupportClosure_of_generated
    (j.isSupportGenerated (fun i ↦ (c i).generated)))

/-- Minimality already follows from closure under factors alone. Together
with the two closure theorems this identifies the characteristic closure. -/
theorem System.InSupportClosure.minimal
    (D : ∀ {W : Type u} [MeasurableSpace W], System G W → Prop)
    (hg : ∀ {W : Type u} [MeasurableSpace W] [StandardBorelSpace W] (R : System G W),
      R.IsSupportGenerated P → D R)
    (hf : ∀ {W : Type u} [MeasurableSpace W] [StandardBorelSpace W] {R : System G W},
      FactorMap R S → D R → D S)
    (hs : S.InSupportClosure P) : D S := by
  obtain ⟨c⟩ := hs
  exact hf c.factor (hg c.extension c.generated)

end Mixing
end
end

/-! ## LightMixing.Mild -/

/-! # Light mixing implies mild mixing

A vector fixed by an ultrafilter limit returns in measure. If almost all of
its values do not lie in one arbitrarily small ball, light mixing forces a
positive proportion of large displacements, a contradiction. -/

section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology

namespace Mixing.System
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] (S : System G X)

private theorem small_ball (f : X → ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℂ, 0 < S.measure {x | dist (f x) c < ε} := by
  obtain ⟨d,hd⟩ := exists_dense_seq ℂ
  by_contra! h
  have hn : S.measure (⋃ n, {x | dist (f x) (d n) < ε}) = 0 :=
    measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (h (d n))
  have hu : (univ : Set X) ⊆ ⋃ n, {x | dist (f x) (d n) < ε} :=
    fun x _ ↦ mem_iUnion.mpr (Metric.denseRange_iff.mp hd (f x) ε hε)
  exact (show S.measure univ ≠ 0 by simp) (measure_mono_null hu hn)

private theorem concentration {p : Ultrafilter G} (hl : S.IsLightlyMixingAlong p)
    (f : Lp ℂ 2 S.measure)
    (ht : Tendsto (fun g ↦ S.koopmanRep g f) (p : Filter G) (𝓝 f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℂ, ∀ᵐ x ∂S.measure, dist (f x) c < 2 * ε := by
  obtain ⟨c,hc⟩ := S.small_ball f ε hε
  refine ⟨c,?_⟩
  rw [ae_iff]
  by_contra hn
  have hm := ((Lp.stronglyMeasurable f).measurable).dist (measurable_const (a := c))
  obtain ⟨r,hr,hb⟩ := hl _ _ (measurableSet_lt hm measurable_const)
    (measurableSet_lt hm measurable_const).compl hc (pos_iff_ne_zero.mpr hn)
  let E (g : G) := {x | ε ≤ dist (S.koopmanRep g f x) (f x)}
  have hd : Tendsto (fun g ↦ S.measure (E g)) (p : Filter G) (𝓝 0) :=
    tendstoInMeasure_iff_dist.mp (tendstoInMeasure_of_tendsto_Lp ht) ε hε
  have hz : Tendsto (fun g ↦ S.measure.real (E g)) (p : Filter G) (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def, Measure.real_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd
  obtain ⟨g,h₁,h₂⟩ := (hb.and (hz.eventually (gt_mem_nhds hr))).exists
  apply (not_lt_of_ge (h₁.trans _)) h₂
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  have hae : (S.koopmanRep g f : X → ℂ) =ᵐ[S.measure] (f : X → ℂ) ∘ S.act g :=
    Lp.coeFn_compMeasurePreserving f (S.preserves g)
  filter_upwards [hae] with x hx
  rintro ⟨ha,hb'⟩
  change dist (f x) c < ε at ha
  change ¬dist (f (S.act g x)) c < 2 * ε at hb'
  change ε ≤ dist (S.koopmanRep g f x) (f x)
  rw [hx, Function.comp_apply]
  linarith [dist_triangle (f (S.act g x)) (f x) c]

/-- A centered vector cannot be fixed by a positivity-improving limit. -/
theorem no_fixed_vector {p : Ultrafilter G} (hl : S.IsLightlyMixingAlong p)
    (f : meanZero S.measure) (hf : ultrafilterOperator S.koopmanZeroRep p f = f) : f = 0 := by
  have ht : Tendsto (fun g ↦ S.koopmanRep g f.val) (p : Filter G) (𝓝 f.val) :=
    (continuous_subtype_val.tendsto f).comp
      (tendsto_orbit_of_ultrafilter_fixed _ p f hf)
  choose c hc using fun n : ℕ ↦ S.concentration hl f.val ht
    (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have hall : ∀ᵐ x ∂S.measure, ∀ n : ℕ, dist (f.val x) (c n) < 2 * (1 / ((n : ℝ) + 1)) :=
    ae_all_iff.mpr hc
  obtain ⟨y,hy⟩ := hall.exists
  have he : (f.val : X → ℂ) =ᵐ[S.measure] (fun _ ↦ f.val y) := by
    filter_upwards [hall] with x hx
    by_contra hne
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < dist (f.val x) (f.val y) / 4 from
      div_pos (dist_pos.mpr hne) (by norm_num))
    have hh := dist_triangle (f.val x) (c n) (f.val y)
    rw [dist_comm (c n)] at hh
    linarith [hx n,hy n]
  have h0 := (mem_meanZero_iff_integral _ _).mp f.property
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul] at h0
  apply Subtype.ext
  apply Lp.ext
  exact he.trans (by rw [h0]; exact (Lp.coeFn_zero _ _ _).symm)

theorem mild_of_light (hl : S.IsLightlyMixing) : IsMildlyMixing S.koopmanZeroRep := by
  rintro f ⟨g,hg,hf⟩
  obtain ⟨p,hp,he⟩ := exists_freeIdempotent_fixed_of_rigidAlong _ g hg f hf
  exact S.no_fixed_vector (S.isLightlyMixing_iff_free.mp hl p hp.1) f he

end Mixing.System
end
end
