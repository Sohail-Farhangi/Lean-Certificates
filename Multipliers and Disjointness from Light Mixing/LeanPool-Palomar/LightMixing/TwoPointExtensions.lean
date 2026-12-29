module

public import LightMixing.Covers
public import LightMixing.MildExample
public import LightMixing.SupportDegreeBound
public import LightMixing.SupportFactors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Instances.ZMod
public import Mixing.FMZDisintegration

@[expose] public section

/-! ## LightMixing.DegreeLift -/

/-! # Lifting supports of an invariant component back to the whole space -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing

variable {G J X : Type*} [CommGroup G] [CommGroup J] [MeasurableSpace X]
    {T : Mixing.System G X} {V : Mixing.System J X} {C : Set X} {z : ℝ≥0∞}

/-- The limiting indicator in the restricted system agrees with the
global limiting indicator for the chosen representatives. -/
theorem eventLimit_on_component (hC : MeasurableSet C)
    (hV : V.measure = z • T.measure.restrict C) (hfin : z ≠ ∞)
    (r : J → G) (hr : ∀ j x, x ∈ C → V.act j x = T.act (r j) x)
    (q : Ultrafilter J) {B : Set X} (hB : MeasurableSet B) :
    V.eventLimit q hB =ᵐ[V.measure] T.eventLimit (q.map r) hB := by
  have hi : Integrable (T.eventLimit (q.map r) hB) V.measure := by
    rw [hV]
    exact ((T.integrable_eventLimit _ hB).restrict).smul_measure hfin
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ ↦ (V.integrable_eventLimit _ hB).integrableOn)
    (fun _ _ _ ↦ hi.integrableOn)
  intro A hA _
  have hl := T.tendsto_eventLimit (q.map r) (hA.inter hC) hB
  rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff] at hl
  apply tendsto_nhds_unique (V.tendsto_eventLimit q hA hB)
  rw [hV,Measure.restrict_smul,Measure.restrict_restrict hA,integral_smul_measure,smul_eq_mul]
  apply (hl.const_mul z.toReal).congr'
  apply Eventually.of_forall
  intro j
  change z.toReal * T.measure.real ((A ∩ C) ∩ T.act (r j) ⁻¹' B) =
    (z • T.measure.restrict C).real (A ∩ V.act j ⁻¹' B)
  rw [measureReal_def,measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    Measure.restrict_apply (hA.inter ((V.preserves j).measurable hB)),inter_right_comm]
  have he : A ∩ V.act j ⁻¹' B ∩ C = A ∩ T.act (r j) ⁻¹' B ∩ C := by
    ext x
    by_cases hx : x ∈ C
    · simp [hx,hr j x hx]
    · simp [hx]
  rw [he]

@[instance_reducible] private def intersectedSigma {m : MeasurableSpace X}
    (C : Set X) (hm : MeasurableSet[m] C) : MeasurableSpace X where
  MeasurableSet' A := MeasurableSet[m] (A ∩ C)
  measurableSet_empty := by simp
  measurableSet_compl A h := by
    rw [show Aᶜ ∩ C = C \ (A ∩ C) by ext; simp; tauto]
    exact hm.diff h
  measurableSet_iUnion f hf := by
    rw [iUnion_inter]
    exact MeasurableSet.iUnion hf

/-- If a component generates all its events, then each such event,
intersected with the component, belongs to the global support algebra. -/
theorem lift_component_support
    (hC : MeasurableSet[T.supportSigma (freeUltrafilters G)] C)
    (hV : V.measure = z • T.measure.restrict C) (hfin : z ≠ ∞) (hz : z ≠ 0)
    (r : J → G) (hinj : Function.Injective r)
    (hr : ∀ j x, x ∈ C → V.act j x = T.act (r j) x)
    (hgen : V.IsSupportGenerated (freeUltrafilters J)) {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet[T.supportSigma (freeUltrafilters G)] (A ∩ C) := by
  have hm := T.supportSigma_le _ _ hC
  have hle : V.supportSigma (freeUltrafilters J) ≤
      @intersectedSigma X (T.supportSigma (freeUltrafilters G)) C hC := by
    apply MeasurableSpace.generateFrom_le
    rintro B (⟨hb,hz'⟩|⟨q,hq,D,hD,rfl⟩)
    · rw [hV,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hb] at hz'
      exact T.supportSigma_measurableSet_null _ (hb.inter hm)
        ((mul_eq_zero.mp hz').resolve_left hz)
    · have hp : q.map r ∈ freeUltrafilters G := by
        change ((q.map r : Ultrafilter G) : Filter G) ≤ cofinite
        rw [Ultrafilter.coe_map]
        exact (hinj.tendsto_cofinite.mono_left hq)
      apply T.supportSigma_measurableSet_of_ae_eq _
        ((measurableSet_lt measurable_const (V.measurable_eventLimit q hD)).inter hm)
        ((T.supportSigma_measurableSet_pos _ hp hD).inter hC)
      have hh := eventLimit_on_component hm hV hfin r hr q hD
      rw [hV,Measure.ae_ennreal_smul_measure_eq hz] at hh
      rw [eventuallyEqSet_iff]
      filter_upwards [(ae_restrict_iff' hm).mp hh] with x hx
      by_cases h : x ∈ C
      · simp [h,hx h]
      · simp [h]
  exact hle A (by rw [show V.supportSigma (freeUltrafilters J) = _ from hgen]; exact hA)

end LightMixing
end

/-! ## LightMixing.DegreeInvariant -/

/-! # Invariant components of the finite limit -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology

namespace LightMixing

variable {G X ι : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

/-- Events invariant along the sampling ultrafilter are fixed by the limit. -/
theorem eventLimit_of_fixed {A : Set X} (hA : MeasurableSet A)
    {p : Ultrafilter G}
    (h : ∀ᶠ g in (p : Filter G), T.act g ⁻¹' A =ᵐ[T.measure] A) :
    T.eventLimit p hA =ᵐ[T.measure] A.indicator (fun _ ↦ (1 : ℝ)) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · exact fun _ _ _ ↦ (T.integrable_eventLimit p hA).integrableOn
  · exact fun _ _ _ ↦ ((integrable_const _).indicator hA).integrableOn
  intro B hB _
  rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  refine tendsto_nhds_unique (T.tendsto_eventLimit p hB hA) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with g hg
  apply measureReal_congr
  filter_upwards [hg] with x hx
  exact propext (and_congr_right fun _ ↦ (iff_of_eq hx).symm)

theorem supportSigma_of_fixed {A : Set X} (hA : MeasurableSet A)
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (h : ∀ᶠ g in (p : Filter G), T.act g ⁻¹' A =ᵐ[T.measure] A) :
    MeasurableSet[T.supportSigma (freeUltrafilters G)] A := by
  apply T.supportSigma_measurableSet_of_ae_eq _ hA (T.supportSigma_measurableSet_pos _ hp hA)
  rw [eventuallyEqSet_iff]
  filter_upwards [eventLimit_of_fixed hA h] with x hx
  by_cases hxA : x ∈ A <;> simp [hx,hxA]

/-- An infinite kernel of the action gives every support event, even with
no restriction on the other elements of the group. -/
theorem support_generated_of_infinite_kernel (H : Set G) (hH : H.Infinite)
    (hfix : ∀ g ∈ H, T.act g =ᵐ[T.measure] id) :
    T.IsSupportGenerated (freeUltrafilters G) := by
  let _ := frequently_mem_iff_neBot.mp hH.frequently_cofinite
  obtain ⟨p,hp⟩ := exists_ultrafilter_le (cofinite ⊓ 𝓟 H)
  apply le_antisymm (T.supportSigma_le _)
  intro A hA
  apply supportSigma_of_fixed hA (p := p) (hp.trans inf_le_left)
  have hmem : ∀ᶠ g in (p : Filter G), g ∈ H := le_principal_iff.mp (hp.trans inf_le_right)
  filter_upwards [hmem] with g hg
  filter_upwards [hfix g hg] with x hx
  exact propext (show T.act g x ∈ A ↔ x ∈ A by rw [hx]; rfl)

variable [Fintype ι] {p : Ultrafilter G} {w : ι → ℝ} {S : ι → X → X}

/-- For an invariant event, the transition probability of each summand
across the boundary is zero. -/
theorem FiniteRectangleLimit.no_crossing (h : FiniteRectangleLimit T p w S)
    (hw : ∀ i, 0 < w i) {A : Set X} (hA : MeasurableSet A)
    (hinv : ∀ g, T.act g ⁻¹' A = A) (i : ι) :
    S i ⁻¹' A ≤ᵐ[T.measure] A := by
  have hc := h _ _ hA.compl hA
  simp only [hinv, compl_inter_self, measureReal_empty] at hc
  have he : ∑ j, w j * T.measure.real (Aᶜ ∩ S j ⁻¹' A) = 0 :=
    tendsto_nhds_unique hc tendsto_const_nhds
  have hn := Finset.single_le_sum (f := fun j ↦ w j * T.measure.real (Aᶜ ∩ S j ⁻¹' A))
    (fun j _ ↦ mul_nonneg (hw j).le measureReal_nonneg) (Finset.mem_univ i)
  rw [he] at hn
  have hzero := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm (nonpos_of_mul_nonpos_right hn (hw i)) measureReal_nonneg)
  rw [ae_le_set]
  rw [sdiff_eq, inter_comm]
  exact hzero

theorem FiniteRectangleLimit.preserves_components (h : FiniteRectangleLimit T p w S)
    (hw : ∀ i, 0 < w i) {A : Set X} (hA : MeasurableSet A)
    (hinv : ∀ g, T.act g ⁻¹' A = A) (i : ι) :
    S i ⁻¹' A =ᵐ[T.measure] A := by
  have hcomp := h.no_crossing hw hA.compl (fun g ↦ by rw [preimage_compl, hinv]) i
  rw [eventuallyEqSet_iff]
  filter_upwards [h.no_crossing hw hA hinv i,hcomp] with x hx hy
  exact ⟨hx,fun h' ↦ by_contra fun hn ↦ hy hn h'⟩

end LightMixing
end

/-! ## LightMixing.DegreeStabilizer -/

/-! # Invariant pieces and their stabilizers -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X ι : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

/-- Stabilizers are subgroups in the pointwise action model. -/
def actionStabilizer (T : Mixing.System G X) (x : X) : Subgroup G where
  carrier := {g | T.act g x = x}
  one_mem' := by simp [T.act_one]
  mul_mem' := by
    intro g h hg hh
    change T.act g x = x at hg
    change T.act h x = x at hh
    change T.act (g * h) x = x
    rw [T.act_mul,Function.comp_apply,hh,hg]
  inv_mem' := by
    intro g hg
    change T.act g x = x at hg
    change T.act g⁻¹ x = x
    have h : (T.act g⁻¹ ∘ T.act g) x = x := by
      rw [← T.act_mul, inv_mul_cancel, T.act_one]
      rfl
    rwa [Function.comp_apply, hg] at h

theorem actionStabilizer_invariant (T : Mixing.System G X) (x : X) (a : G) :
    actionStabilizer T (T.act a x) = actionStabilizer T x := by
  ext g
  change T.act g (T.act a x) = T.act a x ↔ T.act g x = x
  have hinj : Function.LeftInverse (T.act a⁻¹) (T.act a) := by
    intro z
    change (T.act a⁻¹ ∘ T.act a) z = z
    rw [← T.act_mul, inv_mul_cancel, T.act_one]
    rfl
  change (T.act g ∘ T.act a) x = _ ↔ _
  rw [← T.act_mul, mul_comm, T.act_mul, Function.comp_apply]
  exact hinj.injective.eq_iff

theorem actionStabilizer_eq_bot {x : X} (h : ∀ g : G, g ≠ 1 → T.act g x ≠ x) :
    actionStabilizer T x = ⊥ := by
  ext g
  change T.act g x = x ↔ g ∈ (⊥ : Subgroup G)
  rw [Subgroup.mem_bot]
  exact ⟨fun he ↦ by_contra fun hn ↦ h g hn he, fun he ↦ by rw [he,T.act_one]; rfl⟩

variable [Countable G]

/-- A finitely generated abelian group has just countably many subgroups. -/
theorem countable_subgroups_fg [Group.FG G] : Countable (Subgroup G) := by
  apply Function.Surjective.countable (f := fun F : Finset G ↦ Subgroup.closure (F : Set G))
  intro H
  have hfg : H.FG := by
    rw [Subgroup.fg_iff_add_fg, ← H.toAddSubgroup.toIntSubmodule_toAddSubgroup,
      ← Submodule.fg_iff_addSubgroup_fg]
    exact IsNoetherian.noetherian _
  obtain ⟨F,hF,hfin⟩ := H.fg_iff.mp hfg
  exact ⟨hfin.toFinset,by simpa using hF⟩

variable [MeasurableEq X]

/-- The partition by stabilizer has measurable fibers. -/
theorem measurableSet_actionStabilizer (T : Mixing.System G X) (H : Subgroup G) :
    MeasurableSet {x | actionStabilizer T x = H} := by
  have he : {x | actionStabilizer T x = H} =
      ⋂ g : G, {x | T.act g x = x ↔ g ∈ H} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    exact Subgroup.ext_iff
  rw [he]
  apply MeasurableSet.iInter
  intro g
  have h := measurableSet_eq_fun (T.preserves g).measurable measurable_id
  by_cases hg : g ∈ H
  · simpa [hg] using h
  · simpa [hg,Set.compl_ofPred] using h.compl

/-- Ergodicity implies an almost surely constant stabilizer, including
when the subgroup space is uncountable. -/
theorem ae_constant_stabilizer (hT : T.IsErgodic) :
    ∃ H : Subgroup G, ∀ᵐ x ∂T.measure, actionStabilizer T x = H := by
  let f : G → X → Bool := fun g x ↦ if g ∈ actionStabilizer T x then true else false
  have h (g : G) : ∃ c : Bool, ∀ᵐ x ∂T.measure, f g x = c := by
    have hm : Measurable (f g) := measurable_const.ite
      (measurableSet_eq_fun (T.preserves g).measurable measurable_id) measurable_const
    apply Mixing.System.ae_eq_const_of_invariance hT hm
    intro a
    exact Eventually.of_forall fun x ↦ by simp [f,actionStabilizer_invariant]
  choose c hc using h
  have h' := ae_all_iff.mpr hc
  obtain ⟨x,hx⟩ := h'.exists
  refine ⟨actionStabilizer T x, ?_⟩
  filter_upwards [h'] with y hy
  ext g
  have he := (hy g).trans (hx g).symm
  simpa [f] using he

end LightMixing
end

/-! ## LightMixing.DegreeQuotient -/

/-! # A constant stabilizer component and its free quotient action -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] {T : Mixing.System G X}

def stabilizerCell (T : Mixing.System G X) (H : Subgroup G) : Set X :=
  {x | actionStabilizer T x = H}

theorem stabilizerCell_invariant (T : Mixing.System G X) (H : Subgroup G) (g : G) :
    T.act g ⁻¹' stabilizerCell T H = stabilizerCell T H := by
  ext x
  simp [stabilizerCell,actionStabilizer_invariant]

def cellAction (T : Mixing.System G X) (H : Subgroup G) (a : G ⧸ H) : X → X :=
  (stabilizerCell T H).piecewise (T.act a.out) id

theorem cellAction_mk (H : Subgroup G) (g : G) {x : X} (hx : x ∈ stabilizerCell T H) :
    cellAction T H (QuotientGroup.mk g) x = T.act g x := by
  obtain ⟨r,hr⟩ := QuotientGroup.mk_out_eq_mul H g
  have hfix : T.act r x = x := by
    change r.val ∈ actionStabilizer T x
    rw [show actionStabilizer T x = H from hx]
    exact r.property
  rw [cellAction,Set.piecewise_eq_of_mem _ _ _ hx,hr,T.act_mul,Function.comp_apply,hfix]

theorem quotient_escapes (H : Subgroup G) [Finite H] :
    Tendsto (QuotientGroup.mk : G → G ⧸ H) cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro a
  have hf := (Set.finite_univ : (univ : Set H).Finite).image (fun h : H ↦ a.out * h.val)
  refine hf.subset ?_
  intro g hg
  change (QuotientGroup.mk g : G ⧸ H) = a at hg
  have he : a.out⁻¹ * g ∈ H :=
    QuotientGroup.eq.mp ((QuotientGroup.out_eq' a).trans hg.symm)
  exact ⟨⟨_,he⟩,mem_univ _,mul_inv_cancel_left _ _⟩

theorem quotient_infinite (H : Subgroup G) [Finite H] [Infinite G] :
    Infinite (G ⧸ H) := by
  have h := (quotient_escapes H).neBot
  by_contra! hf
  exact h.ne (by simp)

variable [Countable G] [MeasurableEq X] {H : Subgroup G}

def quotientCell (T : Mixing.System G X) (H : Subgroup G)
    (hH : T.measure (stabilizerCell T H) ≠ 0) : Mixing.System (G ⧸ H) X where
  measure := (T.measure (stabilizerCell T H))⁻¹ • T.measure.restrict (stabilizerCell T H)
  probability := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      ENNReal.inv_mul_cancel hH (measure_ne_top _ _)]
  act := cellAction T H
  act_one := by
    funext x
    by_cases hx : x ∈ stabilizerCell T H
    · change cellAction T H (QuotientGroup.mk 1) x = id x
      rw [cellAction_mk _ _ hx,T.act_one]
    · simp [cellAction,hx]
  act_mul := by
    intro a b
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective b
    funext x
    by_cases hx : x ∈ stabilizerCell T H
    · have hk : T.act k x ∈ stabilizerCell T H := by
        change x ∈ T.act k ⁻¹' stabilizerCell T H
        rwa [stabilizerCell_invariant]
      rw [← QuotientGroup.mk_mul,cellAction_mk _ _ hx,Function.comp_apply,
        cellAction_mk _ _ hx,cellAction_mk _ _ hk,T.act_mul,Function.comp_apply]
    · simp [cellAction,hx]
  preserves := by
    intro a
    apply MeasurePreserving.smul_measure
    have hm : MeasurableSet (stabilizerCell T H) := measurableSet_actionStabilizer _ _
    have hp := (T.preserves a.out).restrict_preimage hm
    rw [stabilizerCell_invariant] at hp
    apply hp.congr ((T.preserves _).measurable.piecewise hm measurable_id)
    filter_upwards [ae_restrict_mem hm] with x hx
    simp [hx]

theorem quotientCell_free (hH : T.measure (stabilizerCell T H) ≠ 0) :
    ∀ᵐ x ∂(quotientCell T H hH).measure, ∀ g : G ⧸ H, g ≠ 1 → (quotientCell T H hH).act g x ≠ x := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (measurableSet_actionStabilizer T H)] with x hx g hg he
  obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective g
  apply hg
  apply (QuotientGroup.eq_one_iff _).mpr
  rw [← show actionStabilizer T x = H from hx]
  exact (cellAction_mk H k hx).symm.trans he

variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {S : ι → X ≃ᵐ X} {p : Ultrafilter G}

theorem FiniteRectangleLimit.quotientCell_limit
    (hl : FiniteRectangleLimit T p w (fun i ↦ S i))
    (hH : T.measure (stabilizerCell T H) ≠ 0) :
    FiniteRectangleLimit (quotientCell T H hH) (p.map QuotientGroup.mk) w (fun i ↦ S i) := by
  intro A B hA hB
  rw [Ultrafilter.coe_map,Filter.tendsto_map'_iff]
  let C := stabilizerCell T H
  have hm : MeasurableSet C := measurableSet_actionStabilizer _ _
  let z := (T.measure C)⁻¹
  have hr (D : Set X) (hD : MeasurableSet D) :
      (quotientCell T H hH).measure.real (A ∩ D) =
      z.toReal * T.measure.real ((A ∩ C) ∩ D) := by
    change (z • T.measure.restrict C).real (A ∩ D) = _
    rw [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      Measure.restrict_apply (hA.inter hD),inter_right_comm]
    rfl
  have ha (g : G) :
      (quotientCell T H hH).measure.real (A ∩ (quotientCell T H hH).act
        (QuotientGroup.mk g) ⁻¹' B) =
      z.toReal * T.measure.real ((A ∩ C) ∩ T.act g ⁻¹' B) := by
    rw [hr _ (((quotientCell T H hH).preserves _).measurable hB)]
    congr 2
    ext x
    by_cases hx : x ∈ C
    · simp [quotientCell,cellAction_mk H g hx]
    · simp [hx]
  simp only [Function.comp_def,ha,hr _ ((S _).measurable hB)]
  simpa only [Finset.mul_sum,mul_left_comm] using
    (hl _ _ (hA.inter hm) hB).const_mul z.toReal

end LightMixing
end
end

/-! ## LightMixing.DegreeCell -/

/-! # Choosing the two-sheet extension over one stabilizer cell -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing

variable {G X : Type*} [CommGroup G] [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
    {T : Mixing.System G X} {H : Subgroup G}

omit [StandardBorelSpace X] in
theorem sheetMeasure_scale_restrict {μ : Measure X} {C : Set X} (hC : MeasurableSet C)
    (z : ℝ≥0∞) :
    sheetMeasure (z • μ.restrict C) = z • (sheetMeasure μ).restrict (Prod.fst ⁻¹' C) := by
  ext A hA
  rw [sheetMeasure_apply hA, Measure.smul_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_apply (measurable_prodMk_right hA),
    Measure.restrict_apply (measurable_prodMk_right hA), Measure.restrict_apply hA,
    sheetMeasure_apply (hA.inter (measurable_fst hC))]
  simp only [smul_eq_mul, preimage_inter, ← mul_add]
  exact mul_left_comm _ _ _

def trivialSign (T : Mixing.System G X) : SignCocycle T where
  val := fun _ _ ↦ 1
  measurable := fun _ ↦ measurable_const
  abs_eq := fun _ _ ↦ abs_one
  cocycle := by simp

/-- An extension on the quotient component lifts to a global cocycle by
using the trivial action on the signs off that component. -/
def liftCellCocycle {hH : T.measure (stabilizerCell T H) ≠ 0}
    (c : SignCocycle (quotientCell T H hH)) : SignCocycle T where
  val := fun g x ↦ if x ∈ stabilizerCell T H then c.val (QuotientGroup.mk g) x else 1
  measurable := fun g ↦ (c.measurable _).ite
    (measurableSet_actionStabilizer T H) measurable_const
  abs_eq := fun g x ↦ by split; exact c.abs_eq _ _; exact abs_one
  cocycle := by
    intro g h x
    have he : T.act h x ∈ stabilizerCell T H ↔ x ∈ stabilizerCell T H := by
      change x ∈ T.act h ⁻¹' stabilizerCell T H ↔ _
      rw [stabilizerCell_invariant]
    by_cases hx : x ∈ stabilizerCell T H
    · simp only [hx,he,ite_true,QuotientGroup.mk_mul,c.cocycle]
      rw [show (quotientCell T H hH).act (QuotientGroup.mk h) x = T.act h x from
        cellAction_mk H h hx]
    · simp [he,hx]

/-- The local choice is required to work for any global cocycle agreeing
with it over the specified stabilizer component. -/
def WorksOnCell (T : Mixing.System G X) (H : Subgroup G) (c : SignCocycle T) : Prop :=
  ∀ d : SignCocycle T, (∀ g x, x ∈ stabilizerCell T H → d.val g x = c.val g x) →
    ∀ A : Set (X × Bool), MeasurableSet A →
      MeasurableSet[d.system.supportSigma (freeUltrafilters G)]
        (A ∩ Prod.fst ⁻¹' stabilizerCell T H)

theorem liftCellCocycle_works {hH : T.measure (stabilizerCell T H) ≠ 0}
    {c : SignCocycle (quotientCell T H hH)}
    (hgen : c.system.IsSupportGenerated (freeUltrafilters (G ⧸ H)))
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G) :
    WorksOnCell T H (liftCellCocycle c) := by
  intro d hd A hA
  have hm : MeasurableSet (stabilizerCell T H) := measurableSet_actionStabilizer _ _
  have hC : MeasurableSet[d.system.supportSigma (freeUltrafilters G)]
      (Prod.fst ⁻¹' stabilizerCell T H) := by
    apply supportSigma_of_fixed (measurable_fst hm) hp
    apply Eventually.of_forall
    intro g
    apply Eventually.of_forall
    intro z
    apply propext
    change T.act g z.1 ∈ stabilizerCell T H ↔ z.1 ∈ stabilizerCell T H
    simp [stabilizerCell,actionStabilizer_invariant]
  refine lift_component_support (V := c.system) (T := d.system) hC (sheetMeasure_scale_restrict hm _)
    (ENNReal.inv_ne_top.mpr hH) (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (fun j : G ⧸ H ↦ j.out) ?_ ?_ hgen hA
  · exact (show Function.LeftInverse QuotientGroup.mk (fun j : G ⧸ H ↦ j.out) from
      QuotientGroup.out_eq').injective
  · intro j z hz
    change z.1 ∈ stabilizerCell T H at hz
    change c.act j z = d.act j.out z
    simp [SignCocycle.act,quotientCell,cellAction,hd j.out z.1 hz,liftCellCocycle,
      hz]

theorem trivialSign_works_infinite (T : Mixing.System G X) (H : Subgroup G) [Infinite H] :
    WorksOnCell T H (trivialSign T) := by
  intro d hd A hA
  have hI : (H : Set G).Infinite := Set.infinite_coe_iff.mp inferInstance
  let _ := frequently_mem_iff_neBot.mp hI.frequently_cofinite
  obtain ⟨p,hp⟩ := exists_ultrafilter_le (cofinite ⊓ 𝓟 (H : Set G))
  have hm : MeasurableSet (stabilizerCell T H) := measurableSet_actionStabilizer _ _
  apply supportSigma_of_fixed (hA.inter (measurable_fst hm)) (p := p) (hp.trans inf_le_left)
  have hmem : ∀ᶠ g in (p : Filter G), g ∈ H := le_principal_iff.mp (hp.trans inf_le_right)
  filter_upwards [hmem] with g hg
  apply Eventually.of_forall
  intro z
  apply propext
  change (d.act g z ∈ A ∧ T.act g z.1 ∈ stabilizerCell T H) ↔
    z ∈ A ∧ z.1 ∈ stabilizerCell T H
  rw [show T.act g z.1 ∈ stabilizerCell T H ↔ z.1 ∈ stabilizerCell T H by
    simp [stabilizerCell,actionStabilizer_invariant]]
  by_cases hx : z.1 ∈ stabilizerCell T H
  · have hfix : T.act g z.1 = z.1 := by
      change g ∈ actionStabilizer T z.1
      rwa [show actionStabilizer T z.1 = H from hx]
    simp [SignCocycle.act,hfix,hd g z.1 hx,trivialSign]
  · simp [hx]

variable [Infinite G] {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    {S : ι → X ≃ᵐ X} {p : Ultrafilter G}

/-- The finite, infinite and null stabilizer cells all admit suitable signs. -/
theorem exists_sign_on_cell (hp : p ∈ freeUltrafilters G)
    (hw : ∀ i, 0 < w i) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hl : FiniteRectangleLimit T p w (fun i ↦ S i)) (H : Subgroup G) :
    ∃ c : SignCocycle T, WorksOnCell T H c := by
  have hm : MeasurableSet (stabilizerCell T H) := measurableSet_actionStabilizer _ _
  by_cases hz : T.measure (stabilizerCell T H) = 0
  · refine ⟨trivialSign T,?_⟩
    intro d _ A hA
    apply d.system.supportSigma_measurableSet_null _ (hA.inter (measurable_fst hm))
    exact measure_mono_null inter_subset_right
      ((d.projection.preserves.measure_preimage hm.nullMeasurableSet).trans hz)
  cases finite_or_infinite H with
  | inr hinf => exact ⟨_,trivialSign_works_infinite T H⟩
  | inl hfin =>
    let _ : Countable (G ⧸ H) := Function.Surjective.countable QuotientGroup.mk_surjective
    let _ := quotient_infinite H
    let V := quotientCell T H hz
    have hs (i : ι) : MeasurePreserving (S i) V.measure V.measure := by
      have hh := (hS i).restrict_preimage hm
      rw [Measure.restrict_congr_set (hl.preserves_components hw hm
        (stabilizerCell_invariant _ _) i)] at hh
      exact hh.smul_measure _
    have hp' : p.map (QuotientGroup.mk : G → G ⧸ H) ∈ freeUltrafilters (G ⧸ H) := by
      change ((p.map QuotientGroup.mk : Ultrafilter (G ⧸ H)) : Filter (G ⧸ H)) ≤ cofinite
      rw [Ultrafilter.coe_map]
      exact (quotient_escapes H).mono_left hp
    obtain ⟨t,ht,ha,hg⟩ := (hl.quotientCell_limit hz).graph_sequence hp' hw hs
    obtain ⟨c,p',hp'',hc⟩ := SignCocycle.exists_sheet_limit (quotientCell_free hz) hg ht ha
    exact ⟨liftCellCocycle c, liftCellCocycle_works (hc.generated hp'' hw hs) hp⟩

end LightMixing
end
end

/-! ## LightMixing.DegreeCountable -/

/-! # Combining countably many stabilizer components -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical

namespace LightMixing

variable {G X : Type*} [CommGroup G] [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
    {T : Mixing.System G X}

/-- Glue measurable cocycles on the stabilizer cells. On the unused cells
the signs are fixed. This gives pointwise action laws even on the null set. -/
def glueCellSigns (I : Set (Subgroup G)) (hI : I.Countable)
    (c : I → SignCocycle T) : SignCocycle T := by
  let u := fun H : Subgroup G ↦ if h : H ∈ I then c ⟨H,h⟩ else trivialSign T
  let d := fun g x ↦ (u (actionStabilizer T x)).val g x
  have he (g : G) (i : I) (x : X) (hx : x ∈ stabilizerCell T i) : d g x = (c i).val g x := by
    change actionStabilizer T x = i.val at hx
    simp only [d,hx,u,dite_eq_left i.property]
  have hm (g : G) : Measurable (d g) := by
    let _ := hI.to_subtype
    have hcell (i : I) : MeasurableSet (stabilizerCell T i) := measurableSet_actionStabilizer _ _
    intro B hB
    have hpre : d g ⁻¹' B =
        (⋃ i : I, stabilizerCell T i ∩ (c i).val g ⁻¹' B) ∪
          ((⋃ i : I, stabilizerCell T i)ᶜ ∩ (fun _ : X ↦ (1 : ℝ)) ⁻¹' B) := by
      ext x
      constructor
      · intro hx
        by_cases h : actionStabilizer T x ∈ I
        · left
          let i : I := ⟨_,h⟩
          have hi : x ∈ stabilizerCell T i := rfl
          exact mem_iUnion.mpr ⟨i,hi,by rw [mem_preimage,← he _ _ _ hi]; exact hx⟩
        · right
          refine ⟨?_,?_⟩
          · intro e
            obtain ⟨i,hi⟩ := mem_iUnion.mp e
            exact h ((show actionStabilizer T x = i.val from hi).symm ▸ i.property)
          · change d g x ∈ B at hx
            simpa [d,u,h,trivialSign] using hx
      · rintro (h|⟨h,h'⟩)
        · obtain ⟨i,hi,hx⟩ := mem_iUnion.mp h
          rw [mem_preimage,he _ _ _ hi]
          exact hx
        · have hi : actionStabilizer T x ∉ I := fun e ↦ h (mem_iUnion.mpr ⟨⟨_,e⟩,rfl⟩)
          simp only [mem_preimage,d,u,dite_eq_right hi,trivialSign]
          exact h'
    rw [hpre]
    exact (MeasurableSet.iUnion fun i ↦ (hcell i).inter ((c i).measurable g hB)).union
      ((MeasurableSet.iUnion hcell).compl.inter (measurable_const hB))
  refine ⟨d,hm,fun g x ↦ (u (actionStabilizer T x)).abs_eq g x,?_⟩
  intro g h x
  simp only [d,actionStabilizer_invariant,SignCocycle.cocycle]

theorem glueCellSigns_generated (I : Set (Subgroup G)) (hI : I.Countable)
    (hc : ∀ᵐ x ∂T.measure, actionStabilizer T x ∈ I)
    (c : I → SignCocycle T) (h : ∀ i : I, WorksOnCell T i.val (c i)) :
    (glueCellSigns I hI c).system.IsSupportGenerated (freeUltrafilters G) := by
  let d := glueCellSigns I hI c
  let _ := hI.to_subtype
  have he (i : I) (g : G) (x : X) (hx : x ∈ stabilizerCell T i) : d.val g x = (c i).val g x := by
    change actionStabilizer T x = i.val at hx
    simp only [d,glueCellSigns,hx,dite_eq_left i.property]
  apply le_antisymm (d.system.supportSigma_le _)
  intro A hA
  have hmeas := MeasurableSet.iUnion fun i : I ↦ h i d (he i) _ hA
  apply d.system.supportSigma_measurableSet_of_ae_eq _ hA hmeas
  rw [eventuallyEqSet_iff]
  filter_upwards [d.projection.preserves.quasiMeasurePreserving.ae hc] with z hz
  constructor
  · intro ha
    exact mem_iUnion.mpr ⟨⟨_,hz⟩,ha,rfl⟩
  · intro h'
    obtain ⟨_,ha,_⟩ := mem_iUnion.mp h'
    exact ha

variable [Infinite G] {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    {S : ι → X ≃ᵐ X} {p : Ultrafilter G}

/-- The two-point extension in Theorem 4.2 for essentially countably many
stabilizers. The projection and its two equal weights are explicit. -/
theorem countable_stabilizer_extension (hp : p ∈ freeUltrafilters G)
    (hw : ∀ i, 0 < w i) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hl : FiniteRectangleLimit T p w (fun i ↦ S i))
    (I : Set (Subgroup G)) (hI : I.Countable)
    (hc : ∀ᵐ x ∂T.measure, actionStabilizer T x ∈ I) :
    ∃ (U : Mixing.System G (X × Bool)) (π : FactorMap U T), π.toFun = Prod.fst ∧
      U.measure = sheetMeasure T.measure ∧ U.IsSupportGenerated (freeUltrafilters G) := by
  choose c h using fun i : I ↦ exists_sign_on_cell hp hw hS hl i
  let d := glueCellSigns I hI c
  exact ⟨d.system,d.projection,rfl,rfl,glueCellSigns_generated I hI hc c h⟩

theorem theorem4_2_double (hp : p ∈ freeUltrafilters G)
    (hw : ∀ i, 0 < w i) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ f, ultrafilterOperator T.koopmanRep p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f)
    (I : Set (Subgroup G)) (hI : I.Countable)
    (hc : ∀ᵐ x ∂T.measure, actionStabilizer T x ∈ I) :
    ∃ (U : Mixing.System G (X × Bool)) (π : FactorMap U T), π.toFun = Prod.fst ∧
      U.measure = sheetMeasure T.measure ∧ U.IsSupportGenerated (freeUltrafilters G) :=
  countable_stabilizer_extension hp hw hS
    (finiteRectangleLimit_of_operator T p w (fun i ↦ S i) hS hlim) I hI hc

/-- Ergodic, countably many subgroups, and finitely generated cases. -/
theorem theorem4_2_cases (hp : p ∈ freeUltrafilters G)
    (hw : ∀ i, 0 < w i) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ f, ultrafilterOperator T.koopmanRep p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f)
    (h : T.IsErgodic ∨ Countable (Subgroup G) ∨ Group.FG G) :
    ∃ (U : Mixing.System G (X × Bool)) (π : FactorMap U T), π.toFun = Prod.fst ∧
      U.measure = sheetMeasure T.measure ∧ U.IsSupportGenerated (freeUltrafilters G) := by
  rcases h with he|hc|hf
  · obtain ⟨H,hH⟩ := ae_constant_stabilizer he
    exact theorem4_2_double hp hw hS hlim {H} (countable_singleton _) hH
  · exact theorem4_2_double hp hw hS hlim univ (to_countable _) (Eventually.of_forall fun _ ↦ trivial)
  · let _ := countable_subgroups_fg (G := G)
    exact theorem4_2_double hp hw hS hlim univ (to_countable _) (Eventually.of_forall fun _ ↦ trivial)

end LightMixing
end
end

/-! ## LightMixing.DegreeObstruction -/

/-! # An invariant range obstructs support generation -/

section

open MeasureTheory MeasurableSpace Filter Set Mixing

namespace LightMixing

variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
    {T : Mixing.System G X} {U : Mixing.System G Y}

@[instance_reducible] private def invariantModuloNull (μ : Measure X) (R : X → X) :
    MeasurableSpace X where
  MeasurableSet' A := ∀ᵐ x ∂μ, R x ∈ A ↔ x ∈ A
  measurableSet_empty := Eventually.of_forall fun _ ↦ by simp
  measurableSet_compl A h := by
    filter_upwards [h] with x hx
    exact not_congr hx
  measurableSet_iUnion A h := by
    filter_upwards [ae_all_iff.mpr h] with x hx
    simp only [mem_iUnion, hx]

/-- If every event limit is fixed by a measure-preserving transformation, then
every event of the support factor is fixed modulo null sets. -/
theorem supportSigma_fixed_by (P : Set (Ultrafilter G)) (R : X → X)
    (hR : MeasurePreserving R T.measure T.measure)
    (hlim : ∀ p ∈ P, ∀ A : Set X, ∀ hA : MeasurableSet A,
      T.eventLimit p hA ∘ R =ᵐ[T.measure] T.eventLimit p hA)
    (A : Set X) (hA : MeasurableSet[T.supportSigma P] A) :
    ∀ᵐ x ∂T.measure, R x ∈ A ↔ x ∈ A := by
  suffices h : T.supportSigma P ≤ invariantModuloNull T.measure R from h A hA
  apply MeasurableSpace.generateFrom_le
  rintro B (⟨_,hB⟩ | ⟨p,hp,C,hC,rfl⟩)
  · have hb := measure_eq_zero_iff_ae_notMem.mp hB
    filter_upwards [hb, hR.quasiMeasurePreserving.ae hb] with x hx hr
    exact iff_of_false hr hx
  · filter_upwards [hlim p hp C hC] with x hx
    exact iff_of_eq (congrArg (fun v : ℝ ↦ 0 < v) hx)

/-- A pointwise nontrivial symmetry of all limit ranges rules out support
generation on a countably separated model. -/
theorem not_support_generated_of_fixed_range [CountablySeparated X]
    (P : Set (Ultrafilter G)) (R : X → X) (hR : MeasurePreserving R T.measure T.measure)
    (hne : ¬ R =ᵐ[T.measure] id)
    (hlim : ∀ p ∈ P, ∀ A : Set X, ∀ hA : MeasurableSet A,
      T.eventLimit p hA ∘ R =ᵐ[T.measure] T.eventLimit p hA) :
    ¬ T.IsSupportGenerated P := by
  intro hs
  obtain ⟨f,hf,hi⟩ := measurable_injection_nat_bool_of_countablySeparated X
  have h (n : ℕ) : ∀ᵐ x ∂T.measure, f (R x) n = f x n := by
    have hm : MeasurableSet[T.supportSigma P] {x | f x n = true} := by
      rw [show T.supportSigma P = _ from hs]
      exact ((measurable_pi_apply n).comp hf) (measurableSet_singleton true)
    filter_upwards [supportSigma_fixed_by P R hR hlim _ hm] with x hx
    change f (R x) n = true ↔ f x n = true at hx
    simpa using hx
  apply hne
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact hi (funext hx)

/-- It suffices that the symmetry act nontrivially on any factor downstairs. -/
theorem not_support_generated_of_factor_symmetry [CountablySeparated X] [MeasurableEq Y]
    (F : FactorMap T U) (a : G)
    (hne : ¬ U.act a =ᵐ[U.measure] id)
    (hlim : ∀ p ∈ freeUltrafilters G, ∀ A : Set X, ∀ hA : MeasurableSet A,
      T.eventLimit p hA ∘ T.act a =ᵐ[T.measure] T.eventLimit p hA) :
    ¬ T.IsSupportGenerated (freeUltrafilters G) := by
  apply not_support_generated_of_fixed_range _ _ (T.preserves a) _ hlim
  intro hfix
  apply hne
  rw [← F.preserves.map_eq]
  apply (ae_map_iff F.preserves.measurable.aemeasurable
    (measurableSet_eq_fun (U.preserves a).measurable measurable_id)).mpr
  filter_upwards [hfix] with x hx
  change U.act a (F.toFun x) = F.toFun x
  rw [show U.act a (F.toFun x) = F.toFun (T.act a x) from
    (congrFun (F.equivariant a) x).symm, hx]
  rfl

end LightMixing
end

/-! ## LightMixing.DegreeOrbit -/

/-! # Piecewise translation by a countable group -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing

variable {G X : Type*} [Group G] [Countable G] [MeasurableSpace X]

/-- An injective measurable map which translates each point along its orbit
preserves the probability. -/
theorem measurePreserving_orbit_injection (T : Mixing.System G X) {a : X → G}
    (ha : ∀ g, MeasurableSet (a ⁻¹' {g}))
    (hi : Function.Injective (fun x ↦ T.act (a x) x)) :
    MeasurePreserving (fun x ↦ T.act (a x) x) T.measure T.measure := by
  let f := fun x ↦ T.act (a x) x
  let D := fun (A : Set X) (g : G) ↦ a ⁻¹' {g} ∩ T.act g ⁻¹' A
  have hd {A : Set X} (hA : MeasurableSet A) (g : G) : MeasurableSet (D A g) :=
    (ha g).inter ((T.preserves g).measurable hA)
  have he (A : Set X) : f ⁻¹' A = ⋃ g, D A g := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨a x,rfl,hx⟩
    · intro hx
      obtain ⟨g,h,hx⟩ := mem_iUnion.mp hx
      change a x = g at h
      simpa [f,h] using hx
  have hf : Measurable f := by
    intro A hA
    rw [he]
    exact MeasurableSet.iUnion (hd hA)
  have hact (g : G) (x : X) : T.act g (T.act g⁻¹ x) = x := by
    change (T.act g ∘ T.act g⁻¹) x = x
    rw [← T.act_mul,mul_inv_cancel,T.act_one]
    rfl
  refine ⟨hf,?_⟩
  apply Measure.eq_of_le_of_measure_univ_eq
  · apply Measure.le_iff.mpr
    intro A hA
    change T.measure.map f A ≤ T.measure A
    rw [Measure.map_apply hf hA,he]
    let E := fun g : G ↦ T.act g⁻¹ ⁻¹' D A g
    have hm (g : G) : MeasurableSet (E g) := (T.preserves _).measurable (hd hA g)
    have hdis : Pairwise (fun g i ↦ Disjoint (E g) (E i)) := by
      intro g i hne
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hg : a (T.act g⁻¹ x) = g := hx.1
      have hi' : a (T.act i⁻¹ x) = i := hy.1
      have heq : T.act g⁻¹ x = T.act i⁻¹ x := hi (by simp only [hg,hi',hact])
      exact hne (hg.symm.trans ((congrArg a heq).trans hi'))
    apply (measure_iUnion_le _).trans
    have hμ (g : G) : T.measure (D A g) = T.measure (E g) :=
      ((T.preserves g⁻¹).measure_preimage (hd hA g).nullMeasurableSet).symm
    simp_rw [hμ]
    rw [← measure_iUnion hdis hm]
    apply measure_mono
    intro x hx
    obtain ⟨g,h⟩ := mem_iUnion.mp hx
    simpa only [hact] using (show T.act g (T.act g⁻¹ x) ∈ A from h.2)
  · exact Measure.map_apply_of_aemeasurable hf.aemeasurable MeasurableSet.univ |>.trans
      (by rw [preimage_univ])

end LightMixing
end
end

/-! ## LightMixing.DegreeRadix -/

/-! # A mixed radix odometer for sharpness

To cover all degrees simultaneously, the digit at level n+1 is a uniformly
random function from the preceding digit alphabet to the cyclic fibre. The
values at two different preceding digits are then independent, even when
the fibre order is composite.
-/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Radix

variable (r : ℕ) [Fact (1 < r)]

def base (r : ℕ) : ℕ → ℕ
  | 0 => r
  | n+1 => r ^ base r n

theorem one_lt_base (n : ℕ) : 1 < base r n := by
  have h : 1 < r := Fact.out
  induction n with
  | zero => exact h
  | succ n ih => exact one_lt_pow₀ h (by omega : base r n ≠ 0)

instance (n : ℕ) : NeZero (base r n) := ⟨(zero_lt_one.trans (one_lt_base r n)).ne'⟩

def size (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => size r n * base r n

theorem size_pos (n : ℕ) : 0 < size r n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (zero_lt_one.trans (one_lt_base r n))

instance (n : ℕ) : NeZero (size r n) := ⟨(size_pos r n).ne'⟩

theorem size_strict : StrictMono (size r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [size]
  exact lt_mul_of_one_lt_right (size_pos _ _) (one_lt_base _ _)

omit [Fact (1 < r)] in
theorem size_dvd {m n : ℕ} (h : m ≤ n) : size r m ∣ size r n := by
  induction h with
  | refl => exact dvd_refl _
  | step h ih => rw [size]; exact dvd_mul_of_dvd_left ih _

abbrev Columns (r : ℕ) := (n : ℕ) → ZMod (size r n)

def raw (r : ℕ) : ℤ →+ Columns r where
  toFun m n := m
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

def group (r : ℕ) : AddSubgroup (Columns r) :=
  (raw r).range.topologicalClosure

abbrev K (r : ℕ) := ↥(group r)

instance : CompactSpace (K r) :=
  isCompact_iff_compactSpace.mp (AddSubgroup.isClosed_topologicalClosure (raw r).range).isCompact

def embed (r : ℕ) : ℤ →+ K r :=
  (raw r).codRestrict (group r) fun z ↦ (raw r).range.le_topologicalClosure ⟨z,rfl⟩

def res {r : ℕ} (x : K r) (n : ℕ) : ℕ := (x.val n).val

variable {r}

theorem res_lt (x : K r) (n : ℕ) : res x n < size r n := ZMod.val_lt _

theorem res_mod (x : K r) {m n : ℕ} (h : m ≤ n) : res x n % size r m = res x m := by
  let A := {z : Columns r | (z n).val % size r m = (z m).val}
  have hc : IsClosed A := by
    apply isClosed_eq
    · exact (continuous_of_discreteTopology (f := fun v : ZMod (size r n) ↦ v.val % size r m)).comp
        (continuous_apply n)
    · exact (continuous_of_discreteTopology (f := fun v : ZMod (size r m) ↦ v.val)).comp
        (continuous_apply m)
  have hi : ((raw r).range : Set (Columns r)) ⊆ A := by
    rintro z ⟨a,rfl⟩
    change (a : ZMod (size r n)).val % size r m = (a : ZMod (size r m)).val
    apply (Int.natCast_inj).mp
    rw [Int.natCast_emod,ZMod.val_intCast,ZMod.val_intCast,
      Int.emod_emod_of_dvd _ (Int.ofNat_dvd.mpr (size_dvd r h))]
  exact closure_minimal hi hc x.property

theorem res_shift (x : K r) (a : ℤ) (n : ℕ) :
    (res (embed r a + x) n : ℤ) = (a + res x n) % size r n := by
  rw [← ZMod.val_intCast]
  change (((a : ZMod (size r n)) + x.val n).val : ℤ) = _
  simp [res]

theorem res_cont (r : ℕ) (n : ℕ) : Continuous (fun x : K r ↦ res x n) :=
  (continuous_of_discreteTopology (f := fun v : ZMod (size r n) ↦ v.val)).comp
    ((continuous_apply n).comp continuous_subtype_val)

theorem res_meas (r : ℕ) [Fact (1 < r)] (n : ℕ) : Measurable (fun x : K r ↦ res x n) :=
  (measurable_of_countable (fun v : ZMod (size r n) ↦ v.val)).comp
    ((measurable_pi_apply n).comp measurable_subtype_coe)

theorem res_ext {x y : K r} (h : ∀ n, res x n = res y n) : x = y :=
  Subtype.ext (funext fun n ↦ ZMod.val_injective _ (h n))

theorem embed_injective (r : ℕ) [Fact (1 < r)] : Function.Injective (embed r) := by
  intro a b h
  obtain ⟨n,hn⟩ := ((size_strict r).tendsto_atTop.eventually (eventually_gt_atTop (b-a).natAbs)).exists
  have he : (a : ZMod (size r n)) = (b : ZMod (size r n)) := congrArg (fun z ↦ z.val n) h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hd'
  by_contra hab
  exact (not_le.mpr hn) (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))) hd')

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreeCarry -/

/-! # Carry termination for the mixed radix odometer -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Radix

variable {r : ℕ} [Fact (1 < r)] {x y : K r} {m n : ℕ} {a : ℤ}

theorem res_mono (x : K r) (h : m ≤ n) : res x m ≤ res x n := by
  rw [← res_mod x h]
  exact Nat.mod_le _ _

theorem res_pred (h : m ≤ n) (he : res x n = res y n) : res x m = res y m := by
  rw [← res_mod x h,← res_mod y h,he]

theorem shift_res_pred (a : ℤ) (he : res x n = res y n) :
    res (embed r a + x) n = res (embed r a + y) n := by
  apply Int.natCast_inj.mp
  rw [res_shift,res_shift,he]

def digit (x : K r) (n : ℕ) : Fin (base r n) :=
  ⟨res x (n+1) / size r n, by
    rw [Nat.div_lt_iff_lt_mul (size_pos _ _),mul_comm]
    exact res_lt x (n+1)⟩

theorem digit_eq (x : K r) (n : ℕ) :
    res x (n+1) = res x n + size r n * (digit x n).val := by
  rw [← res_mod x (Nat.le_succ n)]
  exact (Nat.mod_add_div _ _).symm

theorem digit_pred (h : m < n) (he : res x n = res y n) : digit x m = digit y m := by
  apply Fin.ext
  exact congrArg (fun z ↦ z / size r m) (res_pred h he)

/-- No carry leaves the first n digits when adding a. -/
def Stops (a : ℤ) (x : K r) (n : ℕ) : Prop :=
  (res (embed r a + x) n : ℤ) = a + res x n

theorem stops_iff : Stops a x n ↔ 0 ≤ a + res x n ∧ a + res x n < size r n := by
  constructor
  · intro h
    rw [← show (res (embed r a + x) n : ℤ) = _ from h]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (res_lt _ _)⟩
  · rintro ⟨h₁,h₂⟩
    exact (res_shift x a n).trans (Int.emod_eq_of_lt h₁ h₂)

theorem Stops.step (h : Stops a x n) : Stops a x (n+1) := by
  rw [stops_iff] at h ⊢
  have hl := digit_eq x n
  have hd := (digit x n).isLt
  have hp := Nat.mul_le_mul_left (size r n) (show (digit x n).val + 1 ≤ base r n from hd)
  rw [Nat.mul_add,Nat.mul_one,← show size r (n+1) = size r n * base r n from rfl] at hp
  omega

theorem Stops.mono (h : Stops a x m) (hle : m ≤ n) : Stops a x n := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.step

theorem Stops.digit (h : Stops a x n) : digit (embed r a + x) n = digit x n := by
  have h' := h.step
  unfold Stops at h h'
  rw [digit_eq,digit_eq x] at h'
  apply Fin.ext
  apply Nat.eq_of_mul_eq_mul_left (size_pos r n)
  omega

theorem digit_changes (h : Stops a x (n+1)) (h' : ¬ Stops a x n) :
    digit (embed r a + x) n ≠ digit x n := by
  intro he
  unfold Stops at h h'
  rw [digit_eq,digit_eq x,he] at h
  omega

omit [Fact (1 < r)] in
theorem res_embed (a : ℤ) (n : ℕ) [NeZero (size r n)] :
    (res (embed r a) n : ℤ) = a % size r n := ZMod.val_intCast a

theorem stops_eventually (hx : x ∉ range (embed r)) (a : ℤ) :
    ∀ᶠ n in atTop, Stops a x n := by
  have h (b : ℤ) : ∀ᶠ n in atTop, res (embed r b) n ≠ res x n := by
    have hne : ¬ ∀ m, res (embed r b) m = res x m := fun h ↦ hx ⟨b,res_ext h⟩
    obtain ⟨m,hm⟩ := not_forall.mp hne
    filter_upwards [eventually_ge_atTop m] with n hn he
    exact hm (res_pred hn he)
  filter_upwards [(finite_Icc (-|a|) |a|).eventually_all.mpr (fun b _ ↦ h b)] with n hn
  have hb : (res x n : ℤ) < size r n := Int.ofNat_lt.mpr (res_lt _ _)
  have hl := Int.natCast_nonneg (res x n)
  have hneg := neg_le_abs a
  have hpos := le_abs_self a
  rw [stops_iff]
  constructor
  · by_contra hy
    apply hn (res x n) (mem_Icc.mpr (by omega))
    apply Int.natCast_inj.mp
    rw [res_embed,Int.emod_eq_of_lt hl hb]
  · by_contra hy
    apply hn ((res x n : ℤ) - size r n) (mem_Icc.mpr (by omega))
    apply Int.natCast_inj.mp
    rw [res_embed,Int.sub_emod_right,Int.emod_eq_of_lt hl hb]

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreePhase -/

/-! # The odometer probability and finite adjacent digit sums -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Radix

variable {r : ℕ} [Fact (1 < r)] {x y : K r} {m n : ℕ} {a : ℤ}

instance : SecondCountableTopology (K r) := by
  let _ (n : ℕ) : SecondCountableTopology (ZMod (size r n)) :=
    DiscreteTopology.secondCountableTopology_of_countable
  let _ : SecondCountableTopology (Columns r) := inferInstance
  exact TopologicalSpace.Subtype.secondCountableTopology (group r : Set (Columns r))

instance : StandardBorelSpace (K r) :=
  (AddSubgroup.isClosed_topologicalClosure (raw r).range).measurableSet.standardBorel

instance : Infinite (K r) := Infinite.of_injective _ (embed_injective r)

variable (r)

def law : Measure (K r) := addHaarMeasure (wholeCompact (K r))

instance : IsProbabilityMeasure (law r) := ⟨addHaarMeasure_self (K₀ := wholeCompact (K r))⟩

instance : (law r).IsAddHaarMeasure := by unfold law; infer_instance

instance : NullSingletonClass (law r) := by
  constructor
  intro x
  by_contra h
  have hi := (Set.infinite_univ (α := K r)).meas_eq_top
    (μ := law r) ⟨_,h,fun y _ ↦ ((addHaar_singleton (law r) y).trans (addHaar_singleton (law r) x).symm).ge⟩
  exact measure_ne_top _ _ hi

def table (n : ℕ) : Fin (base r (n+1)) ≃ (Fin (base r n) → ZMod r) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ZMod.card,base])

variable {r}

theorem ae_regular : ∀ᵐ x ∂law r, x ∉ range (embed r) :=
  measure_eq_zero_iff_ae_notMem.mp ((countable_range _).measure_zero _)

omit [Fact (1 < r)] in
theorem regular_shift (a : ℤ) (x : K r) :
    embed r a + x ∈ range (embed r) ↔ x ∈ range (embed r) := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b-a,by rw [map_sub,hb,add_sub_cancel_left]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨a+b,map_add _ _ _⟩

def term (x : K r) (n : ℕ) : ZMod r := table r n (digit x (n+1)) (digit x n)

def phase (x : K r) (n : ℕ) : ZMod r := ∑ i ∈ Finset.range n, term x i

theorem phase_step (x : K r) (n : ℕ) : phase x (n+1) = phase x n + term x n :=
  Finset.sum_range_succ _ _

theorem phase_local (h : res x (n+1) = res y (n+1)) : phase x n = phase y n := by
  apply Finset.sum_congr rfl
  intro i hi
  have hl := Finset.mem_range.mp hi
  unfold term
  rw [digit_pred (by omega : i+1 < n+1) h,digit_pred (by omega : i < n+1) h]

theorem stops_phase (h : Stops a x n) (hle : n ≤ m) :
    phase (embed r a + x) m - phase x m = phase (embed r a + x) n - phase x n := by
  induction hle with
  | refl => rfl
  | @step k hk ih =>
    rw [phase_step,phase_step,term,term,(h.mono hk).digit,(h.mono hk).step.digit,
      add_sub_add_right_eq_sub,ih]

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreeJump -/

/-! # The integer skew product cocycle and its cylinder formula -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Radix

variable {r : ℕ} [Fact (1 < r)] {x y : K r} {m n : ℕ} {a : ℤ}

/-- The exceptional orbit of the ordinary integers is given the zero cocycle. -/
def jump (a : ℤ) (x : K r) : ZMod r :=
  if hx : x ∈ range (embed r) then 0 else
  let n := Nat.find (stops_eventually hx a).exists
  phase (embed r a + x) n - phase x n

theorem jump_at (hx : x ∉ range (embed r)) (h : Stops a x n) :
    jump a x = phase (embed r a + x) n - phase x n := by
  unfold jump
  rw [dite_eq_right hx]
  exact (stops_phase (Nat.find_spec (stops_eventually hx a).exists)
    (Nat.find_min' (stops_eventually hx a).exists h)).symm

theorem jump_add (a b : ℤ) (x : K r) :
    jump (a+b) x = jump a (embed r b + x) + jump b x := by
  by_cases hx : x ∈ range (embed r)
  · simp [jump,hx,(regular_shift b x).mpr hx]
  have hy := mt (regular_shift b x).mp hx
  obtain ⟨n,ha,hb,h⟩ := ((stops_eventually hy a).and
    ((stops_eventually hx b).and (stops_eventually hx (a+b)))).exists
  rw [jump_at hx h,jump_at hy ha,jump_at hx hb,map_add,add_assoc]
  abel

theorem jump_zero (x : K r) : jump 0 x = 0 := by
  simpa [eq_comm] using jump_add 0 0 x

theorem digit_meas (n : ℕ) : Measurable (fun x : K r ↦ digit x n) := by
  let f := fun v : ℕ ↦ if h : v / size r n < base r n then
    (⟨_,h⟩ : Fin (base r n)) else ⟨0,NeZero.pos _⟩
  have he : (fun x : K r ↦ digit x n) = f ∘ (fun x : K r ↦ res x (n+1)) := by
    funext x
    simp only [Function.comp_apply,f,dite_eq_left (show res x (n+1) / size r n < base r n from
      (digit x n).isLt)]
    rfl
  rw [he]
  exact (measurable_of_countable _).comp (res_meas _ _)

theorem phase_meas (n : ℕ) : Measurable (fun x : K r ↦ phase x n) := by
  unfold phase
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_of_countable
    (fun z : Fin (base r (i+1)) × Fin (base r i) ↦ table r i z.1 z.2)).comp
      ((digit_meas _).prodMk (digit_meas _))

theorem stops_meas (a : ℤ) (n : ℕ) : MeasurableSet {x : K r | Stops a x n} := by
  have h : Measurable (fun x : K r ↦ embed r a + x) := measurable_const.add measurable_id
  have hc := measurable_of_countable (fun n : ℕ ↦ (n : ℤ))
  exact measurableSet_eq_fun (hc.comp ((res_meas r n).comp h))
    (measurable_const.add (hc.comp (res_meas _ _)))

theorem jump_meas (a : ℤ) : Measurable (jump (r := r) a) := by
  have hreg : MeasurableSet (range (embed r)) := (countable_range _).measurableSet
  have h : Measurable (fun x : K r ↦ embed r a + x) := measurable_const.add measurable_id
  intro C hC
  have he : jump a ⁻¹' C =
      (range (embed r) ∩ (fun _ : K r ↦ (0 : ZMod r)) ⁻¹' C) ∪
      ((range (embed r))ᶜ ∩ ⋃ n, {x | Stops a x n} ∩
        (fun x ↦ phase (embed r a + x) n - phase x n) ⁻¹' C) := by
    ext x
    by_cases hx : x ∈ range (embed r)
    · simp [hx,jump]
    simp only [mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion,mem_ofPred_eq,mem_preimage,
      hx,false_and,false_or,not_false_eq_true,true_and]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := (stops_eventually hx a).exists
      exact ⟨n,hn,by rwa [← jump_at hx hn]⟩
    · rintro ⟨n,hn,h⟩
      rwa [jump_at hx hn]
  rw [he]
  exact (hreg.inter (measurable_const hC)).union (hreg.compl.inter
    (MeasurableSet.iUnion fun n ↦ (stops_meas _ _).inter
      ((((phase_meas n).comp h).sub (phase_meas n)) hC)))

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreePatch -/

/-! # Editing the digit immediately beyond the last changed digit -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Radix

variable {r : ℕ} [Fact (1 < r)] {x y : K r} {m n : ℕ} {a : ℤ}

def edit (x : K r) (n : ℕ) (d : Fin (base r n)) : ℤ :=
  (size r n : ℤ) * ((d.val : ℤ) - (digit x n).val)

theorem edit_spec (x : K r) (n : ℕ) (d : Fin (base r n)) :
    res (embed r (edit x n d) + x) n = res x n ∧
    digit (embed r (edit x n d) + x) n = d := by
  have e : edit x n d + (res x (n+1) : ℤ) = ((res x n + size r n * d.val : ℕ) : ℤ) := by
    rw [digit_eq,edit]
    push_cast
    ring
  have hl : res x n + size r n * d.val < size r (n+1) := by
    have hd := Nat.mul_le_mul_left (size r n) d.isLt
    rw [Nat.mul_succ] at hd
    rw [size]
    have := res_lt x n
    omega
  have hr : res (embed r (edit x n d) + x) (n+1) = res x n + size r n * d.val := by
    apply Int.natCast_inj.mp
    rw [res_shift,e,Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hl)]
  have H := (Nat.div_mod_unique (size_pos r n)).mpr ⟨hr.symm,res_lt x n⟩
  rw [res_mod _ (Nat.le_succ n)] at H
  exact ⟨H.2,Fin.ext H.1⟩

def newDigit (a : ℤ) (c : ZMod r) (x : K r) (n : ℕ) : Fin (base r (n+1)) :=
  (table r n).symm (fun i ↦ table r n (digit x (n+1)) i +
    if i = digit (embed r a + x) n then c else 0)

def patch (a : ℤ) (c : ZMod r) (n : ℕ) (x : K r) : ℤ :=
  edit x (n+1) (newDigit a c x n)

theorem patch_spec (a : ℤ) (c : ZMod r) (n : ℕ) (x : K r) :
    res (embed r (patch a c n x) + x) (n+1) = res x (n+1) ∧
    digit (embed r (patch a c n x) + x) (n+1) = newDigit a c x n :=
  edit_spec _ _ _

theorem patch_reverse {c : ZMod r} (hy : y = embed r (patch a c n x) + x) :
    patch a (-c) n y = -patch a c n x := by
  obtain ⟨hr,hd⟩ := patch_spec a c n x
  rw [← hy] at hr hd
  have he : newDigit a (-c) y n = digit x (n+1) := by
    apply (table r n).injective
    funext i
    rw [newDigit,Equiv.apply_symm_apply,hd,newDigit,Equiv.apply_symm_apply,
      digit_pred (Nat.lt_succ_self n) (shift_res_pred a hr)]
    split <;> simp
  rw [patch,he,edit,hd,patch,edit]
  ring

theorem patch_jump {c : ZMod r} (hy : y = embed r (patch a c n x) + x)
    (hx : x ∉ range (embed r)) (hn : Stops a x (n+1)) (hn' : ¬ Stops a x n) :
    jump a y = jump a x + c := by
  obtain ⟨hr,hd⟩ := patch_spec a c n x
  rw [← hy] at hr hd
  have hy' : y ∉ range (embed r) := by rw [hy,regular_shift]; exact hx
  have hs : Stops a y (n+1) := by rwa [stops_iff,hr,← stops_iff]
  have hpres := digit_pred (Nat.lt_succ_self n) hr
  have hpres' := digit_pred (Nat.lt_succ_self n) (shift_res_pred a hr)
  have hchg := digit_changes hn hn'
  have h₁ : term y n = term x n := by
    rw [term,term,hpres,hd,newDigit,Equiv.apply_symm_apply,ite_eq_right (Ne.symm hchg),add_zero]
  have h₂ : term (embed r a + y) n = term (embed r a + x) n + c := by
    rw [term,term,hs.digit,hn.digit,hpres',hd,newDigit,Equiv.apply_symm_apply,ite_eq_left rfl]
  rw [jump_at hx hn,jump_at hy' hs,phase_step,phase_step,phase_step,phase_step,
    phase_local hr,phase_local (shift_res_pred a hr),h₁,h₂]
  abel

set_option maxHeartbeats 900000 in
theorem patch_meas (a : ℤ) (c : ZMod r) (n : ℕ) : Measurable (patch a c n) := by
  let P := fun z : Fin (base r (n+1)) × Fin (base r n) ↦
    (size r (n+1) : ℤ) * ((((table r n).symm (fun i ↦ table r n z.1 i +
      if i = z.2 then c else 0)).val : ℤ) - z.1.val)
  have h : Measurable (fun x : K r ↦ embed r a + x) := measurable_const.add measurable_id
  have he : patch a c n = P ∘ (fun x : K r ↦ (digit x (n+1), digit (embed r a + x) n)) := rfl
  rw [he]
  exact (measurable_of_countable P).comp ((digit_meas (n+1)).prodMk ((digit_meas n).comp h))

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreeRefresh -/

/-! # Uniformity of the endpoint colour for every sufficiently large shift -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Radix

variable {r : ℕ} [Fact (1 < r)] {x y : K r} {m n : ℕ} {a : ℤ}

def Last (a : ℤ) (x : K r) (n : ℕ) : Prop := Stops a x (n+1) ∧ ¬ Stops a x n

theorem Last.unique (h : Last a x n) (h' : Last a x m) : n = m := by
  rcases lt_trichotomy n m with hl|he|hg
  · exact False.elim (h'.2 (h.1.mono hl))
  · exact he
  · exact False.elim (h.2 (h'.1.mono hg))

theorem Last.transfer (h : Last a x n) (he : res y (n+1) = res x (n+1)) :
    Last a y n := by
  simpa only [Last,stops_iff,he,res_pred (Nat.le_succ n) he] using h

theorem last_large (hx : x ∉ range (embed r)) (ha : size r m ≤ a.natAbs) :
    ∃ n, Last a x n ∧ m ≤ n := by
  have hs : ¬ Stops a x m := by
    rw [stops_iff]
    have := res_lt x m
    omega
  let H := (stops_eventually hx a).exists
  have hi : m < Nat.find H := by
    by_contra! ht
    exact hs ((Nat.find_spec H).mono ht)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find H ≠ 0)
  refine ⟨k,⟨?_,Nat.find_min H (by omega)⟩,by omega⟩
  change Stops a x k.succ
  rw [← hk]
  exact Nat.find_spec H

def update (a : ℤ) (c : ZMod r) (x : K r) : ℤ :=
  if h : ∃ n, Last a x n then patch a c h.choose x else 0

theorem Last.update_eq (h : Last a x n) (c : ZMod r) :
    update a c x = patch a c n x := by
  have h' : ∃ m, Last a x m := ⟨_,h⟩
  rw [update,dite_eq_left h',(h'.choose_spec.unique h)]

theorem update_meas (a : ℤ) (c : ZMod r) : Measurable (update a c) := by
  have hl (n : ℕ) : MeasurableSet {x : K r | Last a x n} :=
    (stops_meas _ _).inter (stops_meas _ _).compl
  intro B hB
  have he : update a c ⁻¹' B =
      ((⋃ n, {x | Last a x n})ᶜ ∩ (fun _ ↦ (0 : ℤ)) ⁻¹' B) ∪
        (⋃ n, {x | Last a x n} ∩ patch a c n ⁻¹' B) := by
    ext x
    simp only [mem_inter_iff,mem_union,mem_compl_iff,mem_iUnion,mem_ofPred_eq,mem_preimage]
    by_cases h : ∃ n, Last a x n
    · obtain ⟨n,hn⟩ := h
      constructor
      · intro hx
        exact Or.inr ⟨n,hn,by rwa [← hn.update_eq]⟩
      · rintro (⟨h,_⟩|⟨m,hm,h⟩)
        · exact (h ⟨_,hn⟩).elim
        · rwa [hm.update_eq]
    · simp [update,not_exists.mp h]
  rw [he]
  exact ((MeasurableSet.iUnion hl).compl.inter (measurable_const hB)).union
    (MeasurableSet.iUnion fun n ↦ (hl n).inter (patch_meas _ _ _ hB))

def refresh (a : ℤ) (c : ZMod r) (x : K r) : K r := embed r (update a c x) + x

theorem refresh_reverse (a : ℤ) (c : ZMod r) : Function.LeftInverse (refresh a (-c)) (refresh a c) := by
  intro x
  by_cases h : ∃ n, Last a x n
  · obtain ⟨n,hn⟩ := h
    let y := embed r (patch a c n x) + x
    have hy : Last a y n := hn.transfer (patch_spec a c n x).1
    rw [show refresh a c x = y by rw [refresh,hn.update_eq],refresh,hy.update_eq,
      patch_reverse (show y = _ from rfl),map_neg]
    unfold y
    abel
  · simp [refresh,update,h]

def odometer (r : ℕ) [Fact (1 < r)] : Mixing.System (Multiplicative ℤ) (K r) where
  measure := law r
  probability := inferInstance
  act g x := embed r g.toAdd + x
  act_one := by funext x; simp
  act_mul := by intro g k; funext x; simp [add_assoc]
  preserves g := measurePreserving_add_left _ _

theorem refresh_preserves (a : ℤ) (c : ZMod r) :
    MeasurePreserving (refresh a c) (law r) (law r) :=
  let _ : Countable (Multiplicative ℤ) := Multiplicative.ofAdd.surjective.countable
  measurePreserving_orbit_injection (odometer r)
    (a := fun x ↦ Multiplicative.ofAdd (update a c x))
    (fun g ↦ update_meas a c (measurableSet_singleton g.toAdd)) (refresh_reverse a c).injective

theorem refresh_spec (hx : x ∉ range (embed r)) (ha : size r m ≤ a.natAbs) (c : ZMod r) :
    res (refresh a c x) m = res x m ∧ jump a (refresh a c x) = jump a x + c := by
  obtain ⟨n,h,hm⟩ := last_large hx ha
  rw [refresh,h.update_eq]
  exact ⟨res_pred (Nat.le_succ_of_le hm) (patch_spec _ _ _ _).1,
    patch_jump rfl hx h.1 h.2⟩

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreeSkew -/

/-! # The skew product and its invariant probability -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Radix

abbrev Z := Multiplicative ℤ

abbrev Space (r : ℕ) := K r × ZMod r

variable (r : ℕ) [Fact (1 < r)]

def colours : Measure (ZMod r) := addHaarMeasure (wholeCompact (ZMod r))

instance : IsProbabilityMeasure (colours r) := ⟨addHaarMeasure_self (K₀ := wholeCompact (ZMod r))⟩

instance : (colours r).IsAddHaarMeasure := by unfold colours; infer_instance

def mass : Measure (Space r) := (law r).prod (colours r)

instance : IsProbabilityMeasure (mass r) := by unfold mass; infer_instance

variable {r}

def skew (a : ℤ) (z : Space r) : Space r :=
  (embed r a + z.1, jump a z.1 + z.2)

theorem skew_preserves (a : ℤ) : MeasurePreserving (skew a) (mass r) (mass r) := by
  have h : Measurable (skew (r := r) a) :=
    (measurable_const.add measurable_fst).prodMk (((jump_meas a).comp measurable_fst).add measurable_snd)
  refine ⟨h,?_⟩
  apply Measure.ext_prod
  intro A B hA hB
  let P := fun x : K r ↦ embed r a + x
  have hp : MeasurePreserving P (law r) (law r) := measurePreserving_add_left _ _
  rw [Measure.map_apply h (hA.prod hB)]
  calc
    _ = mass r ((P ⁻¹' A) ×ˢ B) := by
      rw [mass,Measure.prod_apply (h (hA.prod hB)),Measure.prod_apply ((hp.measurable hA).prod hB)]
      apply lintegral_congr_ae
      apply Eventually.of_forall
      intro x
      change colours r (Prod.mk x ⁻¹' skew a ⁻¹' (A ×ˢ B)) = _
      by_cases hx : embed r a + x ∈ A
      · have he : Prod.mk x ⁻¹' skew a ⁻¹' (A ×ˢ B) = (jump a x + ·) ⁻¹' B := by
          ext; simp [skew,hx]
        rw [he,(measurePreserving_add_left (colours r) _).measure_preimage hB.nullMeasurableSet]
        simp [Set.preimage,P,hx]
      · simp [Set.preimage,skew,P,hx]
    _ = _ := by
      rw [mass,Measure.prod_prod,Measure.prod_prod,hp.measure_preimage hA.nullMeasurableSet]

def system (r : ℕ) [Fact (1 < r)] : Mixing.System Z (Space r) where
  measure := mass r
  probability := inferInstance
  act g := skew g.toAdd
  act_one := by funext z; simp [skew,jump_zero]
  act_mul := by intro g k; funext z; simp [skew,jump_add,add_assoc]
  preserves g := skew_preserves _

def projection (r : ℕ) [Fact (1 < r)] : FactorMap (system r) (odometer r) :=
  ⟨Prod.fst,measurePreserving_fst,fun _ ↦ rfl⟩

def translate (k : K r) (c : ZMod r) : Space r ≃ᵐ Space r :=
  (MeasurableEquiv.addLeft k).prodCongr (MeasurableEquiv.addLeft c)

theorem translate_preserves (k : K r) (c : ZMod r) :
    MeasurePreserving (translate k c) (mass r) (mass r) :=
  (measurePreserving_add_left _ _).prod (measurePreserving_add_left _ _)

theorem fibre_atom (v : ZMod r) : colours r {v} = (r : ℝ≥0∞)⁻¹ := by
  have h : (∑ c : ZMod r, colours r {v}) = 1 := by
    have he (c : ZMod r) : colours r {v} = colours r {c} :=
      (addHaar_singleton _ _).trans (addHaar_singleton _ _).symm
    have hm := measure_iUnion (μ := colours r) (f := fun c : ZMod r ↦ ({c} : Set (ZMod r)))
      (fun i j h ↦ disjoint_singleton.mpr h) (fun _ ↦ measurableSet_singleton _)
    rw [tsum_fintype] at hm
    rw [Finset.sum_congr rfl (fun c _ ↦ he c),← hm]
    rw [show (⋃ c : ZMod r, ({c} : Set (ZMod r))) = univ by ext; simp,measure_univ]
  have hr : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at h
  rw [← one_mul (colours r {v}),← ENNReal.inv_mul_cancel hr (by simp),mul_assoc,h,mul_one]

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreeCylinders -/

/-! # Cylinder tests in the odometer extension -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Radix

variable {r : ℕ} [Fact (1 < r)] {A B : Set (Space r)}

def Prefix (A : Set (Space r)) (m : ℕ) : Prop :=
  ∀ z w : Space r, res z.1 m = res w.1 m → z.2 = w.2 → (z ∈ A ↔ w ∈ A)

theorem Prefix.mono {m n : ℕ} (h : Prefix A m) (hle : m ≤ n) : Prefix A n :=
  fun z w hres ↦ h z w (res_pred hle hres)

def cylinders (r : ℕ) : Set (Set (Space r)) :=
  {A | MeasurableSet A ∧ ∃ n, Prefix A n}

theorem cylinders_pi (r : ℕ) [Fact (1 < r)] : IsPiSystem (cylinders r) := by
  rintro A ⟨hA,m,hm⟩ B ⟨hB,n,hn⟩ _
  refine ⟨hA.inter hB,max m n,?_⟩
  intro z w h h'
  exact and_congr ((hm.mono (le_max_left _ _)) z w h h') ((hn.mono (le_max_right _ _)) z w h h')

theorem cylinders_univ (r : ℕ) : univ ∈ cylinders r :=
  ⟨MeasurableSet.univ,0,fun _ _ _ _ ↦ iff_of_true trivial trivial⟩

theorem cylinders_generate (r : ℕ) [Fact (1 < r)] :
    (inferInstance : MeasurableSpace (Space r)) = MeasurableSpace.generateFrom (cylinders r) := by
  apply le_antisymm
  swap
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    exact hs.1
  let ambient := (inferInstance : MeasurableSpace (Space r))
  let m := MeasurableSpace.generateFrom (cylinders r)
  have hc (n : ℕ) : @Measurable _ _ m _ (fun z : Space r ↦ z.1.val n) := by
    intro A hA
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨((measurable_pi_apply n).comp (measurable_subtype_coe.comp measurable_fst)) hA,
      n,fun z w h _ ↦ ?_⟩
    change z.1.val n ∈ A ↔ w.1.val n ∈ A
    rw [show z.1.val n = w.1.val n from ZMod.val_injective _ h]
  have hf : @Measurable _ _ m _ (Prod.fst : Space r → K r) := by
    exact (@Measurable.of_eval _ _ _ m _ _ hc).subtype_mk
  have hs : @Measurable _ _ m _ (Prod.snd : Space r → ZMod r) := by
    intro B hB
    apply MeasurableSpace.measurableSet_generateFrom
    exact ⟨measurable_snd hB,0,fun z w _ h ↦ by change z.2 ∈ B ↔ w.2 ∈ B; rw [h]⟩
  have hid : @Measurable _ _ m ambient (id : Space r → Space r) := hf.prodMk hs
  simpa only [measurable_iff_comap_le,MeasurableSpace.comap_id] using hid

/-- On two prefix events the output fibre may be translated arbitrarily
without changing the coefficient, once the displacement exceeds the prefix. -/
theorem cylinder_refresh {a : ℤ} {m : ℕ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (ha : size r m ≤ a.natAbs)
    (h₁ : Prefix A m) (h₂ : Prefix B m) (c : ZMod r) :
    (mass r).real (A ∩ skew a ⁻¹' B) =
      (mass r).real (A ∩ skew a ⁻¹' (translate 0 c ⁻¹' B)) := by
  let F := Prod.map (refresh a c) (id : ZMod r → ZMod r)
  have hp : MeasurePreserving F (mass r) (mass r) :=
    (refresh_preserves _ _).prod (MeasurePreserving.id _)
  rw [← hp.measureReal_preimage (hA.inter ((skew_preserves a).measurable hB)).nullMeasurableSet]
  apply measureReal_congr
  rw [eventuallyEqSet_iff]
  filter_upwards [(projection r).preserves.quasiMeasurePreserving.ae ae_regular] with z hz
  obtain ⟨he,hj⟩ := refresh_spec (x := z.1) hz ha c
  refine and_congr (h₁ (F z) z he rfl) (h₂ (skew a (F z)) (translate 0 c (skew a z)) ?_ ?_)
  · change res (embed r a + refresh a c z.1) m = res (0 + (embed r a + z.1)) m
    rw [zero_add]
    exact shift_res_pred a he
  · change jump a (refresh a c z.1) + z.2 = c + (jump a z.1 + z.2)
    rw [hj]
    abel

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreePi -/

/-! # Testing a finite operator identity on a generating π-system -/

section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology

namespace LightMixing

variable {G X Y ι : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype ι] {T : Mixing.System G X} {U : Mixing.System G Y}

private theorem from_pi (D₀ : Set (Set X)) (hD₀ : IsPiSystem D₀)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom D₀) (hu : univ ∈ D₀) {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ)
    (w : ι → ℝ) (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i))
    (h : ∀ A ∈ D₀,
      (∫ x in A, f x ∂μ) = ∑ i, w i * μ.real ((A) ∩ C i))
    (D : Set X) (hD : MeasurableSet D) :
    (∫ x in D, f x ∂μ) = ∑ i, w i * μ.real (D ∩ C i) := by
  let g := fun (x : X) ↦ ∑ i, w i * (C i).indicator (fun _ ↦ (1 : ℝ)) x
  have hi (i : ι) :
      Integrable (fun x ↦ w i * (C i).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
    ((integrable_const _).indicator (hC i)).const_mul _
  have hg : Integrable g μ := integrable_finsetSum _ (fun i _ ↦ hi i)
  have he (E : Set X) :
      (∫ x in E, g x ∂μ) = ∑ i, w i * μ.real (E ∩ C i) := by
    unfold g
    rw [integral_finsetSum _ (fun i _ ↦ (hi i).integrableOn)]
    simp only [integral_const_mul,setIntegral_indicator (hC _),setIntegral_const,smul_eq_mul,mul_one]
  have hu : (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by
    simpa using (h univ hu).trans (he univ).symm
  rw [← he]
  induction D, hD using MeasurableSpace.induction_on_inter hgen hD₀ with
  | empty => simp
  | basic A h' => exact (h A h').trans (he _).symm
  | compl d hm ih => rw [setIntegral_compl hm hf,setIntegral_compl hm hg,ih,hu]
  | iUnion d hd hm ih =>
    rw [integral_iUnion hm hd hf.integrableOn,integral_iUnion hm hd hg.integrableOn]
    exact tsum_congr ih

private theorem real_flip {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] (R : Z ≃ᵐ Z) (hR : MeasurePreserving R μ μ)
    {A B : Set Z} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real (A ∩ R ⁻¹' B) = μ.real (B ∩ R.symm ⁻¹' A) := by
  rw [← hR.measureReal_preimage (hB.inter (R.symm.measurable hA)).nullMeasurableSet,
    preimage_inter,← preimage_comp,show (R.symm ∘ R) = id from
      funext fun _ ↦ R.symm_apply_apply _,preimage_id,inter_comm]

/-- Extend tests on a generating intersection-stable collection in each coordinate. -/
theorem finiteRectangleLimit_of_pi (W : Mixing.System G X)
    (D : Set (Set X)) (hD : IsPiSystem D)
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom D) (hu : univ ∈ D)
    (p : Ultrafilter G) (w : ι → ℝ) (R : ι → X ≃ᵐ X)
    (hR : ∀ i, MeasurePreserving (R i) W.measure W.measure)
    (hl : ∀ A ∈ D, ∀ B ∈ D,
      Tendsto (fun g ↦ W.measure.real (A ∩ W.act g ⁻¹' B)) (p : Filter G)
        (𝓝 (∑ i, w i * W.measure.real (A ∩ R i ⁻¹' B)))) :
    FiniteRectangleLimit W p w (fun i ↦ R i) := by
  have hm (A : Set X) (hA : A ∈ D) : MeasurableSet A :=
    le_of_eq hgen.symm A (MeasurableSpace.measurableSet_generateFrom hA)
  have h (B : Set X) (hB : B ∈ D) :=
    from_pi D hD hgen hu (W.integrable_eventLimit p (hm B hB)) w
      (fun i ↦ R i ⁻¹' B) (fun i ↦ (R i).measurable (hm B hB))
      (fun A hA ↦ tendsto_nhds_unique
        (W.tendsto_eventLimit p (hm A hA) (hm B hB)) (hl A hA B hB))
  intro A B hA hB
  have he (U : Set X) (hU : U ∈ D) :
      (∫ x in U, W.eventLimit (inverseUltrafilter p) hA x ∂W.measure) =
        ∑ i, w i * W.measure.real (U ∩ (R i).symm ⁻¹' A) := by
    rw [← W.setIntegral_eventLimit_flip p hA (hm U hU),h U hU _ hA]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·)
      (real_flip (R i) (hR i) hA (hm U hU))
  have hh := from_pi D hD hgen hu (W.integrable_eventLimit (inverseUltrafilter p) hA) w
    (fun i ↦ (R i).symm ⁻¹' A) (fun i ↦ (R i).symm.measurable hA) he B hB
  have hlim := W.tendsto_eventLimit p hA hB
  rw [W.setIntegral_eventLimit_flip p hA hB,hh] at hlim
  simpa only [← real_flip _ (hR _) hA hB] using hlim

theorem FiniteRectangleLimit.operator {p : Ultrafilter G} {w : ι → ℝ}
    {S : ι → X → X} (h : FiniteRectangleLimit T p w S)
    (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure) :
    ∀ f, ultrafilterOperator T.koopmanRep p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f := by
  let Q : Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 T.measure :=
    ∑ i, w i • (Lp.compMeasurePreservingₗᵢ ℂ (S i) (hS i)).toContinuousLinearMap
  have hQ (f : Lp ℂ 2 T.measure) :
      Q f = ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f := by
    simp only [Q,sum_apply,smul_apply]
    rfl
  have he : ultrafilterOperator T.koopmanRep p - Q = 0 := by
    apply zero_of_event_coefficients T
    intro A B hA hB
    rw [sub_apply,inner_sub_right,hQ,inner_sum]
    have ht := tendsto_ultrafilterOperator_coeff T.koopmanRep p (eventVector T hA) (eventVector T hB)
    simp only [koopman_event_coeff] at ht
    rw [tendsto_nhds_unique ht ((Complex.continuous_ofReal.tendsto _).comp (h A B hA hB)),
      Complex.ofReal_sum]
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_mul,inner_smul_right_eq_smul,eventVector,eventVector,
      Lp.indicatorConstLp_compMeasurePreserving,L2.inner_indicatorConstLp_one_indicatorConstLp_one,Complex.real_smul]
    rfl
  rw [sub_eq_zero.mp he]
  exact hQ

end LightMixing
end

/-! ## LightMixing.DegreeRadixLimit -/

/-! # Computing every escaping limit of the mixed radix example -/

section

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Radix

variable {r : ℕ} [Fact (1 < r)] {A B : Set (Space r)} {p : Ultrafilter Z}

theorem res_add_congr {x y : K r} {m : ℕ} (he : res x m = res y m) (z : K r) :
    res (x + z) m = res (y + z) m := by
  change (x.val m + z.val m).val = (y.val m + z.val m).val
  rw [show x.val m = y.val m from ZMod.val_injective _ he]

theorem cylinder_sum {a : ℤ} {m : ℕ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : Prefix B m) (k : K r) (he : res (embed r a) m = res k m) :
    (∑ c : ZMod r, (mass r).real (A ∩ skew a ⁻¹' (translate 0 c ⁻¹' B))) =
      ∑ c : ZMod r, (mass r).real (A ∩ translate k c ⁻¹' B) := by
  let L := fun c : ZMod r ↦ A ∩ skew a ⁻¹' (translate 0 c ⁻¹' B)
  let R := fun c : ZMod r ↦ A ∩ translate k c ⁻¹' B
  have HI (C : ZMod r → Set (Space r)) (hc : ∀ c, MeasurableSet (C c)) :
      (∑ c, (mass r).real (C c)) =
        ∫ x, ∑ c, (C c).indicator (fun _ ↦ (1 : ℝ)) x ∂mass r := by
    rw [integral_finsetSum _ (fun i _ ↦ (integrable_const _).indicator (hc i))]
    simp only [integral_indicator (hc _),setIntegral_const,smul_eq_mul,mul_one]
  rw [HI L (fun c ↦ hA.inter ((skew_preserves _).measurable ((translate _ c).measurable hB))),
    HI R (fun c ↦ hA.inter ((translate _ c).measurable hB))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  refine Fintype.sum_equiv (Equiv.addRight (jump a z.1)) _ _ ?_
  intro c
  have hc : z ∈ L c ↔ z ∈ R (c + jump a z.1) := by
    refine and_congr Iff.rfl (h (translate 0 c (skew a z)) (translate k (c + jump a z.1) z) ?_ ?_)
    · change res (0 + (embed r a + z.1)) m = res (k + z.1) m
      rw [zero_add]
      exact res_add_congr he _
    · exact (add_assoc _ _ _).symm
  change (L c).indicator _ z = (R (c + jump a z.1)).indicator _ z
  simp only [Set.indicator,hc]

theorem displacement_large (hp : p ∈ freeUltrafilters Z) (b : ℕ) :
    ∀ᶠ g in (p : Filter Z), b ≤ g.toAdd.natAbs := by
  apply (show (p : Filter Z) ≤ Filter.cofinite from hp)
  apply Set.Finite.subset ((finite_Icc (-(b : ℤ)) b).image Multiplicative.ofAdd)
  intro g hg
  change ¬ b ≤ g.toAdd.natAbs at hg
  exact ⟨g.toAdd,mem_Icc.mpr (by omega),rfl⟩

def Matches (p : Ultrafilter Z) (k : K r) : Prop :=
  ∀ m, ∀ᶠ g in (p : Filter Z), res (embed r g.toAdd) m = res k m

theorem exists_match (p : Ultrafilter Z) (r : ℕ) [Fact (1 < r)] :
    ∃ k : K r, Matches p k := by
  let f := fun g : Z ↦ embed r g.toAdd
  refine ⟨Ultrafilter.extend f p,fun m ↦ ?_⟩
  have ht := ((res_cont r m).tendsto _).comp (tendsto_ultrafilterExtend f p)
  rw [nhds_discrete] at ht
  exact tendsto_pure.mp ht

/-- All the escaping limits are equal-weight sums of the r translations
over the corresponding limiting rotation. -/
theorem rectangle_limit (hp : p ∈ freeUltrafilters Z) {k : K r} (hk : Matches p k) :
    FiniteRectangleLimit (system r) p (fun _ : ZMod r ↦ (r : ℝ)⁻¹) (fun c ↦ translate k c) := by
  apply finiteRectangleLimit_of_pi (system r) (cylinders r) (cylinders_pi r)
    (cylinders_generate r) (cylinders_univ r) p _ (translate k) (translate_preserves k)
  rintro A ⟨hA,m,h₁⟩ B ⟨hB,n,h₂⟩
  let d := max m n
  have h₁' := h₁.mono (show m ≤ d from le_max_left _ _)
  have h₂' := h₂.mono (show n ≤ d from le_max_right _ _)
  apply tendsto_const_nhds.congr'
  filter_upwards [hk d,displacement_large hp (size r d)] with g he ha
  change (∑ c, (r : ℝ)⁻¹ * (mass r).real (A ∩ translate k c ⁻¹' B)) =
    (mass r).real (A ∩ skew g.toAdd ⁻¹' B)
  rw [← Finset.mul_sum,← cylinder_sum hA hB h₂' k he]
  simp_rw [← cylinder_refresh hA hB ha h₁' h₂']
  have hr : (r : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
  rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,inv_mul_cancel_left₀ hr]

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreeRadixSupport -/

/-! # Sharpness over the exact support factor -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Radix

variable {r : ℕ} [Fact (1 < r)] {A : Set (Space r)} {p : Ultrafilter Z}

/-- Approaching an arbitrary base rotation while escaping every finite set. -/
theorem realize_match (k : K r) : ∃ p ∈ freeUltrafilters Z, Matches p k := by
  let f := fun n ↦ size r n + res k n
  let e := fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ)
  have he : Function.Injective e := fun i j h ↦ Int.natCast_inj.mp (Multiplicative.ofAdd.injective h)
  have ht : Tendsto e atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact he.tendsto_cofinite
  have hf : Tendsto f atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right _ _) (size_strict r).tendsto_atTop
  obtain ⟨q,hq⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  refine ⟨q.map (e ∘ f),?_,?_⟩
  · change ((q.map (e ∘ f)) : Filter Z) ≤ cofinite
    rw [Ultrafilter.coe_map]
    exact (ht.comp hf).mono_left hq
  · intro m
    rw [Ultrafilter.coe_map,eventually_map]
    apply (eventually_ge_atTop m).filter_mono hq |>.mono
    intro n hn
    apply res_pred hn
    change res (embed r (f n : ℤ)) n = res k n
    apply Int.natCast_inj.mp
    rw [res_embed,← Int.natCast_emod]
    unfold f
    rw [Nat.add_mod_left,Nat.mod_eq_of_lt (res_lt _ _)]

theorem operator_limit (hp : p ∈ freeUltrafilters Z) {k : K r} (hk : Matches p k) :
    ∀ f, ultrafilterOperator (system r).koopmanRep p f =
      ∑ c, (r : ℝ)⁻¹ • Lp.compMeasurePreserving (translate k c) (translate_preserves _ _) f :=
  (rectangle_limit hp hk).operator (translate_preserves k)

theorem event_fixed (hp : p ∈ freeUltrafilters Z) (hA : MeasurableSet A) (v : ZMod r) :
    (system r).eventLimit p hA ∘ translate 0 v =ᵐ[mass r] (system r).eventLimit p hA := by
  obtain ⟨k,hk⟩ := exists_match p r
  have h := eventLimit_polynomial (system r) p Finset.univ (fun _ ↦ (r : ℝ)⁻¹)
    (fun i ↦ translate k i) (translate_preserves k) (operator_limit hp hk) hA
  filter_upwards [h,(translate_preserves 0 v).quasiMeasurePreserving.ae h] with z hz ht
  rw [Function.comp_apply, ht,hz]
  refine Fintype.sum_equiv (Equiv.addRight v) _ _ ?_
  intro c
  have he : translate k c (translate 0 v z) = translate k (c + v) z := by
    change (k + (0 + z.1), c + (v + z.2)) = (k + z.1, c + v + z.2)
    rw [zero_add,add_assoc]
  rw [he]
  rfl

theorem base_support (r : ℕ) [Fact (1 < r)] :
    @Measurable (Space r) (K r) ((system r).supportSigma (freeUltrafilters Z)) _ Prod.fst := by
  intro B hB
  obtain ⟨p,hp,hk⟩ := realize_match (0 : K r)
  have h := supportSigma_measurableSet_hit (system r) _ hp Finset.univ (fun _ ↦ (r : ℝ)⁻¹)
    (fun _ _ ↦ by have := NeZero.pos r; positivity) (fun i ↦ translate 0 i)
    (translate_preserves 0) (operator_limit hp hk) (measurable_fst hB)
  have he : {z : Space r | ∃ i ∈ (Finset.univ : Finset (ZMod r)),
      translate 0 i z ∈ Prod.fst ⁻¹' B} = Prod.fst ⁻¹' B := by
    ext z
    simp only [mem_ofPred_eq,mem_preimage,Finset.mem_univ,true_and]
    change (∃ _ : ZMod r, 0 + z.1 ∈ B) ↔ z.1 ∈ B
    simp
  rwa [he] at h

/-- The whole support σ-algebra agrees with the pullback from the odometer
after adjoining null sets. -/
theorem support_iff (hA : MeasurableSet A) :
    MeasurableSet[(system r).supportSigma (freeUltrafilters Z)] A ↔
      ∃ B : Set (K r), MeasurableSet B ∧ A =ᵐ[mass r] Prod.fst ⁻¹' B := by
  constructor
  · intro hs
    have h (v : ZMod r) := supportSigma_fixed_by (T := system r) _ (translate 0 v)
      (translate_preserves 0 v) (fun _ hp _ hB ↦ event_fixed hp hB v) A hs
    refine ⟨(fun x ↦ (x,0)) ⁻¹' A,measurable_prodMk_right hA,?_⟩
    rw [eventuallyEqSet_iff]
    filter_upwards [ae_all_iff.mpr h] with z hz
    have he := (hz (-z.2)).symm
    change (z ∈ A ↔ (0 + z.1,-z.2 + z.2) ∈ A) at he
    rw [zero_add,neg_add_cancel] at he
    exact he
  · rintro ⟨B,hB,he⟩
    exact (system r).supportSigma_measurableSet_of_ae_eq _ hA (base_support r hB) he

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreeRadixErgodic -/

/-! # Ergodicity of the mixed radix example -/

section

noncomputable section

open MeasureTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing.Radix

variable {r : ℕ} [Fact (1 < r)]

/-- The limiting sums make any invariant set invariant under all
translations of the product group. Fubini then gives ergodicity. -/
theorem ergodic (r : ℕ) [Fact (1 < r)] : (system r).IsErgodic := by
  intro A hA hinv
  have h (g : Space r) : ∀ᵐ x ∂mass r, g + x ∈ A → x ∈ A := by
    obtain ⟨p,hp,hk⟩ := realize_match g.1
    have h₁ := eventLimit_of_fixed (T := system r) (p := p) hA (Eventually.of_forall hinv)
    have h₂ := eventLimit_polynomial (system r) p Finset.univ (fun _ ↦ (r : ℝ)⁻¹)
      (fun i ↦ translate g.1 i) (translate_preserves g.1) (operator_limit hp hk) hA
    have hw : ∀ _ : ZMod r, 0 < (r : ℝ)⁻¹ := fun _ ↦ by have := NeZero.pos r; positivity
    filter_upwards [h₁.symm.trans h₂] with x hx hg
    have hv := (degree_hit_iff (fun _ ↦ (r : ℝ)⁻¹) hw (fun i ↦ translate g.1 i) A x).mpr
      ⟨g.2,hg⟩
    by_contra ha
    rw [← hx,indicator_of_notMem ha] at hv
    exact (lt_irrefl _ hv)
  have hm : MeasurableSet {z : Space r × Space r | z.1 + z.2 ∈ A → z.2 ∈ A} := by
    have he : {z : Space r × Space r | z.1 + z.2 ∈ A → z.2 ∈ A} =
        ((fun z ↦ z.1 + z.2) ⁻¹' A)ᶜ ∪ Prod.snd ⁻¹' A := by ext; simp [imp_iff_not_or]
    rw [he]
    exact ((measurable_fst.add measurable_snd) hA).compl.union (measurable_snd hA)
  have hh : ∀ᵐ x ∂mass r, ∀ᵐ g ∂mass r, g + x ∈ A → x ∈ A :=
    (Measure.ae_ae_comm (p := fun g x ↦ g + x ∈ A → x ∈ A) hm).mp (Eventually.of_forall h)
  rw [eventuallyEmptyOrUniv_iff]
  by_cases ha : ∀ᵐ y ∂mass r, y ∉ A
  · exact Or.inr ha
  left
  filter_upwards [hh] with x hx
  by_contra hn
  apply ha
  have hp : MeasurePreserving (fun g ↦ g + x) (mass r) (mass r) :=
    (measurePreserving_add_right (law r) x.1).prod (measurePreserving_add_right (colours r) x.2)
  rw [← hp.map_eq]
  exact (ae_map_iff hp.measurable.aemeasurable hA.compl).mpr (hx.mono fun g hg h ↦ hn (hg h))

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreeRadixFibre -/

/-! # Exact degree of the mixed radix extension -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory

namespace LightMixing.Radix

variable (r : ℕ) [Fact (1 < r)]

/-- Almost every canonical conditional probability is supported by its own
fibre and has mass 1/r at each colour. -/
theorem projection_conditional :
    ∀ᵐ x ∂law r, (∀ᵐ z ∂(projection r).conditionalKernel x, z.1 = x) ∧
      ∀ v : ZMod r, (projection r).conditionalKernel x {(x,v)} = (r : ℝ≥0∞)⁻¹ := by
  let C (v : ZMod r) : Set (Space r) := Prod.snd ⁻¹' {v}
  have hc (v : ZMod r) : MeasurableSet (C v) := measurable_snd (measurableSet_singleton _)
  have he (v : ZMod r) : (fun x ↦ (projection r).conditionalKernel x (C v)) =ᵐ[law r]
      fun _ ↦ (r : ℝ≥0∞)⁻¹ := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((projection r).conditionalKernel.measurable_coe (hc v)) measurable_const ?_
    intro A hA _
    change (∫⁻ x in A, (projection r).conditionalKernel x (C v) ∂(odometer r).measure) = _
    rw [← Measure.compProd_apply_prod hA (hc v),(projection r).compProd_conditionalKernel,
      coordinateGraph,Measure.map_apply (show Measurable (fun z ↦ ((projection r).toFun z,z)) from
        (projection r).preserves.measurable.prodMk measurable_id) (hA.prod (hc v)),setLIntegral_const]
    change mass r (A ×ˢ {v}) = _
    rw [mass,Measure.prod_prod,fibre_atom,mul_comm]
  filter_upwards [(projection r).ae_conditionalKernel_fibre, ae_all_iff.mpr he] with x hx h
  change ∀ᵐ z ∂(projection r).conditionalKernel x, z.1 = x at hx
  refine ⟨hx,fun v ↦ (measure_congr ?_).trans (h v)⟩
  rw [eventuallyEqSet_iff]
  filter_upwards [hx] with z hz
  simp [C,Prod.ext_iff,hz]

theorem degree_exact :
    ∀ᵐ x ∂law r, ∃ D : Finset (Space r), D.card = r ∧
      (∀ᵐ z ∂(projection r).conditionalKernel x, z ∈ D) ∧
      ∀ z ∈ D, (projection r).toFun z = x ∧
        (projection r).conditionalKernel x {z} = (r : ℝ≥0∞)⁻¹ := by
  filter_upwards [projection_conditional r] with x hx
  let e : ZMod r ↪ Space r := ⟨fun v ↦ (x,v),fun _ _ h ↦ congrArg Prod.snd h⟩
  refine ⟨Finset.univ.map e,by rw [Finset.card_map,Finset.card_univ,ZMod.card],?_,?_⟩
  · filter_upwards [hx.1] with z hz
    exact Finset.mem_map.mpr ⟨z.2,Finset.mem_univ _,Prod.ext hz.symm rfl⟩
  · intro z hz
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hz
    exact ⟨rfl,hx.2 v⟩

end LightMixing.Radix
end
end

/-! ## LightMixing.DegreeSharp -/

/-! # The sharpness clause of Theorem C, for every positive degree -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory

namespace LightMixing

/-- An ergodic integer action with a positive r-term Koopman average in
its escaping closure and exactly r atoms over its support factor. -/
def SharpDegree (r : ℕ) : Prop :=
  ∃ (X Y I : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y)
    (_ : StandardBorelSpace X) (_ : StandardBorelSpace Y) (_ : Nonempty X)
    (_ : Fintype I) (T : Mixing.System (Multiplicative ℤ) X)
    (U : Mixing.System (Multiplicative ℤ) Y) (π : FactorMap T U),
    Fintype.card I = r ∧ T.IsErgodic ∧
    (∃ p ∈ freeUltrafilters (Multiplicative ℤ), ∃ (S : I → X ≃ᵐ X)
      (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure),
      ∀ f, ultrafilterOperator T.koopmanRep p f =
        ∑ i, (r : ℝ)⁻¹ • Lp.compMeasurePreserving (S i) (hS i) f) ∧
    @Measurable X Y (T.supportSigma (freeUltrafilters (Multiplicative ℤ))) _ π.toFun ∧
    (∀ A, MeasurableSet[T.supportSigma (freeUltrafilters (Multiplicative ℤ))] A →
      ∃ B, MeasurableSet B ∧ A =ᵐ[T.measure] π.toFun ⁻¹' B) ∧
    ∀ᵐ y ∂U.measure, ∃ D : Finset X, D.card = r ∧
      (∀ᵐ z ∂π.conditionalKernel y, z ∈ D) ∧
      ∀ z ∈ D, π.toFun z = y ∧ π.conditionalKernel y {z} = (r : ℝ≥0∞)⁻¹

theorem sharpDegree_one : SharpDegree 1 := by
  let T : Mixing.System (Multiplicative ℤ) Unit :=
    { measure := Measure.dirac ()
      probability := inferInstance
      act := fun _ ↦ id
      act_one := rfl
      act_mul := fun _ _ ↦ rfl
      preserves := fun _ ↦ MeasurePreserving.id _ }
  let F : FactorMap T T := ⟨id,MeasurePreserving.id _,fun _ ↦ rfl⟩
  refine ⟨Unit,Unit,Unit,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,T,T,F,by simp,?_,?_,?_,?_,?_⟩
  · intro A _ _
    rw [eventuallyEmptyOrUniv_iff]
    by_cases h : () ∈ A
    · exact Or.inl (Eventually.of_forall (fun _ ↦ h))
    · exact Or.inr (Eventually.of_forall (fun _ ↦ h))
  · let _ : Fact (1 < (2 : ℕ)) := ⟨by decide⟩
    obtain ⟨p,hp,_⟩ := Radix.realize_match (0 : Radix.K 2)
    let S := fun _ : Unit ↦ MeasurableEquiv.refl Unit
    have hS (i : Unit) : MeasurePreserving (S i) T.measure T.measure := MeasurePreserving.id _
    refine ⟨p,hp,S,hS,?_⟩
    have hl : FiniteRectangleLimit T p (fun _ : Unit ↦ (↑(1 : ℕ) : ℝ)⁻¹) (fun i ↦ S i) := by
      intro A B _ _
      simp only [Fintype.sum_unique,Nat.cast_one,inv_one,one_mul]
      exact tendsto_const_nhds
    exact hl.operator hS
  · intro A _
    by_cases h : () ∈ A
    · rw [show A = univ from eq_univ_of_forall (fun _ ↦ h),preimage_univ]
      exact MeasurableSet.univ
    · rw [show A = ∅ from eq_empty_of_forall_notMem (fun _ ↦ h),preimage_empty]
      exact (T.supportSigma (freeUltrafilters (Multiplicative ℤ))).measurableSet_empty
  · exact fun A hA ↦ ⟨A,T.supportSigma_le _ _ hA,EventuallyEq.rfl⟩
  · apply Eventually.of_forall
    intro y
    refine ⟨{()},by simp,Eventually.of_forall (by simp),?_⟩
    intro z _
    exact ⟨Subsingleton.elim _ _,by rw [show ({z} : Set Unit) = univ by ext; simp,
      measure_univ,Nat.cast_one,inv_one]⟩

theorem theoremC_sharpness (r : ℕ) (hr : 0 < r) : SharpDegree r := by
  by_cases h : r = 1
  · subst r
    exact sharpDegree_one
  let _ : Fact (1 < r) := ⟨by omega⟩
  obtain ⟨p,hp,hk⟩ := Radix.realize_match (0 : Radix.K r)
  refine ⟨Radix.Space r,Radix.K r,ZMod r,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,Radix.system r,Radix.odometer r,Radix.projection r,
    ZMod.card _,Radix.ergodic r,⟨p,hp,Radix.translate 0,Radix.translate_preserves 0,
      Radix.operator_limit hp hk⟩,Radix.base_support r,?_,Radix.degree_exact r⟩
  exact fun A hA ↦ (Radix.support_iff ((Radix.system r).supportSigma_le _ A hA)).mp hA

end LightMixing
end
end

/-! ## LightMixing.DegreeTwoPoint -/

/-! # Exact conditional probabilities in the two-point extension -/

section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory

namespace LightMixing

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {T : Mixing.System G X} {U : Mixing.System G (X × Bool)}

/-- The canonical conditional measure gives each of the two points of
the fibre probability one half. -/
theorem sheetMeasure_conditional (π : FactorMap U T) (hπ : π.toFun = Prod.fst)
    (hμ : U.measure = sheetMeasure T.measure) :
    ∀ᵐ x ∂T.measure, (∀ᵐ z ∂π.conditionalKernel x, z.1 = x) ∧
      ∀ v : Bool, π.conditionalKernel x {(x,v)} = (2 : ℝ≥0∞)⁻¹ := by
  let C (v : Bool) : Set (X × Bool) := Prod.snd ⁻¹' {v}
  have hc (v : Bool) : MeasurableSet (C v) := measurable_snd (measurableSet_singleton _)
  have he (v : Bool) : (fun x ↦ π.conditionalKernel x (C v)) =ᵐ[T.measure]
      fun _ ↦ (2 : ℝ≥0∞)⁻¹ := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (π.conditionalKernel.measurable_coe (hc v)) measurable_const ?_
    intro A hA _
    rw [← Measure.compProd_apply_prod hA (hc v),π.compProd_conditionalKernel,coordinateGraph,
      Measure.map_apply (show Measurable (fun z ↦ (π.toFun z,z)) from
        π.preserves.measurable.prodMk measurable_id) (hA.prod (hc v)),
      setLIntegral_const,hπ,hμ]
    change sheetMeasure T.measure (A ×ˢ {v}) = _
    rw [sheetMeasure_apply (hA.prod (measurableSet_singleton v))]
    cases v <;> simp [Set.preimage]
  filter_upwards [π.ae_conditionalKernel_fibre, ae_all_iff.mpr he] with x hx h
  rw [hπ] at hx
  refine ⟨hx,fun v ↦ (measure_congr ?_).trans (h v)⟩
  rw [eventuallyEqSet_iff]
  filter_upwards [hx] with z hz
  simp [C,Prod.ext_iff,hz]

variable [Countable G] [Infinite G] {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    {S : ι → X ≃ᵐ X} {p : Ultrafilter G}

theorem theorem4_2_uniform (hp : p ∈ freeUltrafilters G)
    (hw : ∀ i, 0 < w i) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ f, ultrafilterOperator T.koopmanRep p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f)
    (I : Set (Subgroup G)) (hI : I.Countable)
    (hc : ∀ᵐ x ∂T.measure, actionStabilizer T x ∈ I) :
    ∃ (U : Mixing.System G (X × Bool)) (π : FactorMap U T), π.toFun = Prod.fst ∧
      U.measure = sheetMeasure T.measure ∧ U.IsSupportGenerated (freeUltrafilters G) ∧
      ∀ᵐ x ∂T.measure, (∀ᵐ z ∂π.conditionalKernel x, z.1 = x) ∧
        ∀ v : Bool, π.conditionalKernel x {(x,v)} = (2 : ℝ≥0∞)⁻¹ := by
  obtain ⟨U,π,hπ,hμ,hg⟩ := theorem4_2_double hp hw hS hlim I hI hc
  exact ⟨U,π,hπ,hμ,hg,sheetMeasure_conditional π hπ hμ⟩

end LightMixing
end
end

/-! ## LightMixing.DegreeInteger -/

/-! # Theorem C for integer actions -/

section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing Topology Classical ENNReal ProbabilityTheory

namespace LightMixing

/-- The two directions of Theorem C, with the actual support factor, a
single partial rigidity sequence, the canonical conditional probabilities
on both extensions and sharpness for every positive number of summands. -/
theorem theoremC {X ι : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [Fintype ι] [Nonempty ι]
    (T : Mixing.System (Multiplicative ℤ) X)
    {p : Ultrafilter (Multiplicative ℤ)} (hp : p ∈ freeUltrafilters (Multiplicative ℤ))
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (S : ι → X ≃ᵐ X) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ f, ultrafilterOperator T.koopmanRep p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f) :
    ((1 : ℝ) / Fintype.card ι ≤ ∑ i, w i ^ 2) ∧
    PartialRigiditySequence T (∑ i, w i ^ 2) ∧
    (∃ (U : Mixing.System (Multiplicative ℤ) (Multiplicative ℤ × ℕ → ℂ)) (F : FactorMap T U),
      U.IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      @Measurable X _ (T.supportSigma (freeUltrafilters (Multiplicative ℤ))) _ F.toFun ∧
      (∀ A : Set X, MeasurableSet[T.supportSigma (freeUltrafilters (Multiplicative ℤ))] A →
        ∃ B, MeasurableSet B ∧ A =ᵐ[T.measure] F.toFun ⁻¹' B) ∧
      ∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card ≤ Fintype.card ι ∧
        (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
        ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (s.card : ℝ≥0∞)⁻¹) ∧
    (∃ (V : Mixing.System (Multiplicative ℤ) (X × Bool)) (π : FactorMap V T),
      π.toFun = Prod.fst ∧ V.measure = sheetMeasure T.measure ∧
      V.IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) ∧
      ∀ᵐ x ∂T.measure, (∀ᵐ z ∂π.conditionalKernel x, z.1 = x) ∧
        ∀ v : Bool, π.conditionalKernel x {(x,v)} = (2 : ℝ≥0∞)⁻¹) ∧
    ∀ r : ℕ, 0 < r → SharpDegree r := by
  let _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.injective.countable
  let _ : Infinite (Multiplicative ℤ) := Infinite.of_injective (Multiplicative.ofAdd : ℤ → Multiplicative ℤ) Multiplicative.ofAdd.injective
  obtain ⟨hb,hr,U,F,hg,hm,hF,hs,_⟩ := degree_on_support T hp w hw hw1 S hS hlim
  have hfg : Group.FG (Multiplicative ℤ) := AddGroup.fg_iff_mul_fg.mp inferInstance
  obtain ⟨V,π,hπ,hμ,hV⟩ := theorem4_2_cases hp hw hS hlim (Or.inr (Or.inr hfg))
  exact ⟨hb,hr,⟨U,F,hg,hm,hF,hs⟩,⟨V,π,hπ,hμ,hV,sheetMeasure_conditional π hπ hμ⟩,
    theoremC_sharpness⟩

end LightMixing
end
