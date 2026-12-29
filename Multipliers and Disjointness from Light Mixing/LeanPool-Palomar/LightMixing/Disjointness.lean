module

public import LightMixing.ConditionalSampling
public import Mixing.FMZDisintegration

@[expose] public section

/-! ## LightMixing.FiniteJoin -/

/-! # From finite joins to an arbitrary family of support factors -/

section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Mixing
variable {G X Z : Type*} [CommGroup G] {D D' : MeasurableSpace X}
  [m : MeasurableSpace X] [MeasurableSpace Z]
  {S : System G X} {T : System G Z} {P P' : Set (Ultrafilter G)}

theorem System.support_mono (S : System G X) (hp : P ⊆ P') :
    S.supportSigma P ≤ S.supportSigma P' :=
  fun _ h ↦ (sameFactor S).measurable_supportSigma hp h

theorem System.support_union (S : System G X) (P P' : Set (Ultrafilter G)) :
    S.supportSigma (P ∪ P') = S.supportSigma P ⊔ S.supportSigma P' := by
  refine le_antisymm ?_ (sup_le (S.support_mono subset_union_left)
    (S.support_mono subset_union_right))
  have l : S.supportSigma P ≤ S.supportSigma P ⊔ S.supportSigma P' := le_sup_left
  have r : S.supportSigma P' ≤ S.supportSigma P ⊔ S.supportSigma P' := le_sup_right
  apply MeasurableSpace.generateFrom_le
  rintro A (⟨ha,hz⟩|⟨p,hp,B,hb,rfl⟩)
  · exact l _ (S.supportSigma_measurableSet_null P ha hz)
  · rcases hp with h|h
    · exact l _ (S.supportSigma_measurableSet_pos P h hb)
    · exact r _ (S.supportSigma_measurableSet_pos P' h hb)

/-- Two finite measures agreeing on all the finite joins agree on their
generated factor. Taking the empty family is allowed. -/
theorem agree_on_finite (S : System G X) (hd : D ≤ m) {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ s : Finset (Ultrafilter G), ↑s ⊆ P → ∀ C,
      MeasurableSet[D ⊔ S.supportSigma s] C → μ C = ν C) :
    ∀ C, MeasurableSet[D ⊔ S.supportSigma P] C → μ C = ν C := by
  classical
  let R : Set (Set X) := {C | ∃ s : Finset (Ultrafilter G), ↑s ⊆ P ∧
    MeasurableSet[D ⊔ S.supportSigma s] C}
  have hl : D ⊔ S.supportSigma P ≤ m := sup_le hd (S.supportSigma_le P)
  have hr : D ⊔ S.supportSigma P = MeasurableSpace.generateFrom R := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro C hc
      have h : D ≤ D ⊔ S.supportSigma ↑(∅ : Finset (Ultrafilter G)) := le_sup_left
      exact MeasurableSpace.measurableSet_generateFrom ⟨∅,by simp,h _ hc⟩
    · apply MeasurableSpace.generateFrom_le
      rintro C (⟨hc,hz⟩|⟨p,hp,B,hb,rfl⟩)
      · have h : S.supportSigma ∅ ≤ D ⊔ S.supportSigma ∅ := le_sup_right
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨∅,by simp,by rw [Finset.coe_empty]; exact h _ (S.supportSigma_measurableSet_null ∅ hc hz)⟩
      · have h : S.supportSigma {p} ≤ D ⊔ S.supportSigma {p} := le_sup_right
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨{p},by simpa using hp,by
            rw [Finset.coe_singleton]
            exact h _ (S.supportSigma_measurableSet_pos {p} (mem_singleton p) hb)⟩
    · rintro C ⟨s,hs,hc⟩
      have h : D ⊔ S.supportSigma s ≤ D ⊔ S.supportSigma P :=
        sup_le_sup_left (S.support_mono hs) _
      exact h _ hc
  have hpi : IsPiSystem R := by
    rintro C ⟨s,hs,hc⟩ B ⟨t,ht,hb⟩ _
    refine ⟨s ∪ t,by rw [Finset.coe_union]; exact union_subset hs ht,?_⟩
    rw [Finset.coe_union]
    have h : D ⊔ S.supportSigma s ≤ D ⊔ S.supportSigma (↑s ∪ ↑t) :=
      sup_le_sup_left (S.support_mono subset_union_left) _
    have k : D ⊔ S.supportSigma t ≤ D ⊔ S.supportSigma (↑s ∪ ↑t) :=
      sup_le_sup_left (S.support_mono subset_union_right) _
    exact (h _ hc).inter (k _ hb)
  have hu : μ univ = ν univ := he ∅ (by simp) _ MeasurableSet.univ
  apply MeasurableSpace.induction_on_inter (C := fun C _ ↦ μ C = ν C) hr hpi
  · simp
  · rintro C ⟨s,hs,hc⟩
    exact he s hs C hc
  · intro C hc h
    rw [measure_compl (hl _ hc) (measure_ne_top _ _),measure_compl (hl _ hc)
      (measure_ne_top _ _),hu,h]
  · intro C hdj hc h
    rw [measure_iUnion hdj (fun n ↦ hl _ (hc n)),measure_iUnion hdj (fun n ↦ hl _ (hc n))]
    exact tsum_congr h

end Mixing
end
end

/-! ## LightMixing.Adjoin -/

/-! # Adjoining the support factors (Theorem 2.5) -/

section
noncomputable section
open MeasureTheory Set Filter Mixing
open scoped ENNReal
namespace LightMixing
universe u
variable {G X : Type u} [CommGroup G] [Countable G] {Z : Type*}
  {D : MeasurableSpace X} [m : MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [StandardBorelSpace Z]
  {S : Mixing.System G X} {T : Mixing.System G Z} {p : Ultrafilter G}
  {P : Set (Ultrafilter G)}
  (F : FactorMap S T) (hd : InvariantSigma S D) (hi : Separate F D)
include hd hi

theorem theorem2_5_single (hl : T.IsLightlyMixingAlong p) :
    Separate F (D ⊔ S.supportSigma {p}) := by
  have : Nonempty X := ⟨(Eventually.exists (Eventually.of_forall (f := ae S.measure)
    (fun _ ↦ True.intro))).choose⟩
  obtain ⟨q,Q,hq,hQ,h⟩ := lemma2_7 F p hl
  exact (h.graph_separate F hq hQ hd hi).mono
    (sup_le_sup le_rfl (h.support_le hQ F hq (h.graph_projection F hq hQ)))

theorem theorem2_5_finite (s : Finset (Ultrafilter G))
    (hl : ∀ p ∈ s, T.IsLightlyMixingAlong p) :
    Separate F (D ⊔ S.supportSigma s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply hi.transfer
    refine sup_le (fun A ha ↦ ⟨A,ha,EventuallyEq.rfl⟩) ?_
    apply MeasurableSpace.generateFrom_le
    rintro A (⟨_,hz⟩|⟨p,hp,_⟩)
    · exact ⟨∅,@MeasurableSet.empty _ D,by rw [preimage_empty,ae_eq_empty]; exact hz⟩
    · simp at hp
  | @insert p s _ ih =>
    have h := ih (fun q hq ↦ hl q (Finset.mem_insert_of_mem hq))
    have hs := theorem2_5_single F (hd.sup (S.supportInvariant s)) h
      (hl p (Finset.mem_insert_self _ _))
    rw [Finset.coe_insert,← singleton_union,union_comm,S.support_union,← sup_assoc]
    exact hs

theorem theorem2_5_family (hl : ∀ p ∈ P, T.IsLightlyMixingAlong p) :
    Separate F (D ⊔ S.supportSigma P) := by
  intro C B hc hb
  have hle : D ⊔ S.supportSigma P ≤ m := sup_le hd.le (S.supportSigma_le P)
  have he : ∀ s : Finset (Ultrafilter G), ↑s ⊆ P → ∀ A,
      MeasurableSet[D ⊔ S.supportSigma s] A →
      (S.measure.restrict (F.toFun ⁻¹' B)) A = (T.measure B • S.measure) A := by
    intro s hs A ha
    have hm : D ⊔ S.supportSigma s ≤ m := sup_le hd.le (S.supportSigma_le _)
    rw [Measure.restrict_apply (hm _ ha),Measure.smul_apply,smul_eq_mul,mul_comm]
    exact theorem2_5_finite F hd hi s (fun p hp ↦ hl p (hs hp)) A B ha hb
  have : IsFiniteMeasure (T.measure B • S.measure) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact measure_lt_top _ _⟩
  have ht := agree_on_finite S hd.le he C hc
  rw [Measure.restrict_apply (hle _ hc),Measure.smul_apply,smul_eq_mul,mul_comm] at ht
  exact ht

theorem theorem2_5 (hl : T.IsLightlyMixing) :
    Separate F (D ⊔ S.supportSigma (freeUltrafilters G)) :=
  theorem2_5_family F hd hi (T.isLightlyMixing_iff_free.mp hl)

end LightMixing
end
end

/-! ## LightMixing.Separation -/

/-! # A standard Borel separating witness for the necessity in Theorem A -/

section
noncomputable section
open MeasureTheory Set

namespace Mixing.System
variable {G X : Type*} [CommGroup G] [MeasurableSpace X] (S : System G X)
  [MeasurableSpace.CountablyGenerated X]

theorem exists_support_witness (P : Set (Ultrafilter G)) (h : ¬ S.TrivialSupport P) :
    ∃ (U : System G (G × ℕ → ℂ)) (F : FactorMap S U), U.IsSupportGenerated P ∧
      @Measurable X _ (S.supportSigma P) _ F.toFun ∧ ¬ Mixing.Disjoint S U := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by finiteness⟩
  obtain ⟨U,F,hg,hF,hpull⟩ := S.exists_standard_support P
  unfold TrivialSupport at h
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

theorem light_of_disjoint_all_standard
    (hd : ∀ U : System G (G × ℕ → ℂ), U.IsSupportGenerated (freeUltrafilters G) →
      Mixing.Disjoint S U) : S.IsLightlyMixing := by
  rw [← S.trivialSupport_iff_light]
  by_contra hn
  obtain ⟨U,_,hg,_,h⟩ := S.exists_support_witness _ hn
  exact h (hd U hg)

end Mixing.System
end
end

/-! ## LightMixing.Multiplier -/

/-! # Disjointness and multipliers from relative independence -/

section
noncomputable section
open MeasureTheory Filter Set Mixing
namespace LightMixing
universe u
variable {G X Y Z : Type u} [CommGroup G] [Countable G]
  [mX : MeasurableSpace X] [mY : MeasurableSpace Y] [mZ : MeasurableSpace Z]
  [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
  {S : Mixing.System G X} {R : Mixing.System G Y} {T : Mixing.System G Z}
  {P : Set (Ultrafilter G)}

theorem disjoint_generated (hg : S.IsSupportGenerated P)
    (hl : ∀ p ∈ P, T.IsLightlyMixingAlong p) : Mixing.Disjoint S T := by
  intro q j
  have hi := theorem2_5_family j.sndFactor j.system.bot_invariant (separate_bot _) hl
  rw [bot_sup_eq] at hi
  have he := hi.independent j.fstFactor (j.fstFactor.measurable_of_supportGenerated hg)
  change q.map id = S.measure.prod T.measure at he
  rwa [Measure.map_id] at he

theorem multiplier_generated (hg : S.IsSupportGenerated P)
    (hl : ∀ p ∈ P, T.IsLightlyMixingAlong p) (hd : Mixing.Disjoint R T)
    {η : Measure (X × Y)} (hj : IsJoining S R η) : Mixing.Disjoint hj.system T := by
  intro q j
  let A := hj.fstFactor.comp j.fstFactor
  let B := hj.sndFactor.comp j.fstFactor
  have hi : IndependentFactors B j.sndFactor :=
    hd _ (j.map hj.sndFactor (sameFactor T))
  have hs := theorem2_5_family j.sndFactor B.comapInvariant hi.separate hl
  have ha : @Measurable _ X (mY.comap B.toFun ⊔ j.system.supportSigma P) mX A.toFun :=
    Measurable.of_comap_le (le_trans
      (measurable_iff_comap_le.mp (A.measurable_of_supportGenerated hg)) le_sup_right)
  have hb : @Measurable _ Y (mY.comap B.toFun ⊔ j.system.supportSigma P) mY B.toFun := Measurable.of_comap_le le_sup_left
  have he := hs.independent j.fstFactor (ha.prodMk hb)
  change q.map id = η.prod T.measure at he
  rwa [Measure.map_id] at he

theorem disjoint_closure (hc : S.InSupportClosure P)
    (hl : ∀ p ∈ P, T.IsLightlyMixingAlong p) : Mixing.Disjoint S T := by
  have : Nonempty Z := ⟨(Eventually.exists (Eventually.of_forall (f := ae T.measure)
    (fun _ ↦ True.intro))).choose⟩
  obtain ⟨c⟩ := hc
  intro q j
  obtain ⟨r,hr,hpush⟩ := c.factor.exists_joining_lift j
  rw [← hpush,disjoint_generated c.generated hl r hr]
  exact (c.factor.preserves.prod (MeasurePreserving.id T.measure)).map_eq

theorem multiplier_closure (hc : S.InSupportClosure P)
    (hl : ∀ p ∈ P, T.IsLightlyMixingAlong p) (hd : Mixing.Disjoint R T)
    {η : Measure (X × Y)} (hj : IsJoining S R η) : Mixing.Disjoint hj.system T := by
  have : Nonempty Y := ⟨(Eventually.exists (Eventually.of_forall (f := ae R.measure)
    (fun _ ↦ True.intro))).choose⟩
  obtain ⟨c⟩ := hc
  exact c.factor.disjoint_joining_of_extension
    (fun _ j ↦ multiplier_generated c.generated hl hd j) hj

theorem theoremA_multiplier (hc : S.InSupportClosure (freeUltrafilters G))
    (hl : T.IsLightlyMixing) (hd : Mixing.Disjoint R T)
    {η : Measure (X × Y)} (hj : IsJoining S R η) : Mixing.Disjoint hj.system T :=
  multiplier_closure hc (T.isLightlyMixing_iff_free.mp hl) hd hj

end LightMixing
end
end

/-! ## LightMixing.Duality -/

/-! # Duality for light mixing and prescribed families (Theorem A, §6) -/

section
noncomputable section
open MeasureTheory Mixing
namespace LightMixing
universe u
variable {G X Y Z : Type u} [CommGroup G] [Countable G]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
  {S : Mixing.System G X} {R : Mixing.System G Y} {T : Mixing.System G Z}
  {P : Set (Ultrafilter G)}

def AgainstLight (S : Mixing.System G X) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
    R.IsLightlyMixing → Mixing.Disjoint S R

def AgainstGenerated (S : Mixing.System G X) (P : Set (Ultrafilter G)) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
    R.IsSupportGenerated P → Mixing.Disjoint S R

def AgainstClosure (S : Mixing.System G X) (P : Set (Ultrafilter G)) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
    R.InSupportClosure P → Mixing.Disjoint S R

theorem family_necessity (hd : AgainstGenerated S P) :
    ∀ p ∈ P, S.IsLightlyMixingAlong p := by
  apply (S.trivialSupport_iff_along P).mp
  by_contra hn
  obtain ⟨U,_,hg,_,h⟩ := S.exists_support_witness P hn
  exact h (hd _ U hg)

theorem family_duality (S : Mixing.System G X) (P : Set (Ultrafilter G)) :
    ((∀ p ∈ P, S.IsLightlyMixingAlong p) ↔ AgainstGenerated S P) ∧
    ((∀ p ∈ P, S.IsLightlyMixingAlong p) ↔ AgainstClosure S P) := by
  refine ⟨⟨?_,family_necessity⟩,⟨?_,?_⟩⟩
  · intro hl Y _ _ R hr
    exact (disjoint_generated hr hl).symm
  · intro hl Y _ _ R hr
    exact (disjoint_closure hr hl).symm
  · intro hd
    apply family_necessity
    intro Y _ _ R hr
    exact hd _ R (Mixing.System.inSupportClosure_of_generated hr)

theorem theoremA_duality (S : Mixing.System G X) :
    (S.IsLightlyMixing ↔ AgainstGenerated S (freeUltrafilters G)) ∧
    (S.IsLightlyMixing ↔ AgainstClosure S (freeUltrafilters G)) := by
  rw [S.isLightlyMixing_iff_free]
  exact family_duality _ _

def InIndividualMultipliers (S : Mixing.System G X) : Prop :=
  ∀ (Z : Type u) [MeasurableSpace Z] [StandardBorelSpace Z] (T : Mixing.System G Z),
    T.IsLightlyMixing →
    ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
      Mixing.Disjoint R T → ∀ (η : Measure (X × Y)) (hj : IsJoining S R η),
        Mixing.Disjoint hj.system T

def InLightComplementMultipliers (S : Mixing.System G X) : Prop :=
  ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
    AgainstLight R → ∀ (η : Measure (X × Y)) (hj : IsJoining S R η), AgainstLight hj.system

theorem theoremA_inclusions (S : Mixing.System G X) :
    (S.InSupportClosure (freeUltrafilters G) → InIndividualMultipliers S) ∧
    (InIndividualMultipliers S → InLightComplementMultipliers S) := by
  constructor
  · intro hc Z _ _ T hl Y _ _ R hd η hj
    exact theoremA_multiplier hc hl hd hj
  · intro h Y _ _ R hd η hj Z _ _ T hl
    exact h Z T hl Y R (hd Z T hl) η hj

theorem double_complement (S : Mixing.System G X) :
    S.IsLightlyMixing ↔
      ∀ (Y : Type u) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Mixing.System G Y),
        AgainstLight R → Mixing.Disjoint S R := by
  constructor
  · intro hl Y _ _ R hr
    exact (hr X S hl).symm
  · intro h
    apply (theoremA_duality S).1.mpr
    intro Y _ _ R hr
    apply h _ R
    intro Z _ _ T ht
    exact disjoint_generated hr (T.isLightlyMixing_iff_free.mp ht)

end LightMixing
end
end

/-! ## LightMixing.JointFactor -/

/-! # Joining a countable family of factors of one system -/

section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
namespace Mixing
universe u
variable {G X : Type u} [CommGroup G] [MeasurableSpace X] {S : System G X}
    {P : Set (Ultrafilter G)}

structure ClosureFactor (S : System G X) (P : Set (Ultrafilter G)) where
  space : Type u
  [meas : MeasurableSpace space]
  [standard : StandardBorelSpace space]
  target : System G space
  factor : FactorMap S target
  member : target.InSupportClosure P

attribute [instance] ClosureFactor.meas ClosureFactor.standard

namespace ClosureFactor
variable {ι : Type u} (c : ι → ClosureFactor S P)

def observe (x : X) : ∀ i, (c i).space := fun i ↦ (c i).factor.toFun x

theorem observe_measurable : Measurable (observe c) :=
  Measurable.of_eval fun i ↦ (c i).factor.preserves.measurable

theorem observe_equivariant (g : G) :
    observe c ∘ S.act g = (fun x i ↦ (c i).target.act g (x i)) ∘ observe c := by
  funext x i
  exact congrFun ((c i).factor.equivariant g) x

theorem observe_joining :
    IsFamilyJoining (fun i ↦ (c i).target) (S.measure.map (observe c)) := by
  refine ⟨⟨by rw [Measure.map_apply (observe_measurable c) MeasurableSet.univ,preimage_univ,measure_univ]⟩,?_,?_⟩
  · intro i
    refine ⟨measurable_pi_apply i,?_⟩
    rw [Measure.map_map (measurable_pi_apply i) (observe_measurable c)]
    exact (c i).factor.preserves.map_eq
  · intro g
    have hm : Measurable (fun (x : ∀ i, (c i).space) i ↦ (c i).target.act g (x i)) :=
      Measurable.of_eval fun i ↦ ((c i).target.preserves g).measurable.comp (measurable_pi_apply i)
    refine ⟨hm,?_⟩
    rw [Measure.map_map hm (observe_measurable c),← observe_equivariant,
      ← Measure.map_map (observe_measurable c) (S.preserves g).measurable,(S.preserves g).map_eq]

variable [Countable ι]

def joint : ClosureFactor S P where
  space := ∀ i, (c i).space
  target := (observe_joining c).system
  member := (observe_joining c).inSupportClosure (fun i ↦ (c i).member)
  factor := ⟨observe c,⟨observe_measurable c,rfl⟩,observe_equivariant c⟩

theorem joint_contains (i : ι) :
    range (c i).factor.pullback ⊆ range (joint c).factor.pullback := by
  rintro _ ⟨v,rfl⟩
  let E := (observe_joining c).coordinateFactor i
  let H := (joint c).factor
  refine ⟨E.pullback v,?_⟩
  apply Lp.ext
  have h : (E.pullback v : (∀ j, (c j).space) → ℂ) =ᵐ[(joint c).target.measure]
      v ∘ E.toFun := Lp.coeFn_compMeasurePreserving v E.preserves
  exact (Lp.coeFn_compMeasurePreserving (E.pullback v) H.preserves).trans
    ((H.preserves.quasiMeasurePreserving.ae_eq_comp h).trans
      (Lp.coeFn_compMeasurePreserving v (c i).factor.preserves).symm)

end ClosureFactor
end Mixing
end
end

/-! ## LightMixing.Largest -/

/-! # The largest factor in the characteristic closure (Corollary 2.9) -/

section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace Mixing
namespace Mixing
universe u
variable {G X Y : Type u} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  {S : System G X} {T : System G Y} {P : Set (Ultrafilter G)}

def ClosureFactor.Largest (c : ClosureFactor S P) : Prop :=
  ∀ d : ClosureFactor S P, range d.factor.pullback ⊆ range c.factor.pullback

theorem System.largest_closure_factor (S : System G X) [MeasurableSpace.CountablyGenerated X]
    (P : Set (Ultrafilter G)) : ∃ c : ClosureFactor S P, c.Largest := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let U : Set (Lp ℂ 2 S.measure) := {f | ∃ d : ClosureFactor S P, f ∈ range d.factor.pullback}
  obtain ⟨s,hs,hd⟩ := exists_countable_dense U
  have : Countable s := hs.to_subtype
  have hh (i : s) : ∃ d : ClosureFactor S P, i.val.val ∈ range d.factor.pullback :=
    i.val.property
  choose c hc using hh
  let K := ClosureFactor.joint c
  refine ⟨K,?_⟩
  have hl : IsClosed ((Subtype.val : U → Lp ℂ 2 S.measure) ⁻¹' range K.factor.pullback) :=
    K.factor.pullback.isometry.isClosedEmbedding.isClosed_range.preimage continuous_subtype_val
  have sub : s ⊆ (Subtype.val : U → Lp ℂ 2 S.measure) ⁻¹' range K.factor.pullback := by
    intro f hf
    exact ClosureFactor.joint_contains c ⟨f,hf⟩ (hc ⟨f,hf⟩)
  intro d v hv
  exact closure_minimal sub hl (hd (⟨v,d,hv⟩ : U))

theorem ClosureFactor.Largest.event {c : ClosureFactor S P} (hc : c.Largest)
    (d : ClosureFactor S P) {A : Set d.space} (ha : MeasurableSet A) :
    ∃ B, MeasurableSet B ∧ d.factor.toFun ⁻¹' A =ᵐ[S.measure] c.factor.toFun ⁻¹' B := by
  let v := eventVector d.target ha
  obtain ⟨w,hw⟩ := hc d (show d.factor.pullback v ∈ range d.factor.pullback from ⟨v,rfl⟩)
  refine ⟨{x | w x = 1},measurableSet_eq_fun (Lp.stronglyMeasurable w).measurable
    measurable_const,?_⟩
  have he : (c.factor.pullback w : X → ℂ) =ᵐ[S.measure] w ∘ c.factor.toFun :=
    Lp.coeFn_compMeasurePreserving w c.factor.preserves
  rw [hw] at he
  have he' := (Lp.coeFn_compMeasurePreserving v d.factor.preserves).symm.trans he
  have hv := d.factor.preserves.quasiMeasurePreserving.ae_eq_comp
    (indicatorConstLp_coeFn (p := 2) (hs := ha)
      (hμs := measure_ne_top d.target.measure A) (c := (1 : ℂ)))
  filter_upwards [he',hv] with x hx hm
  change (d.factor.toFun x ∈ A) = (w (c.factor.toFun x) = 1)
  rw [show w (c.factor.toFun x) = _ from hx.symm.trans hm]
  by_cases h : d.factor.toFun x ∈ A <;> simp [h]

end Mixing

namespace LightMixing
universe u
variable {G X : Type u} [CommGroup G] [Countable G]
  [MeasurableSpace X] [StandardBorelSpace X]

theorem corollary2_9 (S : Mixing.System G X) :
    ∃ c : ClosureFactor S (freeUltrafilters G), c.Largest ∧
      (S.IsLightlyMixing ↔ ∀ A, MeasurableSet A →
        c.target.measure A = 0 ∨ c.target.measure Aᶜ = 0) := by
  obtain ⟨c,hc⟩ := S.largest_closure_factor (freeUltrafilters G)
  refine ⟨c,hc,?_⟩
  constructor
  · intro hl A ha
    have hd := (theoremA_duality S).2.mp hl _ c.target c.member
    by_cases hz : c.target.measure A = 0
    · exact Or.inl hz
    right
    by_contra hn
    apply c.factor.not_disjoint_of_event ha (pos_iff_ne_zero.mpr hz) _ hd
    exact lt_of_le_of_ne prob_le_one fun he ↦ hn (by
      rw [prob_compl_eq_one_sub ha,he,tsub_self])
  · intro ht
    rw [← S.trivialSupport_iff_light]
    have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    obtain ⟨U,F,hg,_,hp⟩ := S.exists_standard_support (freeUltrafilters G)
    let d : ClosureFactor S (freeUltrafilters G) :=
      { space := G × ℕ → ℂ, target := U, factor := F
        member := Mixing.System.inSupportClosure_of_generated hg }
    intro A ha
    obtain ⟨B,hb,he⟩ := hp A ha
    obtain ⟨C,hc',he'⟩ := hc.event d hb
    have h : A =ᵐ[S.measure] c.factor.toFun ⁻¹' C := he.trans he'
    rcases ht C hc' with hz|hz
    · exact Or.inl ((measure_congr h).trans
        ((c.factor.preserves.measure_preimage hc'.nullMeasurableSet).trans hz))
    · have hh : Aᶜ =ᵐ[S.measure] c.factor.toFun ⁻¹' Cᶜ := by
        filter_upwards [h] with x hx using congrArg Not hx
      exact Or.inr ((measure_congr hh).trans
        ((c.factor.preserves.measure_preimage hc'.compl.nullMeasurableSet).trans hz))

end LightMixing
end
end
