module

public import LightMixing.SharpExamples
public import LightMixing.ThreeIntervals
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-! ## LightMixing.ExamplesErgodicProduct -/

section
noncomputable section
namespace LightMixing.Components
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G Y Z L : Type*} [CommGroup G] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace L] {R : Mixing.System G Y} {T : Mixing.System G Z}


variable (K : Kernel L (Y × Z)) [IsMarkovKernel K]

/-- Almost every invariant constituent of a disjoint product has
the second marginal independent of the first. -/
theorem ae_product_of_disjoint [StandardBorelSpace Y] [StandardBorelSpace Z]
    [Nonempty Y] [Nonempty Z] (hD : Mixing.Disjoint R T) (he : T.IsErgodic)
    (m : Measure L) [IsProbabilityMeasure m]
    (havg : K ∘ₘ m = R.measure.prod T.measure)
    (hinv : ∀ g, ∀ᵐ y ∂m, MeasurePreserving (R.prodAct T g) (K y) (K y)) :
    ∀ᵐ y ∂m, K y = (K y).fst.prod T.measure := by
  let K' := K.fst ×ₖ Kernel.const L T.measure
  have hi (E : Set L) (g : G) :
      MeasurePreserving (R.prodAct T g) (K ∘ₘ (m.restrict E)) (K ∘ₘ (m.restrict E)) := by
    have hm : Measurable (R.prodAct T g) :=
      (R.preserves g).measurable.prodMap (T.preserves g).measurable
    refine ⟨hm,?_⟩
    rw [Measure.map_comp _ K hm]
    apply Measure.comp_congr
    filter_upwards [ae_restrict_of_ae (hinv g)] with y hy
    rw [Kernel.map_apply _ hm,hy.map_eq]
  have hq : m ⊗ₘ K = m ⊗ₘ K' := by
    apply Measure.ext_prod
    intro E B hE hB
    have hsum : (K ∘ₘ (m.restrict E)) + (K ∘ₘ (m.restrict Eᶜ)) = R.measure.prod T.measure := by
      rw [← Measure.comp_add,Measure.restrict_add_restrict_compl hE,havg]
    have hp := product_split hD he _ _ (hi E) (hi Eᶜ) hsum
    rw [Measure.compProd_apply_prod hE hB,Measure.compProd_apply_prod hE hB,
      ← Measure.bind_apply hB K.aemeasurable,← Measure.bind_apply hB K'.aemeasurable]
    change (K ∘ₘ (m.restrict E)) B = (K' ∘ₘ (m.restrict E)) B
    unfold K'
    rw [integrate_product K _ T.measure,hp,Measure.fst_prod]
  let ρ := m ⊗ₘ K
  have hf : ρ.fst = m := Measure.fst_compProd _ _
  have h₁ := eq_condKernel_of_measure_eq_compProd (ρ := ρ) K (by rw [hf])
  have h₂ := eq_condKernel_of_measure_eq_compProd (ρ := ρ) K' (by rw [hf]; exact hq)
  rw [hf] at h₁ h₂
  filter_upwards [h₁,h₂] with y hy hy'
  rw [← hy] at hy'
  have hh := hy'.symm
  unfold K' at hh
  rw [Kernel.prod_apply,Kernel.fst_apply,Kernel.const_apply] at hh
  exact hh

end LightMixing.Components
end
end

/-! ## LightMixing.ExamplesErgodicAlternative -/

section
noncomputable section
namespace LightMixing.Components
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open LightMixing.Flow

variable {G X Y Z : Type*} [CommGroup G] [Countable G]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    {U : Mixing.System G X} {R : Mixing.System G Y} {T : Mixing.System G Z}

local notation "W" => ((X × Y) × Z)

/-- The finite extension alternative for ergodic joinings. -/
def FiniteExtensionAlternative (T : Mixing.System G Z) (V : Mixing.System G (X × Y)) : Prop :=
  V.IsErgodic → ∀ μ (h : IsJoining V T μ), h.system.IsErgodic →
    μ ≠ V.measure.prod T.measure →
    ∀ᵐ u ∂V.measure, ∃ c : Finset Z, ∀ᵐ z ∂h.conditionalSecond u, z ∈ c


/-- Apply the finite-extension alternative on one component,
using the projected actions with their actual component marginals. -/
theorem product_component (hT : T.IsErgodic)
    (hn : ∀ a, 0 < a → ¬ PartialRigiditySequence T a)
    (hfe : ∀ V : Mixing.System G (X × Y), FiniteExtensionAlternative T V)
    {ξ : Measure (X × Y)} (hXY : IsJoining U R ξ)
    {μ : Measure W} (h : IsJoining hXY.system T μ)
    (m : Measure W) [IsProbabilityMeasure m]
    (hi : ∀ g, MeasurePreserving (h.system.act g) m m)
    (he : (h.system.withInvariantMeasure m hi).IsErgodic)
    (hyz : m.map (Prod.map Prod.snd id) = (m.map (Prod.map Prod.snd id)).fst.prod T.measure)
    {a : ℝ} (ha : 0 < a)
    (hp : ∀ V : Mixing.System G X, V.act = U.act →
      V.measure = m.map (Prod.fst ∘ Prod.fst) → V.IsErgodic →
      PartialRigiditySequence V a) :
    m = m.fst.prod T.measure := by
  have hxy (g : G) : MeasurePreserving (U.prodAct R g) m.fst m.fst :=
    invariant_first (R := hXY.system) (T := T) m g (hi g)
  let U' := U.withInvariantMeasure m.fst.fst (fun g ↦ invariant_first _ g (hxy g))
  let R' := R.withInvariantMeasure m.fst.snd (fun g ↦ invariant_second _ g (hxy g))
  have j : IsJoining U' R' m.fst :=
    ⟨inferInstance,⟨measurable_fst,rfl⟩,⟨measurable_snd,rfl⟩,hxy⟩
  have hv : Measurable (Prod.map (@Prod.snd X Y) (id : Z → Z)) :=
    measurable_snd.prodMap measurable_id
  have h₁ : (m.map (Prod.map Prod.snd id)).fst = m.fst.snd := by
    rw [Measure.fst,Measure.snd,Measure.fst,Measure.map_map measurable_fst hv,
      Measure.map_map measurable_snd measurable_fst]
    rfl
  have h₂ : m.snd = T.measure := by
    have h' := congrArg Measure.snd hyz
    rw [Measure.snd_prod,Measure.snd,Measure.map_map measurable_snd hv] at h'
    exact h'
  have k : IsJoining j.system T m :=
    ⟨inferInstance,⟨measurable_fst,rfl⟩,⟨measurable_snd,h₂⟩,hi⟩
  have he' : k.system.IsErgodic := he
  have hej := ergodic_factor k.fstFactor he'
  have heu := ergodic_factor j.fstFactor hej
  have hu : U'.measure = m.map (Prod.fst ∘ Prod.fst) := by
    change m.fst.fst = _
    rw [Measure.fst,Measure.fst,Measure.map_map measurable_fst measurable_fst]
  have hseq := hp U' rfl hu heu
  by_contra hne
  let K := k.conditionalSecond
  let D := {u : W | 0 < K u.1 {u.2}}
  obtain ⟨hd,hc⟩ := kernel_atomic_section K
  rw [h₁] at hyz
  have hz : m D = 0 := countable_sections_null hT hn j k hyz ha hseq hd hc
  have hu' : ∀ᵐ z ∂m, z ∈ D := by
    have hq : m.fst ⊗ₘ K = m := k.compProd_conditionalSecond
    have hm : ∀ᵐ u ∂m.fst, ∃ c : Finset Z, ∀ᵐ z ∂K u, z ∈ c :=
      hfe j.system hej _ k he' hne
    rw [← hq]
    apply Measure.ae_compProd_of_ae_ae hd
    filter_upwards [hm] with u hx
    obtain ⟨c,hc⟩ := hx
    exact atomic_section_of_countable (K u) ⟨c,c.countable_toSet,hc⟩
  obtain ⟨z,hz₁,hz₂⟩ := (hu'.and (measure_eq_zero_iff_ae_notMem.mp hz)).exists
  exact hz₂ hz₁

end LightMixing.Components
end
end

/-! ## LightMixing.ExamplesErgodicProjection -/

section
noncomputable section
namespace LightMixing.Components
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open MeasurableSpace

variable {G W X I Y : Type*} [CommGroup G]
    [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {S : Mixing.System G W} {T : Mixing.System G X} {R : Mixing.System G Y}
    {p : Ultrafilter G} {q : Measure (W × W)} {a : ℝ}

theorem eventual_projected_returns
    (H : FactorMap S T) (hq : S.LimitCoupling p q)
    (ha : 0 < a) (hp : T.IsPartiallyRigidAlong p a)
    {g : ℕ → G}
    (hl : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun k ↦ S.measure (A ∩ S.act (g k) ⁻¹' B)) atTop (𝓝 (q (A ×ˢ B))))
    {P : X → I} (hm : Measurable P) {D : Set W} (hd : MeasurableSet D)
    (hi : ∀ u, S.act u ⁻¹' D = D) :
    ∀ᶠ k in atTop, a/2 * S.measure.real D ≤
      S.measure.real (D ∩ sameCell S (P ∘ H.toFun) (g k)) := by
  classical
  have := hq.joining.probability
  let C (i : I) := P ⁻¹' {i}
  let B (i : I) := D ∩ H.toFun ⁻¹' C i
  have hc (i : I) : MeasurableSet (C i) := hm (measurableSet_singleton _)
  have hb (i : I) : MeasurableSet (B i) := hd.inter (H.preserves.measurable (hc i))
  have he (i : I) : ∀ᶠ k in atTop, a/2 * S.measure.real (B i) ≤
      S.measure.real ((H.toFun ⁻¹' C i) ∩ S.act (g k) ⁻¹' B i) := by
    have h := Flow.rectangle_domination H hq hp (hc i) (hb i) inter_subset_right
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := S.measure) (s := B i)) with hz|hz
    · rw [← hz,mul_zero]
      exact Eventually.of_forall fun _ ↦ measureReal_nonneg
    have ht := (ENNReal.tendsto_toReal (measure_ne_top q _)).comp
      (hl _ _ (H.preserves.measurable (hc i)) (hb i))
    have hlt := (mul_lt_mul_of_pos_right (show a/2 < a by linarith) hz).trans_le h
    exact (ht.eventually (lt_mem_nhds hlt)).mono fun _ h' ↦ h'.le
  filter_upwards [eventually_all.mpr he] with k hk
  let V (i : I) := (H.toFun ⁻¹' C i) ∩ S.act (g k) ⁻¹' B i
  have hv (i : I) : MeasurableSet (V i) :=
    (H.preserves.measurable (hc i)).inter ((S.preserves _).measurable (hb i))
  have heq : S.measure.real D = ∑ i, S.measure.real (B i) := by
    rw [← measureReal_iUnion_fintype _ hb, show (⋃ i, B i) = D by ext; simp [B,C]]
    intro i j hij
    exact Set.disjoint_left.mpr fun w hw hw' ↦
      hij ((show P (H.toFun w) = i from hw.2).symm.trans hw'.2)
  have hvd : Pairwise (fun i j ↦ _root_.Disjoint (V i) (V j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun w hw hw' ↦
      hij ((show P (H.toFun w) = i from hw.1).symm.trans hw'.1)
  rw [heq,Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ hk i).trans ?_
  rw [← measureReal_iUnion_fintype hvd hv]
  refine measureReal_mono ?_
  intro w hw
  obtain ⟨i,h⟩ := mem_iUnion.mp hw
  have h' : w ∈ S.act (g k) ⁻¹' D := h.2.1
  rw [hi] at h'
  exact ⟨h',(show P (H.toFun w) = i from h.1).trans
    (show P (H.toFun (S.act (g k) w)) = i from h.2.2).symm⟩

variable [StandardBorelSpace W] [Nonempty W] (F : FactorMap S R)

theorem projected_returns (hfix : ∀ g, R.act g = id)
    (H : FactorMap S T) (hq : S.LimitCoupling p q)
    (ha : 0 < a) (hp : T.IsPartiallyRigidAlong p a)
    {g : ℕ → G}
    (hl : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun k ↦ S.measure (A ∩ S.act (g k) ⁻¹' B)) atTop (𝓝 (q (A ×ˢ B))))
    {P : X → I} (hP : Measurable P) :
    ∀ᵐ y ∂R.measure, ∀ N : ℕ, ∃ j ≥ N,
      a/4 < (F.conditionalKernel y).real (sameCell S (P ∘ H.toFun) (g j)) := by
  rw [ae_all_iff]
  intro N
  let A (j : ℕ) := sameCell S (P ∘ H.toFun) (g j)
  have hA (j : ℕ) : MeasurableSet (A j) :=
    sameCell_measurable S (hP.comp H.preserves.measurable) _
  let E := {y | ∀ j ≥ N, (F.conditionalKernel y).real (A j) ≤ a/4}
  have hE : MeasurableSet E := by
    simp only [E,ofPred_forall]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (F.conditionalKernel.measurable_coe (hA j)).ennreal_toReal
      measurable_const
  have hInv (u : G) : S.act u ⁻¹' (F.toFun ⁻¹' E) = F.toFun ⁻¹' E := by
    rw [← preimage_comp,F.equivariant,hfix,Function.id_comp]
  have hn : R.measure E = 0 := by
    obtain ⟨j,hj,hb⟩ := ((eventually_ge_atTop N).and
      (eventual_projected_returns H hq ha hp hl hP (F.preserves.measurable hE) hInv)).exists
    rw [F.preserves.measureReal_preimage hE.nullMeasurableSet] at hb
    have hh := hb.trans (localized_bound F hE (hA j) (by positivity : 0 ≤ a/4)
      (fun y hy ↦ hy j hj))
    by_contra hne
    have hm := ENNReal.toReal_pos hne (measure_ne_top R.measure E)
    exact (mul_lt_mul_of_pos_right (show a/4 < a/2 by linarith) hm).not_ge hh
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with y hy
  by_contra! hf
  exact hy hf

end LightMixing.Components
end
end

/-! ## LightMixing.ExamplesErgodicPartial -/

section
noncomputable section
namespace LightMixing.Components
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open MeasurableSpace

variable {G W X Y : Type*} [CommGroup G] [Countable G]
    [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace W] [Nonempty W] [StandardBorelSpace X]
    {S : Mixing.System G W} {T : Mixing.System G X} {R : Mixing.System G Y}

/-- Lemma 5.7 with the component label taken on an extension.
The invariant ergodic projected laws of a partially rigid factor are
partially rigid, even if the label does not descend to that factor. -/
theorem projected_partial (F : FactorMap S R) (hfix : ∀ g, R.act g = id)
    (H : FactorMap S T) {a : ℝ} (ha : 0 < a) (hseq : PartialRigiditySequence T a) :
    ∀ᵐ y ∂R.measure, ∀ V : Mixing.System G X, V.act = T.act →
      V.measure = (F.conditionalKernel y).map H.toFun → V.IsErgodic →
      PartialRigiditySequence V (a/4) := by
  obtain ⟨p,hp,hr⟩ := partialRigidityUltrafilter_of_sequence T hseq
  obtain ⟨q,hq⟩ := S.exists_limitCoupling p
  obtain ⟨e,he⟩ := exists_injective_nat G
  have : (cofinite : Filter G).IsCountablyGenerated := by
    rw [← he.comap_cofinite_eq,Nat.cofinite_eq_atTop]
    infer_instance
  obtain ⟨g,hg,hl⟩ := Flow.graph_limit_sequence S hq cofinite hp
  obtain ⟨f,hf,hi⟩ := measurable_injection_nat_bool_of_countablySeparated X
  have hu (n : ℕ) := projected_returns F hfix H hq ha hr hl (prefix_measurable hf n)
  filter_upwards [ae_all_iff.mpr hu] with y hy
  intro V hact hμ hV
  apply component_partial hf hi hV hg (by positivity)
  intro n N
  obtain ⟨j,hj,hret⟩ := hy n N
  refine ⟨j,hj,?_⟩
  rw [hμ,measureReal_def,Measure.map_apply H.preserves.measurable
    (sameCell_measurable V (prefix_measurable hf n) _)]
  have hx : H.toFun ⁻¹' sameCell V (prefixCode f n) (g j) =
      sameCell S (prefixCode f n ∘ H.toFun) (g j) := by
    ext w
    simp only [sameCell,mem_preimage,mem_ofPred_eq,Function.comp_apply,hact]
    rw [show H.toFun (S.act (g j) w) = T.act (g j) (H.toFun w) from
      congrFun (H.equivariant _) w]
  rw [hx]
  exact hret

end LightMixing.Components
end
end

/-! ## LightMixing.ExamplesErgodicProposition -/

section
noncomputable section
namespace LightMixing.Components
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open LightMixing.Flow

variable {G X Y Z : Type*} [CommGroup G] [Countable G]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z]
    [Nonempty X] [Nonempty Y] [Nonempty Z]
    {U : Mixing.System G X} {R : Mixing.System G Y} {T : Mixing.System G Z}

local notation "W" => ((X × Y) × Z)


/-- Proposition 5.11. It suffices that Z is ergodic, has no partial
rigidity sequence, and has the finite-extension alternative against
ergodic systems on the joint XY space. No ergodicity is assumed of
X, Y, their joining or the final joining with Z. -/
theorem proposition5_11 (hT : T.IsErgodic)
    (hn : ∀ a, 0 < a → ¬ PartialRigiditySequence T a)
    (hfe : ∀ V : Mixing.System G (X × Y), FiniteExtensionAlternative T V)
    {a : ℝ} (ha : 0 < a) (hseq : PartialRigiditySequence U a)
    (hyz : Mixing.Disjoint R T) {ξ : Measure (X × Y)} (hXY : IsJoining U R ξ) :
    Mixing.Disjoint hXY.system T := by
  intro μ h
  have := h.probability
  obtain ⟨C,hc,L,F,hfix,he⟩ := exists_ergodic_factor h.system
  let K := F.conditionalKernel
  let v : W → Y × Z := Prod.map Prod.snd id
  have hv : Measurable v := measurable_snd.prodMap measurable_id
  let H := K.map v
  have : IsMarkovKernel H := Kernel.IsMarkovKernel.map _ hv
  let I : FactorMap T T := ⟨id,MeasurePreserving.id _,fun _ ↦ rfl⟩
  have hμ : K ∘ₘ L.measure = μ := F.comp_conditionalKernel
  have havg : H ∘ₘ L.measure = R.measure.prod T.measure := by
    unfold H
    rw [← Measure.map_comp _ _ hv,hμ]
    exact hyz _ (h.map hXY.sndFactor I)
  have hinv (g : G) :
      ∀ᵐ y ∂L.measure, MeasurePreserving (R.prodAct T g) (H y) (H y) := by
    filter_upwards [he] with y hy
    obtain ⟨hInv,_⟩ := hy
    have hm : Measurable (R.prodAct T g) :=
      (R.preserves g).measurable.prodMap (T.preserves g).measurable
    refine ⟨hm,?_⟩
    unfold H
    rw [Kernel.map_apply _ hv,Measure.map_map hm hv]
    have hact : R.prodAct T g ∘ v = v ∘ h.system.act g := rfl
    rw [hact,← Measure.map_map hv (hInv g).measurable]
    exact congrArg (fun m ↦ Measure.map v m) (hInv g).map_eq
  have hY := ae_product_of_disjoint H hyz hT L.measure havg hinv
  have hP := projected_partial F hfix (hXY.fstFactor.comp h.fstFactor) ha hseq
  have hEq : ∀ᵐ y ∂L.measure, K y = (K.fst ×ₖ Kernel.const _ T.measure) y := by
    filter_upwards [he,hY,hP] with y h1 h2 h3
    obtain ⟨hInv,herg⟩ := h1
    unfold H at h2
    rw [Kernel.map_apply _ hv] at h2
    rw [Kernel.prod_apply,Kernel.fst_apply,Kernel.const_apply]
    exact product_component hT hn hfe hXY h _ hInv herg h2
      (by positivity : 0 < a/4) h3
  have hh := Measure.comp_congr hEq
  rw [integrate_product K L.measure T.measure,hμ] at hh
  have hf : μ.fst = ξ := h.fst.map_eq
  rw [hf] at hh
  exact hh

end LightMixing.Components
end
end
