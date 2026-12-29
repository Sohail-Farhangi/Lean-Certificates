module

public import LightMixing.GroupSupport
public import LightMixing.MildExample
public import LightMixing.ReplacementJoining
public import LightMixing.SignConjugates
public import LightMixing.SupportDegreeBound

@[expose] public section

/-! ## LightMixing.DegreeDomination -/

/-! # Partial rigidity and domination of the diagonal measure -/

section

open MeasureTheory MeasureTheory.Measure MeasurableSpace Filter Set Mixing
open scoped Mixing Topology Classical ENNReal

namespace LightMixing

variable {G X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- A lower bound on squares extends to domination of the diagonal.
Approximate equality by equality of finite labels under the coupling. -/
theorem diagonal_domination {μ : Measure X} [IsFiniteMeasure μ]
    {q : Measure (X × X)} [IsFiniteMeasure q] {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ A : Set X, MeasurableSet A → a * μ.real A ≤ q.real (A ×ˢ A)) :
    ENNReal.ofReal a • μ.map (fun x ↦ (x,x)) ≤ q := by
  apply Measure.le_iff.mpr
  intro C hC
  let A := (fun x : X ↦ (x,x)) ⁻¹' C
  have hm : MeasurableSet A := (measurable_id.prodMk measurable_id) hC
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (show Measurable (fun x : X ↦ (x,x)) from measurable_id.prodMk measurable_id) hC,
    ← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (measure_ne_top _ _),ENNReal.toReal_mul,ENNReal.toReal_ofReal ha]
  change a * μ.real A ≤ q.real C
  by_contra! hn
  obtain ⟨m,u,hu,hbad⟩ := anchor_separating_prefix q
    (s := fun _ ↦ ()) (fun i ↦ measurable_const (measurableSet_singleton i))
    measurable_id (fun _ _ _ he ↦ he) (sub_pos.mpr hn)
  let P := fun i ↦ A ∩ u ⁻¹' {i}
  have hP (i) : MeasurableSet (P i) := hm.inter (hu (measurableSet_singleton _))
  have hd : Pairwise (fun i j ↦ Disjoint (P i) (P j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx hy ↦ hij ((show u x = i from hx.2).symm.trans hy.2)
  have he : μ.real A = ∑ i, μ.real (P i) := by
    rw [← measureReal_iUnion_fintype hd hP (fun i ↦ measure_ne_top μ _)]
    congr 1
    ext x
    simp [P]
  have hd' : Pairwise (fun i j ↦ Disjoint (P i ×ˢ P i) (P j ×ˢ P j)) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun _ hx hy ↦ Set.disjoint_left.mp (hd hij) hx.1 hy.1
  have hl : a * μ.real A ≤ q.real (⋃ i, P i ×ˢ P i) := by
    rw [he,Finset.mul_sum,measureReal_iUnion_fintype hd' (fun i ↦ (hP i).prod (hP i))
      (fun _ ↦ measure_ne_top _ _)]
    exact Finset.sum_le_sum fun i _ ↦ h _ (hP i)
  let bad := {w : X × X | ((),u w.1) = ((),u w.2) ∧ w.1 ≠ w.2}
  have hs : (⋃ i, P i ×ˢ P i) ⊆ C ∪ bad := by
    rintro ⟨x,y⟩ hz
    obtain ⟨i,hx,hy⟩ := mem_iUnion.mp hz
    by_cases hxy : x = y
    · subst y
      exact Or.inl hx.1
    exact Or.inr ⟨congrArg (Prod.mk ()) ((show u x = i from hx.2).trans
      (show u y = i from hy.2).symm),hxy⟩
  have hu' := hl.trans ((measureReal_mono hs).trans (measureReal_union_le C bad))
  change q.real bad < _ at hbad
  linarith

variable [CommGroup G] [Countable G] {S : Mixing.System G X}

/-- The single common sequence formulation is equivalent, with the same
constant, to a weak limit dominating the diagonal coupling. -/
theorem partialRigiditySequence_iff_diagonal {a : ℝ} (ha : 0 ≤ a) :
    PartialRigiditySequence S a ↔
      ∃ p ∈ freeUltrafilters G, ∃ q, S.LimitCoupling p q ∧
        ENNReal.ofReal a • S.measure.map (fun x ↦ (x,x)) ≤ q := by
  constructor
  · rintro ⟨g,hg,h⟩
    let u : Ultrafilter ℕ := Ultrafilter.of atTop
    have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    let p := u.map g
    have ht : Tendsto g (u : Filter ℕ) (p : Filter G) := le_rfl
    obtain ⟨q,hq⟩ := S.exists_limitCoupling p
    let _ := hq.joining.probability
    refine ⟨p,(Filter.map_mono hu).trans hg,q,hq,diagonal_domination ha ?_⟩
    intro A hA
    refine (h A hA).trans (liminf_le_of_le
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ measureReal_nonneg)) ?_)
    exact fun _ hb ↦ ge_of_tendsto ((hq.real_limit hA hA).comp ht) (hb.filter_mono hu)
  rintro ⟨p,hp,q,hq,h⟩
  let _ := hq.joining.probability
  apply partialRigiditySequence_of_ultrafilter hp ha
  intro A hA
  refine ⟨_,hq.real_limit hA hA,?_⟩
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) (h (A ×ˢ A))
  rw [Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (show Measurable (fun x : X ↦ (x,x)) from measurable_id.prodMk measurable_id) (hA.prod hA),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha,show (fun x : X ↦ (x,x)) ⁻¹' (A ×ˢ A) = A by ext; simp] at ht
  exact ht

end LightMixing
end

/-! ## LightMixing.DegreeGroup -/

/-! # Proposition 4.1 for arbitrary countable groups -/

section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing ENNReal ProbabilityTheory Topology

namespace LightMixing

variable {G X Y ι : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]
    {T : Mixing.System G X} {U : Mixing.System G Y}

/-- A model of the support factor (or a larger factor) records the positive sets of all
escaping event limits. We use rectangle tests, without requiring a commuting action. -/
def RecordsEscapingSupports (T : Mixing.System G X) (π : X → Y) : Prop :=
  ∀ (g : ℕ → G), Tendsto g atTop cofinite → ∀ A : Set X, MeasurableSet A →
    ∀ f : X → ℝ, Integrable f T.measure →
      (∀ B : Set X, MeasurableSet B →
        Tendsto (fun n ↦ T.measure.real (B ∩ T.act (g n) ⁻¹' A)) atTop
          (𝓝 (∫ x in B, f x ∂T.measure))) →
      ∃ C : Set Y, MeasurableSet C ∧ ∀ᵐ x ∂T.measure, 0 < f x ↔ π x ∈ C

variable [Fintype ι]

theorem RecordsEscapingSupports.finite {π : X → Y} (h : RecordsEscapingSupports T π)
    {g : ℕ → G} (hg : Tendsto g atTop cofinite) (w : ι → ℝ) (S : ι → X ≃ᵐ X)
    (hlim : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n ↦ T.measure.real (A ∩ T.act (g n) ⁻¹' B)) atTop
        (𝓝 (∑ i, w i * T.measure.real (A ∩ S i ⁻¹' B)))) :
    RecordsFiniteSupports T.measure π w S := by
  intro A hA
  have hmeas (i : ι) : MeasurableSet (S i ⁻¹' A) := (S i).measurable hA
  have hpre (i : ι) (x : X) :
      A.indicator (fun _ ↦ (1 : ℝ)) (S i x) =
        (S i ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) x := by
    by_cases h' : S i x ∈ A <;> simp [Set.indicator, h']
  simp_rw [hpre]
  let f : ι → X → ℝ := fun i x ↦ w i * (S i ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) x
  have hf : ∀ i, Integrable (f i) T.measure := fun i ↦
    ((integrable_const _).indicator (hmeas i)).const_mul _
  apply h _ hg A hA (fun x ↦ ∑ i, f i x) (integrable_finsetSum _ fun i _ ↦ hf i)
  intro B hB
  rw [integral_finsetSum _ (fun i _ ↦ (hf i).integrableOn)]
  simp only [f, integral_const_mul, setIntegral_indicator (hmeas _), setIntegral_const,
    smul_eq_mul, mul_one]
  exact hlim _ _ hB hA

variable [Countable G] [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y] [Nonempty ι]

/-- Proposition 4.1 in the sequence formulation, valid without commutativity.
The hypotheses on the weak limit test its coefficients on measurable rectangles. -/
theorem proposition4_1_group (F : FactorMap T U) (hF : RecordsEscapingSupports T F.toFun)
    {g : ℕ → G} (hg : Tendsto g atTop cofinite)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (S : ι → X ≃ᵐ X) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n ↦ T.measure.real (A ∩ T.act (g n) ⁻¹' B)) atTop
        (𝓝 (∑ i, w i * T.measure.real (A ∩ S i ⁻¹' B)))) :
    ((1 : ℝ) / Fintype.card ι ≤ ∑ i, w i ^ 2) ∧
    PartialRigiditySequence T (∑ i, w i ^ 2) ∧
    (∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card ≤ Fintype.card ι ∧
      (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
      ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (s.card : ℝ≥0∞)⁻¹) ∧
    (T.IsErgodic → ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card ι ∧
      ∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card = n ∧ (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
        ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (n : ℝ≥0∞)⁻¹) := by
  obtain ⟨p,hp⟩ := exists_ultrafilter_le (Filter.map g atTop)
  have hu : FiniteRectangleLimit T p w (fun i ↦ S i) := by
    intro A B hA hB
    apply Tendsto.mono_left _ hp
    exact Filter.tendsto_map'_iff.mpr (hlim _ _ hA hB)
  have hr := hF.finite hg w S hlim
  exact ⟨degree_weight_bound w hw1, hu.partialRigiditySequence (hp.trans hg) hw hS,
    hr.conditional_degree F hw hS, hr.ergodic_degree F hw hS⟩

end LightMixing
end

/-! ## LightMixing.GroupDegreeDiagonal -/

/-! # Partial rigidity as diagonal domination without commutativity -/

section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing ENNReal ProbabilityTheory Topology

namespace LightMixing


variable {G X : Type*} [Group G] [MeasurableSpace X] {T : Mixing.System G X}

/-- A graph limit for a general group has the two required marginals.
Diagonal action invariance is deliberately absent, since an individual
Koopman operator need not commute with the action. -/
structure GroupLimitCoupling (T : Mixing.System G X) (p : Ultrafilter G)
    (q : Measure (X × X)) : Prop where
  fst : q.fst = T.measure
  snd : q.snd = T.measure
  limit : ∀ A B, MeasurableSet A → MeasurableSet B →
    Tendsto (fun g ↦ T.measure (A ∩ T.act g ⁻¹' B)) (p : Filter G) (𝓝 (q (A ×ˢ B)))

namespace GroupLimitCoupling

variable {p : Ultrafilter G} {q : Measure (X × X)} (h : GroupLimitCoupling T p q)
include h

theorem probability : IsProbabilityMeasure q :=
  ⟨by rw [← Measure.fst_univ,h.fst,measure_univ]⟩

theorem real_limit {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun g ↦ T.measure.real (A ∩ T.act g ⁻¹' B)) (p : Filter G)
      (𝓝 (q.real (A ×ˢ B))) := by
  have := h.probability
  exact (ENNReal.tendsto_toReal (measure_ne_top q _)).comp (h.limit _ _ hA hB)

theorem real_rect {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    q.real (A ×ˢ B) = (inner ℂ (groupIndicator T hA)
      (T.groupLimit p (groupIndicator T hB))).re := by
  rw [← T.setIntegral_groupEvent p hA hB]
  exact tendsto_nhds_unique (h.real_limit hA hB) (T.tendsto_groupEvent p hA hB)

end GroupLimitCoupling

variable [StandardBorelSpace X]

theorem exists_groupLimitCoupling (S : Mixing.System G X) (p : Ultrafilter G) :
    ∃ q, GroupLimitCoupling S p q := by
  let r (g : G) := S.measure.map fun x ↦ (x,S.act g x)
  have hm (g : G) : Measurable (fun x ↦ (x,S.act g x)) :=
    measurable_id.prodMk (S.preserves g).measurable
  have hf (g : G) : (r g).fst = S.measure := by
    unfold r
    rw [Measure.fst,Measure.map_map measurable_fst (hm g)]
    exact Measure.map_id
  have hs (g : G) : (r g).snd = S.measure := by
    unfold r
    rw [Measure.snd,Measure.map_map measurable_snd (hm g)]
    exact (S.preserves g).map_eq
  obtain ⟨q,hf',hs',ht⟩ := Coupling.exists_rect_limit p r hf hs
  refine ⟨q,hf',hs',?_⟩
  intro A B hA hB
  have he (g : G) : r g (A ×ˢ B) = S.measure (A ∩ S.act g ⁻¹' B) :=
    Measure.map_apply (hm g) (hA.prod hB)
  simpa only [he] using ht A B hA hB

variable [Countable G] {S : Mixing.System G X}


/-- The single common sequence formulation is equivalent, with the same
constant, to a weak limit dominating the diagonal coupling. -/
theorem partialRigiditySequence_iff_group_diagonal {a : ℝ} (ha : 0 ≤ a) :
    PartialRigiditySequence S a ↔
      ∃ p ∈ freeUltrafilters G, ∃ q, GroupLimitCoupling S p q ∧
        ENNReal.ofReal a • S.measure.map (fun x ↦ (x,x)) ≤ q := by
  constructor
  · rintro ⟨g,hg,h⟩
    let u : Ultrafilter ℕ := Ultrafilter.of atTop
    have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    let p := u.map g
    have ht : Tendsto g (u : Filter ℕ) (p : Filter G) := le_rfl
    obtain ⟨q,hq⟩ := exists_groupLimitCoupling S p
    let _ := hq.probability
    refine ⟨p,(Filter.map_mono hu).trans hg,q,hq,diagonal_domination ha ?_⟩
    intro A hA
    refine (h A hA).trans (liminf_le_of_le
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ measureReal_nonneg)) ?_)
    exact fun _ hb ↦ ge_of_tendsto ((hq.real_limit hA hA).comp ht) (hb.filter_mono hu)
  rintro ⟨p,hp,q,hq,h⟩
  let _ := hq.probability
  apply partialRigiditySequence_of_ultrafilter hp ha
  intro A hA
  refine ⟨_,hq.real_limit hA hA,?_⟩
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) (h (A ×ˢ A))
  rw [Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (show Measurable (fun x : X ↦ (x,x)) from measurable_id.prodMk measurable_id) (hA.prod hA),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha,show (fun x : X ↦ (x,x)) ⁻¹' (A ×ˢ A) = A by ext; simp] at ht
  exact ht

end LightMixing
end

/-! ## LightMixing.GroupDegreeModel -/

/-! # Escaping rectangle tests on the intrinsic support model for an arbitrary group -/

section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing ENNReal ProbabilityTheory Topology

namespace LightMixing


variable {G X Y ι : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]

/-- Even a limit on just one event agrees with the representative of that
event at any ultrafilter refining the escaping sequence. -/
theorem recordsEscapingSupports_of_group_support (T : Mixing.System G X)
    (π : X → Y)
    (hπ : ∀ A : Set X, MeasurableSet[T.groupSupports (freeUltrafilters G)] A →
      ∃ B : Set Y, MeasurableSet B ∧ A =ᵐ[T.measure] π ⁻¹' B) :
    RecordsEscapingSupports T π := by
  intro g hg A hA f hf ht
  obtain ⟨p,hp⟩ := exists_ultrafilter_le (Filter.map g atTop)
  have hfree : p ∈ freeUltrafilters G := hp.trans hg
  have he : f =ᵐ[T.measure] T.groupEvent p hA := by
    apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ ↦ hf.integrableOn)
      (fun _ _ _ ↦ (T.integrable_groupEvent p hA).integrableOn)
    intro B hB _
    have hB' : Tendsto (fun k ↦ T.measure.real (B ∩ T.act k ⁻¹' A)) (Filter.map g atTop)
        (𝓝 (∫ x in B, f x ∂T.measure)) := Filter.tendsto_map'_iff.mpr (ht B hB)
    exact tendsto_nhds_unique (hB'.mono_left hp) (T.tendsto_groupEvent p hB hA)
  obtain ⟨B,hB,h⟩ := hπ _ (T.groupSupports_measurableSet_pos _ hfree hA)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventuallyEqSet_iff.mp h,he] with x hx hfx
  rw [hfx]
  exact hx

variable [Countable G] [StandardBorelSpace X] [Nonempty X] [Fintype ι]

/-- The canonical support factor, with all its conditional probabilities,
for an arbitrary countable group. Input convergence is tested on rectangles. -/
theorem degree_on_group_support_rectangles (T : Mixing.System G X)
    {g : ℕ → G} (hg : Tendsto g atTop cofinite)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (S : ι → X ≃ᵐ X) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n ↦ T.measure.real (A ∩ T.act (g n) ⁻¹' B)) atTop
        (𝓝 (∑ i, w i * T.measure.real (A ∩ S i ⁻¹' B)))) :
    ((1 : ℝ) / Fintype.card ι ≤ ∑ i, w i ^ 2) ∧
    PartialRigiditySequence T (∑ i, w i ^ 2) ∧
    ∃ (U : Mixing.System G (G × ℕ → ℂ)) (F : FactorMap T U),
      U.GroupGenerated (freeUltrafilters G) ∧
      @Measurable X _ (T.groupSupports (freeUltrafilters G)) _ F.toFun ∧
      (∀ A : Set X, MeasurableSet[T.groupSupports (freeUltrafilters G)] A →
        ∃ B, MeasurableSet B ∧ A =ᵐ[T.measure] F.toFun ⁻¹' B) ∧
      (∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card ≤ Fintype.card ι ∧
        (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
        ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (s.card : ℝ≥0∞)⁻¹) ∧
      (T.IsErgodic → ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card ι ∧
        ∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card = n ∧ (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
          ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (n : ℝ≥0∞)⁻¹) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by finiteness⟩
  obtain ⟨i,_⟩ := Finset.nonempty_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have : Nonempty ι := ⟨i⟩
  obtain ⟨U,F,hg',hm,hF⟩ := T.exists_standard_groupSupport (freeUltrafilters G)
    (free_conjugationStable G)
  have hr := recordsEscapingSupports_of_group_support T F.toFun hF
  obtain ⟨hb,hrig,hs,he⟩ := proposition4_1_group F hr hg w hw hw1 S hS hlim
  exact ⟨hb,hrig,U,F,hg',hm,hF,hs,he⟩

end LightMixing
end

/-! ## LightMixing.GroupDegreeOperator -/

/-! # The support degree bound at any escaping operator limit for arbitrary groups -/

section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing ENNReal ProbabilityTheory Topology

namespace LightMixing


variable {G X Y ι : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]

theorem finiteRectangleLimit_of_groupLimit (T : Mixing.System G X) (p : Ultrafilter G)
    (w : ι → ℝ) (S : ι → X → X) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ f, T.groupLimit p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f) :
    FiniteRectangleLimit T p w S := by
  intro A B hA hB
  have hc := (Complex.continuous_re.tendsto _).comp
    (T.groupLimit_coeff p (groupIndicator T hA) (groupIndicator T hB))
  simp only [Function.comp_def, forwardUnitary_event_coeff, Complex.ofReal_re, hlim, inner_sum,
    Complex.re_sum] at hc
  have he (i : ι) :
      (inner ℂ (groupIndicator T hA)
        (w i • Lp.compMeasurePreserving (S i) (hS i) (groupIndicator T hB))).re =
        w i * T.measure.real (A ∩ S i ⁻¹' B) := by
    rw [inner_smul_right_eq_smul, groupIndicator, groupIndicator,
      Lp.indicatorConstLp_compMeasurePreserving, L2.inner_indicatorConstLp_one_indicatorConstLp_one,
      Complex.smul_re]
    rfl
  simp only [he] at hc
  exact hc


theorem recordsFiniteSupports_of_groupLimit (S : Mixing.System G X)
    (P : Set (Ultrafilter G)) {p : Ultrafilter G} (hp : p ∈ P)
    (w : ι → ℝ) (V : ι → X ≃ᵐ X) (hV : ∀ i, MeasurePreserving (V i) S.measure S.measure)
    (hlim : ∀ f, S.groupLimit p f =
      ∑ i, w i • Lp.compMeasurePreserving (V i) (hV i) f)
    (π : X → Y)
    (hπ : ∀ A : Set X, MeasurableSet[S.groupSupports P] A →
      ∃ B : Set Y, MeasurableSet B ∧ A =ᵐ[S.measure] π ⁻¹' B) :
    RecordsFiniteSupports S.measure π w V := by
  intro A hA
  obtain ⟨B,hB,he⟩ := hπ _ (S.groupSupports_measurableSet_pos P hp hA)
  refine ⟨B,hB,?_⟩
  have h : S.groupEvent p hA =ᵐ[S.measure] (fun x ↦
      ∑ i, w i * A.indicator (fun _ ↦ (1 : ℝ)) (V i x)) := by
    unfold Mixing.System.groupEvent
    simp only [hlim]
    exact polynomial_indicator_ae Finset.univ w (fun i ↦ V i) hV hA
  filter_upwards [h,
    eventuallyEqSet_iff.mp he] with x hx he'
  change 0 < S.groupEvent p hA x ↔ π x ∈ B at he'
  rwa [hx] at he'


variable [Countable G] [StandardBorelSpace X] [Nonempty X]

/-- Proposition 4.1 on the actual support factor, for a finite sum in
the escaping operator closure of an arbitrary countable group action. -/
theorem degree_on_group_support (T : Mixing.System G X)
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (S : ι → X ≃ᵐ X) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ f, T.groupLimit p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f) :
    ((1 : ℝ) / Fintype.card ι ≤ ∑ i, w i ^ 2) ∧
    PartialRigiditySequence T (∑ i, w i ^ 2) ∧
    ∃ (U : Mixing.System G (G × ℕ → ℂ)) (F : FactorMap T U),
      U.GroupGenerated (freeUltrafilters G) ∧
      @Measurable X _ (T.groupSupports (freeUltrafilters G)) _ F.toFun ∧
      (∀ A : Set X, MeasurableSet[T.groupSupports (freeUltrafilters G)] A →
        ∃ B, MeasurableSet B ∧ A =ᵐ[T.measure] F.toFun ⁻¹' B) ∧
      (∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card ≤ Fintype.card ι ∧
        (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
        ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (s.card : ℝ≥0∞)⁻¹) ∧
      (T.IsErgodic → ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card ι ∧
        ∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card = n ∧ (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
          ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (n : ℝ≥0∞)⁻¹) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by finiteness⟩
  obtain ⟨i,_⟩ := Finset.nonempty_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have : Nonempty ι := ⟨i⟩
  obtain ⟨U,F,hg,hm,hF⟩ := T.exists_standard_groupSupport (freeUltrafilters G)
    (free_conjugationStable G)
  have hr := recordsFiniteSupports_of_groupLimit T _ hp w S hS hlim F.toFun hF
  have hl := finiteRectangleLimit_of_groupLimit T p w (fun i ↦ S i) hS hlim
  exact ⟨degree_weight_bound w hw1,hl.partialRigiditySequence hp hw hS,U,F,hg,hm,hF,
    hr.conditional_degree F hw hS,hr.ergodic_degree F hw hS⟩

end LightMixing
end

/-! ## LightMixing.GroupDegree -/

/-! # Proposition 4.1 for the support factor of a countable group action -/

section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing ENNReal ProbabilityTheory Topology

namespace LightMixing


variable {G X ι : Type*} [Group G] [Countable G] [MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [Fintype ι]

/-- Proposition 4.1 with an escaping sequence converging weakly to the
finite sum. The factor, the sequence witnessing partial rigidity and
the coupling dominating the diagonal are all constructed. -/
theorem proposition4_1_nonabelian (T : Mixing.System G X)
    {g : ℕ → G} (hg : Tendsto g atTop cofinite)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (S : ι → X ≃ᵐ X) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ u v : Lp ℂ 2 T.measure,
      Tendsto (fun n ↦ inner ℂ u (T.forwardUnitary (g n) v)) atTop
        (𝓝 (inner ℂ u (∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) v)))) :
    ((1 : ℝ) / Fintype.card ι ≤ ∑ i, w i ^ 2) ∧
    PartialRigiditySequence T (∑ i, w i ^ 2) ∧
    (∃ p ∈ freeUltrafilters G, ∃ q, GroupLimitCoupling T p q ∧
      ENNReal.ofReal (∑ i, w i ^ 2) • T.measure.map (fun x ↦ (x,x)) ≤ q) ∧
    ∃ (U : Mixing.System G (G × ℕ → ℂ)) (F : FactorMap T U),
      U.GroupGenerated (freeUltrafilters G) ∧
      @Measurable X _ (T.groupSupports (freeUltrafilters G)) _ F.toFun ∧
      (∀ A : Set X, MeasurableSet[T.groupSupports (freeUltrafilters G)] A →
        ∃ B, MeasurableSet B ∧ A =ᵐ[T.measure] F.toFun ⁻¹' B) ∧
      (∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card ≤ Fintype.card ι ∧
        (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
        ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (s.card : ℝ≥0∞)⁻¹) ∧
      (T.IsErgodic → ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card ι ∧
        ∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card = n ∧ (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
          ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (n : ℝ≥0∞)⁻¹) := by
  obtain ⟨p,hp⟩ := exists_ultrafilter_le (Filter.map g atTop)
  have he (v : Lp ℂ 2 T.measure) :
      T.groupLimit p v = ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) v := by
    apply ext_inner_left ℂ
    intro u
    apply tendsto_nhds_unique (T.groupLimit_coeff p u v)
    apply Tendsto.mono_left _ hp
    exact Filter.tendsto_map'_iff.mpr (hlim u v)
  obtain ⟨hb,hr,hF⟩ := degree_on_group_support T (hp.trans hg) w hw hw1 S hS he
  have ha : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨hb,hr,(partialRigiditySequence_iff_group_diagonal ha).mp hr,hF⟩

end LightMixing
end
