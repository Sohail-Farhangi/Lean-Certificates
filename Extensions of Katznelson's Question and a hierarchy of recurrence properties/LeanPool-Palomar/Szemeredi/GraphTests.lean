module
public import Szemeredi.SeedModel
public import Szemeredi.Backward
public import Szemeredi.Admissible

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph

/-! # Graph limits and tests on whole faces

Each time has a law on a product of faces. The joint law may vary even
when every face marginal is fixed. We prove convergence of the tests on
the Boolean algebra of measurable rectangles. The proof uses regularity
only on the individual marginals.
-/

variable {I X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : I → ProbabilityMeasure X}

/-- Uniform approximation from inside by closed subsets at every time. -/
def Inner (μ : I → ProbabilityMeasure X) (A : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K ⊆ A, IsClosed K ∧ ∀ i, (μ i : Measure X).real (A \ K) < ε

structure Test (μ : I → ProbabilityMeasure X) (A : Set X) : Prop where
  measurable : MeasurableSet A
  inside : Inner μ A
  outside : Inner μ Aᶜ

variable {A B : Set X}

theorem Inner.inter (ha : Inner μ A) (hb : Inner μ B) : Inner μ (A ∩ B) := by
  intro ε he
  obtain ⟨C,hC,hc,h1⟩ := ha _ (half_pos he)
  obtain ⟨D,hD,hd,h2⟩ := hb _ (half_pos he)
  refine ⟨C ∩ D,inter_subset_inter hC hD,hc.inter hd,fun i => ?_⟩
  have hs : (A ∩ B) \ (C ∩ D) ⊆ (A \ C) ∪ (B \ D) := by
    intro x hx
    simp only [Set.mem_sdiff,mem_union,mem_inter_iff] at hx ⊢
    tauto
  apply lt_of_le_of_lt ((measureReal_mono hs).trans (measureReal_union_le _ _))
  linarith [h1 i,h2 i]

theorem Inner.union (ha : Inner μ A) (hb : Inner μ B) : Inner μ (A ∪ B) := by
  intro ε he
  obtain ⟨C,hC,hc,h1⟩ := ha _ (half_pos he)
  obtain ⟨D,hD,hd,h2⟩ := hb _ (half_pos he)
  refine ⟨C ∪ D,union_subset_union hC hD,hc.union hd,fun i => ?_⟩
  have hs : (A ∪ B) \ (C ∪ D) ⊆ (A \ C) ∪ (B \ D) := by
    intro x hx
    simp only [Set.mem_sdiff,mem_union] at hx ⊢
    tauto
  apply lt_of_le_of_lt ((measureReal_mono hs).trans (measureReal_union_le _ _))
  linarith [h1 i,h2 i]

theorem Test.inter (ha : Test μ A) (hb : Test μ B) : Test μ (A ∩ B) :=
  ⟨ha.measurable.inter hb.measurable,ha.inside.inter hb.inside,
    by rw [compl_inter]; exact ha.outside.union hb.outside⟩

theorem Test.compl (ha : Test μ A) : Test μ Aᶜ :=
  ⟨ha.measurable.compl,ha.outside,by simpa using ha.inside⟩

theorem Test.union (ha : Test μ A) (hb : Test μ B) : Test μ (A ∪ B) :=
  ⟨ha.measurable.union hb.measurable,ha.inside.union hb.inside,
    by rw [compl_union]; exact ha.outside.inter hb.outside⟩

theorem Inner.closed (μ : I → ProbabilityMeasure X) (ha : IsClosed A) : Inner μ A :=
  fun _ he => ⟨A,Subset.rfl,ha,fun _ => by simpa using he⟩

variable [BorelSpace X]
theorem Test.clopen (μ : I → ProbabilityMeasure X) (ha : IsClopen A) : Test μ A :=
  ⟨ha.isClosed.measurableSet, .closed _ ha.isClosed,.closed _ ha.isOpen.isClosed_compl⟩

theorem Test.biInter {J : Type*} (F : Finset J) {E : J → Set X}
    (h : ∀ j ∈ F, Test μ (E j)) : Test μ (⋂ j ∈ F, E j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (Test.clopen μ isClopen_univ)
  | @insert a F ha ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self _ _)).inter (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

variable [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y]
  [SecondCountableTopology Y] {g : X → Y} {ν : ProbabilityMeasure Y}

omit [BorelSpace X] in
theorem Inner.marginal (hg : Continuous g)
    (hp : ∀ i, MeasurePreserving g (μ i : Measure X) (ν : Measure Y))
    {D : Set Y} (hd : MeasurableSet D) : Inner μ (g ⁻¹' D) := by
  intro ε he
  obtain ⟨K,hk,hc,hm⟩ := hd.exists_isClosed_sdiff_lt
    (measure_ne_top (ν : Measure Y) _) (ENNReal.ofReal_pos.mpr he).ne'
  refine ⟨g ⁻¹' K,preimage_mono hk,hc.preimage hg,fun i => ?_⟩
  rw [← preimage_sdiff, (hp i).measureReal_preimage
    (hd.diff hc.measurableSet).nullMeasurableSet]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hm

theorem Test.marginal (hg : Continuous g)
    (hp : ∀ i, MeasurePreserving g (μ i : Measure X) (ν : Measure Y))
    {D : Set Y} (hd : MeasurableSet D) : Test μ (g ⁻¹' D) :=
  ⟨hd.preimage hg.measurable, .marginal hg hp hd,.marginal hg hp hd.compl⟩

variable [MetrizableSpace X] {L : Filter I} {ρ : ProbabilityMeasure X}

theorem Inner.eventually_lt (ht : Tendsto μ L (𝓝 ρ)) (ha : Inner μ A)
    {b : ℝ} (hb : (ρ : Measure X).real A < b) :
    ∀ᶠ i in L, (μ i : Measure X).real A < b := by
  obtain ⟨c,hc,hb⟩ := exists_between hb
  obtain ⟨K,hk,hcl,he⟩ := ha (b-c) (by linarith)
  have hK := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hcl
  have hlt : (ρ : Measure X) K < ENNReal.ofReal c :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr
      ((measureReal_mono hk).trans_lt hc)
  filter_upwards [eventually_lt_of_limsup_lt (hK.trans_lt hlt)] with i hi
  have h1 : (μ i : Measure X).real K < c :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hi
  have h2 : A ⊆ K ∪ (A \ K) := by intro x hx; simp; tauto
  apply lt_of_le_of_lt ((measureReal_mono h2).trans (measureReal_union_le _ _))
  linarith [he i]

theorem Test.tendsto (ht : Tendsto μ L (𝓝 ρ)) (ha : Test μ A) :
    Tendsto (fun i => (μ i : Measure X).real A) L (𝓝 ((ρ : Measure X).real A)) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun _ hb => ha.inside.eventually_lt ht hb⟩
  have h : (ρ : Measure X).real Aᶜ < 1-b := by
    rw [probReal_compl_eq_one_sub ha.measurable]
    linarith
  filter_upwards [ha.outside.eventually_lt ht h] with i hi
  rw [probReal_compl_eq_one_sub ha.measurable] at hi
  linarith

theorem clopen_tendsto (ht : Tendsto μ L (𝓝 ρ)) (ha : IsClopen A) :
    Tendsto (fun i => (μ i : Measure X).real A) L (𝓝 ((ρ : Measure X).real A)) :=
  (Test.clopen μ ha).tendsto ht


variable [CompactSpace X]

def limit (p : Ultrafilter I) (μ : I → ProbabilityMeasure X) : ProbabilityMeasure X :=
  Ultrafilter.extend μ p

theorem limit_tendsto (p : Ultrafilter I) (μ : I → ProbabilityMeasure X) :
    Tendsto μ (p : Filter I) (𝓝 (limit p μ)) := by
  have h := (ultrafilter_extend_eq_iff (f := μ) (b := p)).mp rfl
  rwa [Ultrafilter.coe_map] at h

omit [SecondCountableTopology Y] in
theorem limit_fixed (p : Ultrafilter I) (hg : Continuous g)
    (hp : ∀ i, MeasurePreserving g (μ i : Measure X) (ν : Measure Y)) :
    MeasurePreserving g (limit p μ : Measure X) (ν : Measure Y) := by
  have ht := (ProbabilityMeasure.continuous_map hg).continuousAt.tendsto.comp (limit_tendsto p μ)
  have fixed : (fun i => (μ i).map g) = fun _ => ν :=
    funext fun i => ProbabilityMeasure.toMeasure_injective (hp i).map_eq
  have he : (limit p μ).map g = ν := tendsto_nhds_unique ht (by
    change Tendsto (fun i => (μ i).map g) _ _
    rw [fixed]
    exact tendsto_const_nhds)
  exact ⟨hg.measurable,congrArg ProbabilityMeasure.toMeasure he⟩

end Szemeredi.Graph
