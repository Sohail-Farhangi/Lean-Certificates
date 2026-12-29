module

public import LightMixing.ReplacementJoining
public import LightMixing.SupportFactors
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mixing.FMZDisintegration
public import Mixing.FMZGeneration

@[expose] public section

/-! ## LightMixing.Sampling -/

/-! # Event formulation of the conditional sampling step -/

section
noncomputable section
open MeasureTheory Set Filter LightMixing.Coupling
open scoped Topology ENNReal
namespace Mixing
variable {G V X W Z : Type*} [CommGroup G] [MeasurableSpace V] [MeasurableSpace X]
  [MeasurableSpace W] [MeasurableSpace Z] {L : System G V} {S : System G X}
  {R : System G W} {T : System G Z} {p : Ultrafilter G} {q Q : Measure (X × X)}

theorem independent_iff_rect (K : FactorMap L R) (H : FactorMap L T) :
    IndependentFactors K H ↔ ∀ C B, MeasurableSet C → MeasurableSet B →
      L.measure ((K.toFun ⁻¹' C) ∩ (H.toFun ⁻¹' B)) = R.measure C * T.measure B := by
  have hm := K.preserves.measurable.prodMk H.preserves.measurable
  constructor
  · intro hi C B hC hB
    rw [← Measure.prod_prod,← show L.measure.map _ = _ from hi,
      Measure.map_apply hm (hC.prod hB)]
    rfl
  · intro h
    unfold IndependentFactors
    apply Measure.ext_prod
    intro C B hC hB
    rw [Measure.map_apply hm (hC.prod hB), Measure.prod_prod]
    exact h _ _ hC hB

theorem FactorMap.exists_conditional_event (E : FactorMap L S) (C : Set V) :
    ∃ u : X → ℝ≥0∞, Measurable u ∧ S.measure.withDensity u =
      (L.measure.restrict C).map E.toFun := by
  let m := (L.measure.restrict C).map E.toFun
  have hm : m ≪ S.measure := by
    rw [← E.preserves.map_eq]
    exact Measure.absolutelyContinuous_restrict.map E.preserves.measurable
  exact ⟨m.rnDeriv S.measure,Measure.measurable_rnDeriv _ _,Measure.withDensity_rnDeriv_eq _ _ hm⟩

theorem Replacement.independent_test [StandardBorelSpace V] [StandardBorelSpace W]
    [StandardBorelSpace Z] (F : FactorMap S T) (h : Replacement q Q F.toFun T.measure)
    (hq : S.LimitCoupling p q)
    (E : FactorMap L S) (K : FactorMap L R) (hi : IndependentFactors K (F.comp E))
    {C : Set W} (hC : MeasurableSet C)
    {u : X → ℝ≥0∞} (hu : Measurable u)
    (he : S.measure.withDensity u = (L.measure.restrict (K.toFun ⁻¹' C)).map E.toFun)
    {A : Set X} (hA : MeasurableSet A) {B : Set Z} (hB : MeasurableSet B) :
    (∫⁻ x in F.toFun ⁻¹' B, u x ∂column Q A) = (∫⁻ x, u x ∂column Q A) * T.measure B := by
  have ht := h.intertwine F hq E K hi hC hu he hA MeasurableSet.univ
  rw [preimage_univ,Measure.restrict_univ,measure_univ,one_mul] at ht
  rw [ht,mul_comm]
  exact h.intertwine F hq E K hi hC hu he hA hB

end Mixing
end
end

/-! ## LightMixing.SampleKernel -/

/-! # Conditionally sampling a self-joining over an extension -/

section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory LightMixing.Coupling
open scoped ENNReal Topology ProbabilityTheory

namespace Mixing
variable {G V X W Z : Type*} [CommGroup G] [MeasurableSpace V] [MeasurableSpace X]
    [MeasurableSpace W] [MeasurableSpace Z] {L : System G V} {S : System G X}
    {R : System G W} {T : System G Z} {p : Ultrafilter G} {q Q : Measure (X × X)}

theorem kernel_joining (K : Kernel V X) [IsMarkovKernel K]
    (hb : K ∘ₘ L.measure = S.measure)
    (hi : ∀ g, ∀ᵐ v ∂L.measure, (K v).map (S.act g) = K (L.act g v)) :
    IsJoining L S (L.measure ⊗ₘ K) := by
  refine ⟨inferInstance,⟨measurable_fst,Measure.fst_compProd _ _⟩,
    ⟨measurable_snd,(Measure.snd_compProd _ _).trans hb⟩,?_⟩
  intro g
  have hm : Measurable (L.prodAct S g) :=
    (L.preserves g).measurable.prodMap (S.preserves g).measurable
  refine ⟨hm,?_⟩
  apply Measure.ext_prod
  intro A B hA hB
  have ha := (L.preserves g).measurable hA
  have hb' := (S.preserves g).measurable hB
  rw [Measure.map_apply hm (hA.prod hB)]
  change (L.measure ⊗ₘ K) ((L.act g ⁻¹' A) ×ˢ (S.act g ⁻¹' B)) = _
  rw [Measure.compProd_apply_prod ha hb', Measure.compProd_apply_prod hA hB,
    ← lintegral_indicator ha, ← lintegral_indicator hA,
    ← (L.preserves g).lintegral_comp ((K.measurable_coe hB).indicator hA)]
  apply lintegral_congr_ae
  filter_upwards [hi g] with v hv
  by_cases h : L.act g v ∈ A
  · simp only [mem_preimage,h,indicator_of_mem]
    rw [← hv,Measure.map_apply (S.preserves g).measurable hB]
  · simp [h]

variable [StandardBorelSpace X] [Nonempty X]

theorem IsJoining.sample (h : IsJoining S S Q) (E : FactorMap L S) :
    IsJoining L S (L.measure ⊗ₘ h.conditionalSecond.comap E.toFun E.preserves.measurable) := by
  apply kernel_joining
  · refine Eq.trans ?_ h.conditionalSecond_barycenter
    change L.measure.bind (fun v ↦ h.conditionalSecond (E.toFun v)) = _
    rw [← Measure.bind_map E.preserves.aemeasurable h.conditionalSecond.aemeasurable,
      E.preserves.map_eq]
  · intro g
    filter_upwards [E.preserves.quasiMeasurePreserving.ae (h.conditionalSecond_equivariant g)]
      with v hv
    rw [Kernel.comap_apply,Kernel.comap_apply,hv,
      show E.toFun (L.act g v) = S.act g (E.toFun v) from congrFun (E.equivariant g) v]

theorem IsJoining.column_kernel (h : IsJoining S S Q) {A : Set X} (hA : MeasurableSet A) :
    column Q A = S.measure.withDensity (fun x ↦ h.conditionalSecond x A) := by
  ext B hB
  rw [column_apply Q hB, withDensity_apply _ hB,
    ← Measure.compProd_apply_prod hB hA,h.compProd_conditionalSecond]

theorem IsJoining.sample_event (h : IsJoining S S Q) (E : FactorMap L S)
    {C : Set V} (_hC : MeasurableSet C) {u : X → ℝ≥0∞} (hu : Measurable u)
    (he : S.measure.withDensity u = (L.measure.restrict C).map E.toFun)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ v in C ∩ E.toFun ⁻¹' B, h.conditionalSecond (E.toFun v) A ∂L.measure) =
      ∫⁻ x in B, u x ∂column Q A := by
  let k := fun x ↦ h.conditionalSecond x A
  have hk : Measurable k := h.conditionalSecond.measurable_coe hA
  have hm : column Q A = S.measure.withDensity k := h.column_kernel hA
  rw [hm,restrict_weight _ hB,lintegral_withDensity_eq_lintegral_mul _ hk hu,
    mul_comm,← lintegral_withDensity_eq_lintegral_mul _ hu hk,
    ← restrict_weight _ hB,he, setLIntegral_map hB hk E.preserves.measurable,
    Measure.restrict_restrict (E.preserves.measurable hB),inter_comm]

end Mixing
end
end

/-! ## LightMixing.OneDraw -/

/-! # A single conditional draw preserves independence from Z -/

section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory LightMixing.Coupling
open scoped ENNReal ProbabilityTheory
namespace Mixing
variable {G V X W Z : Type*} [CommGroup G] [MeasurableSpace V] [MeasurableSpace X]
    [MeasurableSpace W] [MeasurableSpace Z] {L : System G V} {S : System G X}
    {R : System G W} {T : System G Z} {p : Ultrafilter G} {q Q : Measure (X × X)}

def sameFactor (S : System G X) : FactorMap S S :=
  ⟨id,MeasurePreserving.id _,fun _ ↦ rfl⟩

def IsJoining.mapFirst {m : Measure (V × X)} (j : IsJoining L S m) (K : FactorMap L R) :
    FactorMap j.system (j.map K (sameFactor S)).system where
  toFun := Prod.map K.toFun id
  preserves := ⟨K.preserves.measurable.prodMap measurable_id,rfl⟩
  equivariant g := by
    funext x
    exact Prod.ext (congrFun (K.equivariant g) x.1) rfl

theorem independent_pair {m : Measure (V × X)} (j : IsJoining L S m)
    (K : FactorMap L R) (H : FactorMap L T)
    (hr : ∀ C A B, MeasurableSet C → MeasurableSet A → MeasurableSet B →
      m (((K.toFun ⁻¹' C) ∩ (H.toFun ⁻¹' B)) ×ˢ A) =
        m ((K.toFun ⁻¹' C) ×ˢ A) * T.measure B) :
    IndependentFactors (j.mapFirst K) (H.comp j.fstFactor) := by
  let M := j.mapFirst K
  let F := H.comp j.fstFactor
  let U := (j.map K (sameFactor S)).system
  have := j.probability
  rw [independent_iff_rect]
  intro D B hD hB
  have he : (m.restrict (F.toFun ⁻¹' B)).map M.toFun = T.measure B • U.measure := by
    apply Measure.ext_prod
    intro C A hc ha
    rw [Measure.map_apply M.preserves.measurable (hc.prod ha),
      Measure.restrict_apply (M.preserves.measurable (hc.prod ha)),Measure.smul_apply,
      smul_eq_mul,mul_comm,← M.preserves.measure_preimage (hc.prod ha).nullMeasurableSet]
    have he' : M.toFun ⁻¹' (C ×ˢ A) ∩ F.toFun ⁻¹' B =
        ((K.toFun ⁻¹' C) ∩ (H.toFun ⁻¹' B)) ×ˢ A := by
      ext x
      exact and_right_comm
    rw [he']
    exact hr C A B hc ha hB
  have hd := congrArg (fun μ : Measure (W × X) ↦ μ D) he
  simp only [Measure.map_apply M.preserves.measurable hD,
    Measure.restrict_apply (M.preserves.measurable hD),Measure.smul_apply,smul_eq_mul] at hd
  rw [mul_comm]
  exact hd

theorem Replacement.independent_sample
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace V] [StandardBorelSpace W]
    [StandardBorelSpace Z] (F : FactorMap S T) (h : Replacement q Q F.toFun T.measure)
    (hq : S.LimitCoupling p q) (hQ : IsJoining S S Q)
    (E : FactorMap L S) (K : FactorMap L R) (hi : IndependentFactors K (F.comp E)) :
    IndependentFactors ((hQ.sample E).mapFirst K) ((F.comp E).comp (hQ.sample E).fstFactor) := by
  apply independent_pair
  intro C A B hC hA hB
  have hc := K.preserves.measurable hC
  obtain ⟨u,hu,he⟩ := E.exists_conditional_event (K.toFun ⁻¹' C)
  have hm := hQ.sample_event E hc hu he hA MeasurableSet.univ
  rw [preimage_univ,inter_univ,Measure.restrict_univ] at hm
  rw [Measure.compProd_apply_prod (hc.inter ((F.comp E).preserves.measurable hB)) hA,
    Measure.compProd_apply_prod hc hA]
  change (∫⁻ v in (K.toFun ⁻¹' C) ∩ (E.toFun ⁻¹' (F.toFun ⁻¹' B)),
    hQ.conditionalSecond (E.toFun v) A ∂L.measure) =
      (∫⁻ v in K.toFun ⁻¹' C, hQ.conditionalSecond (E.toFun v) A ∂L.measure) * T.measure B
  rw [hm,hQ.sample_event E hc hu he hA (F.preserves.measurable hB)]
  exact h.independent_test F hq E K hi hC hu he hA hB

end Mixing
end
end

/-! ## LightMixing.Moments -/

/-! # Finite conditional sampling and mixed moments -/

section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ProbabilityTheory ENNReal
namespace Mixing
universe u
variable {G : Type*} [CommGroup G] {X : Type u} {Z : Type*}
  [MeasurableSpace X] [MeasurableSpace Z] [StandardBorelSpace X] [Nonempty X]
  [StandardBorelSpace Z] {S : System G X} {T : System G Z}
  {p : Ultrafilter G} {q Q : Measure (X × X)}

theorem sample_integral {V : Type*} [MeasurableSpace V] {L : System G V}
    (hQ : IsJoining S S Q) (E : FactorMap L S) {f : V → ℝ≥0∞} (hf : Measurable f)
    {D : Set V} {A : Set X} (hd : MeasurableSet D) (ha : MeasurableSet A) :
    (∫⁻ t in D ×ˢ A, f t.1 ∂(hQ.sample E).system.measure) =
      ∫⁻ v in D, hQ.conditionalSecond (E.toFun v) A * f v ∂L.measure := by
  let K := hQ.conditionalSecond.comap E.toFun E.preserves.measurable
  change (∫⁻ t in D ×ˢ A, (f ∘ Prod.fst) t ∂L.measure ⊗ₘ K) = _
  rw [Measure.setLIntegral_compProd (hf.comp measurable_fst) hd ha]
  apply lintegral_congr
  intro v
  simp only [Function.comp_apply,setLIntegral_const,Kernel.comap_apply,K,mul_comm]

theorem Replacement.moments (F : FactorMap S T) (h : Replacement q Q F.toFun T.measure)
    (hq : S.LimitCoupling p q) (hQ : IsJoining S S Q)
    (A : ℕ → Set X) (hA : ∀ i, MeasurableSet (A i)) (s : Finset ℕ) :
    ∀ {V W : Type u} [MeasurableSpace V] [MeasurableSpace W]
      [StandardBorelSpace V] [StandardBorelSpace W] {L : System G V} {R : System G W}
      (E : FactorMap L S) (K : FactorMap L R), IndependentFactors K (F.comp E) →
      ∀ {C : Set W} {B : Set Z}, MeasurableSet C → MeasurableSet B →
      (∫⁻ v in (K.toFun ⁻¹' C) ∩ ((F.comp E).toFun ⁻¹' B),
        ∏ i ∈ s, hQ.conditionalSecond (E.toFun v) (A i) ∂L.measure) =
      (∫⁻ v in K.toFun ⁻¹' C, ∏ i ∈ s, hQ.conditionalSecond (E.toFun v) (A i) ∂L.measure) *
        T.measure B := by
  induction s using Finset.induction_on with
  | empty =>
    intro V W _ _ _ _ L R E K hi C B hc hb
    simp only [Finset.prod_empty,setLIntegral_const,one_mul,
      (independent_iff_rect K (F.comp E)).mp hi C B hc hb,
      K.preserves.measure_preimage hc.nullMeasurableSet]
  | @insert i s hi ih =>
    intro V W _ _ _ _ L R E K hind C B hc hb
    let j := hQ.sample E
    let E' := E.comp j.fstFactor
    let K' := j.mapFirst K
    let D := K.toFun ⁻¹' C
    let H := (F.comp E).toFun ⁻¹' B
    let f := fun v ↦ ∏ a ∈ s, hQ.conditionalSecond (E.toFun v) (A a)
    have hf : Measurable f := s.measurable_prod fun a _ ↦
      (hQ.conditionalSecond.measurable_coe (hA a)).comp E.preserves.measurable
    have hd : MeasurableSet D := K.preserves.measurable hc
    have hh : MeasurableSet H := (F.comp E).preserves.measurable hb
    have he : (K'.toFun ⁻¹' (C ×ˢ A i)) ∩ ((F.comp E').toFun ⁻¹' B) =
        (D ∩ H) ×ˢ A i := by
      ext x
      exact and_right_comm
    have ht := ih E' K' (h.independent_sample F hq hQ E K hind) (hc.prod (hA i)) hb
    rw [he] at ht
    change (∫⁻ t in (D ∩ H) ×ˢ A i, f t.1 ∂j.system.measure) =
      (∫⁻ t in D ×ˢ A i, f t.1 ∂j.system.measure) * T.measure B at ht
    rw [sample_integral hQ E hf (hd.inter hh) (hA i),sample_integral hQ E hf hd (hA i)] at ht
    simp_rw [Finset.prod_insert hi]
    exact ht

end Mixing
end
end

/-! ## LightMixing.Copies -/

/-! # The joint law of the independent copies and the auxiliary factor -/

section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ProbabilityTheory ENNReal
namespace Mixing
universe u
variable {G : Type*} [CommGroup G] {X V W : Type u} {Z : Type*}
  [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace W] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X]
  {S : System G X} {L : System G V} {R : System G W} {T : System G Z}
  {p : Ultrafilter G} {q Q : Measure (X × X)}
  (hQ : IsJoining S S Q) (E : FactorMap L S) (K : FactorMap L R)

def sampleLaw : Measure (V × (ℕ → X)) :=
  L.measure ⊗ₘ (independentCopies hQ.conditionalSecond).comap E.toFun E.preserves.measurable

instance sampleLaw_probability : IsProbabilityMeasure (sampleLaw hQ E) := by
  unfold sampleLaw
  infer_instance

theorem sampleLaw_fst : MeasurePreserving Prod.fst (sampleLaw hQ E) L.measure :=
  ⟨measurable_fst,Measure.fst_compProd _ _⟩

theorem sampleLaw_rect {D : Set V} (hd : MeasurableSet D) (s : Finset ℕ)
    (A : ℕ → Set X) (ha : ∀ i, MeasurableSet (A i)) :
    sampleLaw hQ E (D ×ˢ (s : Set ℕ).pi A) =
      ∫⁻ v in D, ∏ i ∈ s, hQ.conditionalSecond (E.toFun v) (A i) ∂L.measure := by
  have hm : MeasurableSet ((s : Set ℕ).pi A) :=
    MeasurableSet.pi s.countable_toSet (fun i _ ↦ ha i)
  rw [sampleLaw,Measure.compProd_apply_prod hd hm]
  apply lintegral_congr
  intro v
  exact Measure.infinitePi_pi _ (fun i _ ↦ ha i)

omit [StandardBorelSpace X] [Nonempty X] in
theorem sample_ext {μ ν : Measure (W × (ℕ → X))} [IsFiniteMeasure μ]
    (he : ∀ C, MeasurableSet C → ∀ (s : Finset ℕ) (A : ℕ → Set X),
      (∀ i, MeasurableSet (A i)) → μ (C ×ˢ (s : Set ℕ).pi A) = ν (C ×ˢ (s : Set ℕ).pi A)) :
    μ = ν := by
  apply Measure.ext_prod
  intro C D hc hd
  let M (m : Measure (W × (ℕ → X))) := (m.restrict (Prod.fst ⁻¹' C)).snd
  have hm (m : Measure (W × (ℕ → X))) {A : Set (ℕ → X)} (ha : MeasurableSet A) :
      M m A = m (C ×ˢ A) := by
    unfold M
    rw [Measure.snd_apply ha,Measure.restrict_apply (measurable_snd ha),inter_comm]
    rfl
  have heq : M μ = M ν := by
    refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ ↦ univ)
      (generateFrom_squareCylinders (α := fun _ : ℕ ↦ X)).symm
      (isPiSystem_squareCylinders (fun _ _ ha _ hb _ ↦ MeasurableSet.inter ha hb)
        (fun _ ↦ MeasurableSet.univ)) ?_ ?_ ?_ ?_
    · exact Set.Subset.antisymm (Set.subset_univ _) (fun x _ ↦ mem_iUnion.mpr ⟨0,mem_univ x⟩)
    · intro i
      exact ⟨∅,fun _ ↦ univ,fun _ _ ↦ MeasurableSet.univ,by simp⟩
    · intro i
      unfold M
      exact measure_ne_top _ _
    · rintro _ ⟨s,A,ha,rfl⟩
      have h (i : ℕ) : MeasurableSet (A i) := ha i (mem_univ i)
      have hs := MeasurableSet.pi s.countable_toSet (fun i _ ↦ h i)
      rw [hm _ hs,hm _ hs,he C hc s A h]
  rw [← hm μ hd,← hm ν hd,heq]

variable [StandardBorelSpace V] [StandardBorelSpace W] [StandardBorelSpace Z]

theorem Replacement.sample_independence (F : FactorMap S T) (h : Replacement q Q F.toFun T.measure)
    (hq : S.LimitCoupling p q) (hi : IndependentFactors K (F.comp E))
    {B : Set Z} (hB : MeasurableSet B) :
    ((sampleLaw hQ E).restrict (Prod.fst ⁻¹' ((F.comp E).toFun ⁻¹' B))).map
      (Prod.map K.toFun id) =
        T.measure B • (sampleLaw hQ E).map (Prod.map K.toFun id) := by
  have hm := K.preserves.measurable.prodMap (measurable_id (α := ℕ → X))
  apply sample_ext
  intro C hC s A ha
  have hD : MeasurableSet ((s : Set ℕ).pi A) :=
    MeasurableSet.pi s.countable_toSet (fun i _ ↦ ha i)
  rw [Measure.map_apply hm (hC.prod hD),Measure.restrict_apply (hm (hC.prod hD)),
    Measure.smul_apply,smul_eq_mul,mul_comm,Measure.map_apply hm (hC.prod hD)]
  have he : (Prod.map K.toFun id ⁻¹' (C ×ˢ (s : Set ℕ).pi A)) ∩
      (Prod.fst ⁻¹' ((F.comp E).toFun ⁻¹' B)) =
        ((K.toFun ⁻¹' C) ∩ ((F.comp E).toFun ⁻¹' B)) ×ˢ (s : Set ℕ).pi A := by
    ext x
    exact and_right_comm
  rw [he,sampleLaw_rect hQ E ((K.preserves.measurable hC).inter
      ((F.comp E).preserves.measurable hB)) s A ha]
  change _ = sampleLaw hQ E ((K.toFun ⁻¹' C) ×ˢ (s : Set ℕ).pi A) * _
  rw [sampleLaw_rect hQ E (K.preserves.measurable hC) s A ha]
  exact h.moments F hq hQ A ha s E K hi hC hB

end Mixing
end
end

/-! ## LightMixing.Frequency -/

/-! # Recovering event probabilities from the conditional samples -/

section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory ENNReal Topology
namespace Mixing
universe u
variable {G : Type*} [CommGroup G] {X V : Type u}
  [MeasurableSpace X] [MeasurableSpace V] [StandardBorelSpace X] [Nonempty X]
  {S : System G X} {L : System G V} {Q : Measure (X × X)}
  (hQ : IsJoining S S Q) (E : FactorMap L S)

def frequency (A : Set X) (w : ℕ → X) : ℝ≥0∞ :=
  ENNReal.ofReal (limsup (fun n ↦ independentSampleMean (A.indicator 1) n w) atTop)

omit [StandardBorelSpace X] [Nonempty X] in
theorem frequency_measurable {A : Set X} (ha : MeasurableSet A) :
    Measurable (frequency A) := by
  have h : Measurable (A.indicator (1 : X → ℝ)) := measurable_const.indicator ha
  have hm (n : ℕ) : Measurable (independentSampleMean (A.indicator 1) n) := by
    unfold independentSampleMean
    exact ((Finset.range n).measurable_sum fun i _ ↦
      h.comp (measurable_pi_apply i)).div_const _
  exact (Measurable.limsup hm).ennreal_ofReal

theorem sampleLaw_frequency {A : Set X} (ha : MeasurableSet A) :
    ∀ᵐ x ∂sampleLaw hQ E, hQ.conditionalSecond (E.toFun x.1) A = frequency A x.2 := by
  apply Measure.ae_compProd_of_ae_ae
  · exact measurableSet_eq_fun
      ((hQ.conditionalSecond.measurable_coe ha).comp (E.preserves.measurable.comp measurable_fst))
      ((frequency_measurable ha).comp measurable_snd)
  apply ae_of_all
  intro v
  have h := ae_independentSampleMean hQ.conditionalSecond (E.toFun v)
    (A.indicator (1 : X → ℝ)) (measurable_const.indicator ha)
      ((integrable_const _).indicator ha)
  rw [integral_indicator_one ha] at h
  change ∀ᵐ w ∂independentCopies hQ.conditionalSecond (E.toFun v),
    hQ.conditionalSecond (E.toFun v) A = frequency A w
  filter_upwards [h] with w hw
  rw [frequency,hw.limsup_eq,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Mixing
end
end

/-! ## LightMixing.Standard -/

/-! # A standard Borel model for the support factor

Orbit names of a dense sequence in L² give a standard Borel target for the
conditional probabilities and disjointness tests.
-/

section
noncomputable section
open Filter MeasureTheory Set TopologicalSpace
namespace Mixing
variable {G X Y : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
  {S : System G X} {T : System G Y}

theorem System.eventLimit_congr (S : System G X) (p : Ultrafilter G)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (he : A =ᵐ[S.measure] B) : S.eventLimit p hA = S.eventLimit p hB := by
  have hv : eventVector S hA = eventVector S hB := by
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
  unfold eventLimit
  rw [hv]

/-- Pullbacks modulo null sets form a σ-algebra. -/
@[instance_reducible] def aePullback (μ : Measure X) (f : X → Y) (m : MeasurableSpace Y) :
    MeasurableSpace X where
  MeasurableSet' A := ∃ B, MeasurableSet[m] B ∧ A =ᵐ[μ] f ⁻¹' B
  measurableSet_empty := ⟨∅,MeasurableSet.empty,by simp⟩
  measurableSet_compl A h := by
    obtain ⟨B,hB,he⟩ := h
    refine ⟨Bᶜ,hB.compl,?_⟩
    filter_upwards [he] with x hx using congrArg Not hx
  measurableSet_iUnion A h := by
    choose B hB he using h
    refine ⟨⋃ n, B n, MeasurableSet.iUnion hB,?_⟩
    filter_upwards [ae_all_iff.mpr he] with x hx
    apply propext
    simp only [mem_iUnion,mem_preimage]
    exact exists_congr fun i ↦ Iff.of_eq (hx i)

/-- Surjectivity on L² realizes every event modulo null sets. -/
theorem FactorMap.event_of_surjective (F : FactorMap S T) (hs : Function.Surjective F.pullback)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ B : Set Y, MeasurableSet B ∧ A =ᵐ[S.measure] F.toFun ⁻¹' B := by
  obtain ⟨w,hw⟩ := hs (eventVector S hA)
  refine ⟨{y | w y = 1},measurableSet_eq_fun (Lp.stronglyMeasurable w).measurable
    measurable_const,?_⟩
  have he : (eventVector S hA : X → ℂ) =ᵐ[S.measure] w ∘ F.toFun := by
    rw [← hw]
    exact Lp.coeFn_compMeasurePreserving w F.preserves
  filter_upwards [he, indicatorConstLp_coeFn (p := 2) (hs := hA)
    (hμs := measure_ne_top S.measure A) (c := (1 : ℂ))] with x hx ha
  change (x ∈ A) = (w (F.toFun x) = 1)
  rw [show w (F.toFun x) = _ from hx.symm.trans ha]
  by_cases h : x ∈ A <;> simp [h]

theorem FactorMap.generated_of_surjective (F : FactorMap S T) (hs : Function.Surjective F.pullback)
    {P : Set (Ultrafilter G)} (hg : S.IsSupportGenerated P) : T.IsSupportGenerated P := by
  have hi : S.supportSigma P ≤ aePullback S.measure F.toFun (T.supportSigma P) := by
    apply MeasurableSpace.generateFrom_le
    rintro A (⟨_,hzero⟩|⟨p,hp,B,hB,rfl⟩)
    · refine ⟨∅,@MeasurableSet.empty _ (T.supportSigma P),?_⟩
      simpa [ae_eq_set] using hzero
    · obtain ⟨C,hC,he⟩ := F.event_of_surjective hs hB
      refine ⟨_, T.supportSigma_measurableSet_pos P hp hC,?_⟩
      rw [S.eventLimit_congr p hB (F.preserves.measurable hC) he]
      filter_upwards [F.eventLimit_comp p hC] with x hx
      exact congrArg (fun z : ℝ ↦ 0 < z) hx
  rw [show S.supportSigma P = _ from hg] at hi
  apply le_antisymm (T.supportSigma_le P)
  intro A hA
  obtain ⟨B,hB,he⟩ := hi _ (F.preserves.measurable hA)
  apply T.supportSigma_measurableSet_of_ae_eq P hA hB
  have hm := T.supportSigma_le P B hB
  rw [ae_eq_set] at he ⊢
  rw [← F.preserves.measure_preimage (hA.diff hm).nullMeasurableSet,
      ← F.preserves.measure_preimage (hm.diff hA).nullMeasurableSet]
  exact he

theorem System.dense_observation_surjective (S : System G X)
    [SeparableSpace (Lp ℂ 2 S.measure)] :
    Function.Surjective (S.observationFactor (denseSeq _)).pullback := by
  let F := S.observationFactor (denseSeq _)
  have hr : range (denseSeq (Lp ℂ 2 S.measure)) ⊆ range F.pullback := by
    rintro _ ⟨n,rfl⟩
    exact S.observation_mem_range _ n
  exact fun v ↦ closure_minimal hr F.pullback.isometry.isClosedEmbedding.isClosed_range
    (denseRange_denseSeq _ v)

/-- A countable system can use this standard Borel shift model even when
the original support σ-algebra includes all ambient measurable null sets. -/
theorem System.exists_standard_support (S : System G X)
    [SecondCountableTopology (Lp ℂ 2 S.measure)] (P : Set (Ultrafilter G)) :
    ∃ (U : System G (G × ℕ → ℂ)) (F : FactorMap S U),
      U.IsSupportGenerated P ∧
      @Measurable X _ (S.supportSigma P) _ F.toFun ∧
      ∀ A : Set X, MeasurableSet[S.supportSigma P] A →
        ∃ B, MeasurableSet B ∧ A =ᵐ[S.measure] F.toFun ⁻¹' B := by
  let R := S.supportFactor P
  let H := S.supportFactorMap P
  have : SeparableSpace (Lp ℂ 2 R.measure) := H.pullback.isometry.isEmbedding.separableSpace
  let F := R.observationFactor (denseSeq _)
  have hs : Function.Surjective F.pullback := R.dense_observation_surjective
  refine ⟨_,F.comp H,F.generated_of_surjective hs (S.supportFactor_isSupportGenerated P),
    F.preserves.measurable,?_⟩
  intro A hA
  obtain ⟨B,hB,he⟩ := F.event_of_surjective hs (A := A) hA
  exact ⟨B,hB,H.preserves.quasiMeasurePreserving.ae_eq_comp he⟩

end Mixing
end
end

/-! ## LightMixing.Invariant -/

/-! # Standard presentations of invariant sub-σ-algebras -/

section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
namespace Mixing
variable {G X : Type*} [CommGroup G] {D D' : MeasurableSpace X} [m : MeasurableSpace X] (S : System G X)

structure InvariantSigma (D : MeasurableSpace X) : Prop where
  le : D ≤ m
  invariant : ∀ g, @Measurable X X D D (@System.act G X _ m S g)

variable {S} (h : InvariantSigma S D)

def InvariantSigma.restriction : System G (WithSigma D) := by
  change @System G X _ D
  let μ : @Measure X D := S.measure.trim h.le
  refine @System.mk G X _ D μ ⟨?_⟩ S.act S.act_one S.act_mul ?_
  · rw [trim_measurableSet_eq _ (@MeasurableSet.univ X D),measure_univ]
  · intro g
    refine @MeasurePreserving.mk X X D D (@System.act G X _ m S g) μ μ (h.invariant g) ?_
    refine @Measure.ext X D _ _ ?_
    intro A hA
    rw [@Measure.map_apply X X D D μ (S.act g) (h.invariant g) A hA,
      trim_measurableSet_eq h.le (h.invariant g hA),trim_measurableSet_eq h.le hA,
      (S.preserves g).measure_preimage (h.le A hA).nullMeasurableSet]

def InvariantSigma.projection : FactorMap S h.restriction :=
  ⟨id,⟨measurable_id'' h.le,(trim_eq_map h.le).symm⟩,fun _ ↦ rfl⟩

include h in
theorem InvariantSigma.model [MeasurableSpace.CountablyGenerated X] :
    ∃ (T : System G (G × ℕ → ℂ)) (F : FactorMap S T),
      @Measurable X _ D _ F.toFun ∧
      ∀ A : Set X, MeasurableSet[D] A →
        ∃ B, MeasurableSet B ∧ A =ᵐ[S.measure] F.toFun ⁻¹' B := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SeparableSpace (Lp ℂ 2 h.restriction.measure) :=
    h.projection.pullback.isometry.isEmbedding.separableSpace
  let F := h.restriction.observationFactor (denseSeq _)
  refine ⟨_,F.comp h.projection,F.preserves.measurable,?_⟩
  intro A hA
  obtain ⟨B,hB,he⟩ := F.event_of_surjective h.restriction.dense_observation_surjective
    (A := A) hA
  exact ⟨B,hB,h.projection.preserves.quasiMeasurePreserving.ae_eq_comp he⟩

include h in
theorem InvariantSigma.sup (h' : InvariantSigma S D') :
    InvariantSigma S (D ⊔ D') := by
  refine ⟨sup_le h.le h'.le,?_⟩
  intro g
  rw [measurable_iff_comap_le,MeasurableSpace.comap_sup]
  exact sup_le_sup (measurable_iff_comap_le.mp (h.invariant g))
    (measurable_iff_comap_le.mp (h'.invariant g))

theorem System.supportInvariant (S : System G X) (P : Set (Ultrafilter G)) :
    InvariantSigma S (S.supportSigma P) :=
  ⟨S.supportSigma_le P,S.supportSigma_act_measurable P⟩

variable {Y : Type*} [my : MeasurableSpace Y] {T : System G Y}

theorem FactorMap.comapInvariant (F : FactorMap S T) :
    InvariantSigma S (my.comap F.toFun) := by
  refine ⟨measurable_iff_comap_le.mp F.preserves.measurable,?_⟩
  intro g A hA
  obtain ⟨B,hB,rfl⟩ := hA
  exact ⟨_,(T.preserves g).measurable hB, by rw [← preimage_comp, ← preimage_comp,F.equivariant]⟩

end Mixing
end
end

/-! ## LightMixing.KernelSigma -/

/-! # The factor generated by transition probabilities -/

section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace Mixing
variable {G X : Type*} [CommGroup G] [m : MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] {S : System G X} {Q : Measure (X × X)}
  (h : IsJoining S S Q)

namespace IsJoining

/-- The range factor of a Markov self-joining. -/
@[instance_reducible] def kernelSigma : MeasurableSpace X :=
  MeasurableSpace.generateFrom {D | (MeasurableSet D ∧ S.measure D = 0) ∨
    ∃ A : Set X, MeasurableSet A ∧ ∃ B : Set ℝ≥0∞, MeasurableSet B ∧
      D = (fun x ↦ h.conditionalSecond x A) ⁻¹' B}

theorem kernelSigma_le : h.kernelSigma ≤ m := by
  apply MeasurableSpace.generateFrom_le
  rintro _ (⟨hd,_⟩ | ⟨A,ha,B,hb,rfl⟩)
  · exact hd
  · exact h.conditionalSecond.measurable_coe ha hb

theorem kernelSigma_event {A : Set X} (ha : MeasurableSet A) :
    @Measurable X ℝ≥0∞ h.kernelSigma _ (fun x ↦ h.conditionalSecond x A) :=
  fun B hb ↦ MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A,ha,B,hb,rfl⟩)

theorem kernelSigma_null {A : Set X} (ha : MeasurableSet A) (hz : S.measure A = 0) :
    MeasurableSet[h.kernelSigma] A :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨ha,hz⟩)

theorem kernelSigma_ae {A B : Set X} (ha : MeasurableSet A)
    (hb : MeasurableSet[h.kernelSigma] B) (he : A =ᵐ[S.measure] B) :
    MeasurableSet[h.kernelSigma] A := by
  have hm := h.kernelSigma_le B hb
  have h₁ := h.kernelSigma_null (ha.diff hm) (ae_le_set.mp he.le)
  have h₂ := h.kernelSigma_null (hm.diff ha) (ae_le_set.mp he.symm.le)
  rw [show A = (A \ B) ∪ (B \ (B \ A)) by ext; simp; tauto]
  exact h₁.union (hb.diff h₂)


theorem kernelInvariant : InvariantSigma S h.kernelSigma := by
  refine ⟨h.kernelSigma_le,?_⟩
  intro g
  apply @measurable_generateFrom _ _ h.kernelSigma
  rintro _ (⟨hd,hz⟩ | ⟨A,ha,B,hb,rfl⟩)
  · exact h.kernelSigma_null ((S.preserves g).measurable hd)
      (((S.preserves g).measure_preimage hd.nullMeasurableSet).trans hz)
  · have ha' := (S.preserves g).measurable ha
    apply h.kernelSigma_ae ((S.preserves g).measurable
      (h.conditionalSecond.measurable_coe ha hb)) (h.kernelSigma_event ha' hb)
    filter_upwards [h.conditionalSecond_equivariant g] with x hx
    change (h.conditionalSecond (S.act g x) A ∈ B) =
      (h.conditionalSecond x (S.act g ⁻¹' A) ∈ B)
    rw [← hx,Measure.map_apply (S.preserves g).measurable ha]

end IsJoining
end Mixing
end
end

/-! ## LightMixing.SampledEvents -/

/-! # Independence of the enlarged factor in Lemma 2.8 -/

section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace Mixing
universe u
variable {G : Type*} [CommGroup G] {X V W : Type u} {Z : Type*}
  {D D' : MeasurableSpace V}
  [mX : MeasurableSpace X] [mV : MeasurableSpace V] [mW : MeasurableSpace W]
  [MeasurableSpace Z]
  {S : System G X} {L : System G V} {R : System G W} {T : System G Z}
  {p : Ultrafilter G} {q Q : Measure (X × X)}

def Separate (F : FactorMap L T) : MeasurableSpace V → Prop :=
  let f := F.toFun
  let μ := L.measure
  fun d ↦ ∀ C B, MeasurableSet[d] C → MeasurableSet B →
    μ (C ∩ (f ⁻¹' B)) = μ C * T.measure B

theorem Separate.mono {F : FactorMap L T} (h : Separate F D) (hle : D' ≤ D) : Separate F D' :=
  fun C B hC hB ↦ h C B (hle C hC) hB

theorem Separate.independent {F : FactorMap L T} (h : Separate F D)
    (K : FactorMap L R) (hm : @Measurable V W D _ K.toFun) :
    IndependentFactors K F := by
  rw [independent_iff_rect]
  intro C B hC hB
  rw [h _ _ (hm hC) hB, K.preserves.measure_preimage hC.nullMeasurableSet]

theorem IndependentFactors.separate {F : FactorMap L T} {K : FactorMap L R}
    (h : IndependentFactors K F) : Separate F (mW.comap K.toFun) := by
  rintro _ B ⟨C,hC,rfl⟩ hB
  rw [(independent_iff_rect K F).mp h C B hC hB,
    K.preserves.measure_preimage hC.nullMeasurableSet]

variable [StandardBorelSpace X] [Nonempty X]
  (hQ : IsJoining S S Q) (E : FactorMap L S) (K : FactorMap L R)

@[instance_reducible] def sampledEvents : MeasurableSpace V :=
  MeasurableSpace.map Prod.fst (aePullback (sampleLaw hQ E) (Prod.map K.toFun id) inferInstance)

theorem kernel_sampled : hQ.kernelSigma.comap E.toFun ≤ sampledEvents hQ E K := by
  rw [← measurable_iff_comap_le]
  apply @measurable_generateFrom _ _ (sampledEvents hQ E K)
  rintro _ (⟨hd,hz⟩ | ⟨A,ha,B,hb,rfl⟩)
  · refine ⟨∅,MeasurableSet.empty,?_⟩
    rw [preimage_empty,ae_eq_empty]
    exact ((E.preserves.comp (sampleLaw_fst hQ E)).measure_preimage
      hd.nullMeasurableSet).trans hz
  · refine ⟨(frequency A ∘ Prod.snd) ⁻¹' B,
      (frequency_measurable ha).comp measurable_snd hb,?_⟩
    filter_upwards [sampleLaw_frequency hQ E ha] with x hx
    exact congrArg (fun y ↦ y ∈ B) hx

variable [StandardBorelSpace V] [StandardBorelSpace W] [StandardBorelSpace Z]

theorem Replacement.separate (F : FactorMap S T) (h : Replacement q Q F.toFun T.measure)
    (hq : S.LimitCoupling p q) (hi : IndependentFactors K (F.comp E)) :
    Separate (F.comp E) ((mW.comap K.toFun) ⊔ (hQ.kernelSigma.comap E.toFun)) := by
  have hle : (mW.comap K.toFun) ⊔ (hQ.kernelSigma.comap E.toFun) ≤ mV :=
    sup_le K.comapInvariant.le (le_trans (MeasurableSpace.comap_mono hQ.kernelSigma_le)
      E.comapInvariant.le)
  have hs : (mW.comap K.toFun) ⊔ (hQ.kernelSigma.comap E.toFun) ≤ sampledEvents hQ E K := by
    refine sup_le ?_ (kernel_sampled hQ E K)
    rintro _ ⟨B,hB,rfl⟩
    exact ⟨Prod.fst ⁻¹' B,measurable_fst hB,EventuallyEq.rfl⟩
  intro C B hc hb
  obtain ⟨D,hd,he⟩ := hs C hc
  have hm := K.preserves.measurable.prodMap (measurable_id (α := ℕ → X))
  have htest := congrArg (fun μ : Measure (W × (ℕ → X)) ↦ μ D)
    (h.sample_independence hQ E K F hq hi hb)
  rw [Measure.map_apply hm hd,Measure.restrict_apply (hm hd),
    Measure.smul_apply,smul_eq_mul,mul_comm,Measure.map_apply hm hd] at htest
  have hi' : Prod.fst ⁻¹' (C ∩ (F.comp E).toFun ⁻¹' B) =ᵐ[sampleLaw hQ E]
      (Prod.map K.toFun id ⁻¹' D) ∩ (Prod.fst ⁻¹' ((F.comp E).toFun ⁻¹' B)) := by
    filter_upwards [he] with x hx using congrArg (fun t ↦ t ∧ (F.comp E).toFun x.1 ∈ B) hx
  rw [← measure_congr hi',← measure_congr he,
    (sampleLaw_fst hQ E).measure_preimage
      ((hle C hc).inter ((F.comp E).preserves.measurable hb)).nullMeasurableSet,
    (sampleLaw_fst hQ E).measure_preimage (hle C hc).nullMeasurableSet] at htest
  exact htest

end Mixing
end
end

/-! ## LightMixing.GraphProjection -/

/-! # The graph joining and the range projection -/

section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory LightMixing.Coupling
open scoped ENNReal ProbabilityTheory
namespace Mixing
universe u
variable {G X : Type u} [CommGroup G] {Z : Type*}
  {D D' : MeasurableSpace X} [m : MeasurableSpace X] [MeasurableSpace Z]
  {S : System G X} {T : System G Z} {p : Ultrafilter G} {q Q : Measure (X × X)}
  (F : FactorMap S T)

theorem separate_bot : Separate F ⊥ := by
  intro C B hC hB
  rcases MeasurableSpace.measurableSet_bot_iff.mp hC with rfl|rfl
  · simp
  · simp [F.preserves.measure_preimage hB.nullMeasurableSet]

theorem System.bot_invariant (S : System G X) : InvariantSigma S ⊥ := by
  refine ⟨bot_le,?_⟩
  intro g C hC
  rcases MeasurableSpace.measurableSet_bot_iff.mp hC with rfl|rfl <;> simp

theorem Separate.transfer {F : FactorMap S T} (h : Separate F D)
    (hle : D' ≤ aePullback S.measure id D) : Separate F D' := by
  intro C B hC hB
  obtain ⟨C',hC',he⟩ := hle _ hC
  have hi : C ∩ F.toFun ⁻¹' B =ᵐ[S.measure] C' ∩ F.toFun ⁻¹' B := by
    filter_upwards [he] with x hx using congrArg (fun t ↦ t ∧ F.toFun x ∈ B) hx
  rw [measure_congr hi,measure_congr he]
  exact h _ _ hC' hB

variable [Countable G] [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z]
  (h : Replacement q Q F.toFun T.measure) (hq : S.LimitCoupling p q)
  (hQ : IsJoining S S Q)
include h hq

theorem Replacement.graph_separate (hd : InvariantSigma S D) (hi : Separate F D) :
    Separate F (D ⊔ hQ.kernelSigma) := by
  obtain ⟨R,K,hK,hgen⟩ := hd.model
  have hs := h.separate hQ (sameFactor S) K F hq (hi.independent K hK)
  change Separate F ((MeasurableSpace.comap K.toFun inferInstance) ⊔
    hQ.kernelSigma.comap id) at hs
  rw [MeasurableSpace.comap_id] at hs
  apply hs.transfer
  refine sup_le ?_ ?_
  · intro A ha
    obtain ⟨B,hB,he⟩ := hgen A ha
    exact ⟨K.toFun ⁻¹' B,(show MeasurableSpace.comap K.toFun inferInstance ≤
      (MeasurableSpace.comap K.toFun inferInstance ⊔ hQ.kernelSigma) from le_sup_left) _ ⟨B,hB,rfl⟩,he⟩
  · exact fun A ha ↦ ⟨A,(show hQ.kernelSigma ≤
      (MeasurableSpace.comap K.toFun inferInstance ⊔ hQ.kernelSigma) from le_sup_right) A ha,EventuallyEq.rfl⟩

theorem Replacement.range_separate : Separate F hQ.kernelSigma :=
  (h.graph_separate F hq hQ S.bot_invariant (separate_bot F)).mono le_sup_right

/-- The two kernels have identical conditional integrals on every event of
the range factor. Equality of measures on the second coordinate also allows
arbitrary integrable test functions. -/
theorem Replacement.graph_projection {C A : Set X} (hc : MeasurableSet[hQ.kernelSigma] C)
    (ha : MeasurableSet A) : Q (C ×ˢ A) = q (C ×ˢ A) := by
  obtain ⟨R,K,hK,hgen⟩ := hQ.kernelInvariant.model
  have hi := (h.range_separate F hq hQ).independent K hK
  obtain ⟨B,hB,he⟩ := hgen C hc
  have hc' := hQ.kernelSigma_le C hc
  have hu : Measurable (C.indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator hc'
  have he' : S.measure.withDensity (C.indicator 1) =
      (S.measure.restrict (K.toFun ⁻¹' B)).map (sameFactor S).toFun := by
    change _ = Measure.map id _
    rw [Measure.map_id,withDensity_indicator hc',withDensity_one,Measure.restrict_congr_set he]
  have ht := h.intertwine F hq (sameFactor S) K hi hB hu he' ha MeasurableSet.univ
  rw [preimage_univ,Measure.restrict_univ,measure_univ,one_mul,
    lintegral_indicator_one hc',lintegral_indicator_one hc',column_apply _ hc',
    column_apply _ hc'] at ht
  exact ht

end Mixing
end
end

/-! ## LightMixing.ZeroSets -/

/-! # Recovering the positive set of each limiting event -/

section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory LightMixing.Coupling
open scoped ENNReal ProbabilityTheory
namespace Mixing
variable {G X Z : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X]
  {S : System G X} {T : System G Z} {p : Ultrafilter G} {q Q : Measure (X × X)}
  (hQ : IsJoining S S Q)

theorem IsJoining.rect_zero {A C : Set X} (hc : MeasurableSet C)
    (ha : MeasurableSet A) :
    Q (C ×ˢ A) = 0 ↔ C ≤ᵐ[S.measure] {x | hQ.conditionalSecond x A = 0} := by
  rw [← column_apply Q hc,hQ.column_kernel ha,withDensity_apply _ hc,
    lintegral_eq_zero_iff (hQ.conditionalSecond.measurable_coe ha)]
  change (∀ᵐ x ∂S.measure.restrict C, hQ.conditionalSecond x A = 0) ↔ _
  rw [ae_restrict_iff' hc]
  rfl

omit [StandardBorelSpace X] [Nonempty X] in
theorem System.LimitCoupling.rect_zero (hq : S.LimitCoupling p q)
    {A C : Set X} (hc : MeasurableSet C) (ha : MeasurableSet A) :
    q (C ×ˢ A) = 0 ↔ C ≤ᵐ[S.measure] {x | 0 < S.eventLimit p ha x}ᶜ := by
  have := hq.joining.probability
  rw [← measureReal_eq_zero_iff (measure_ne_top _ _),hq.real_rect hc ha,
    S.zero_iff_misses p hc ha]

variable (F : FactorMap S T) (h : Replacement q Q F.toFun T.measure)
  (hq : S.LimitCoupling p q) (hproj : ∀ {C A : Set X},
    MeasurableSet[hQ.kernelSigma] C → MeasurableSet A → Q (C ×ˢ A) = q (C ×ˢ A))
include h hq hproj

theorem Replacement.recover {A : Set X} (ha : MeasurableSet A) :
    {x | hQ.conditionalSecond x A = 0} =ᵐ[S.measure]
      {x | 0 < S.eventLimit p ha x}ᶜ := by
  have hb : MeasurableSet {x | 0 < S.eventLimit p ha x}ᶜ := (measurableSet_lt measurable_const (S.measurable_eventLimit p ha)).compl
  have hc : MeasurableSet[hQ.kernelSigma] {x | hQ.conditionalSecond x A = 0} :=
    hQ.kernelSigma_event ha (measurableSet_singleton 0)
  have hc' := hQ.kernelSigma_le _ hc
  have h₁ := (hQ.rect_zero hb ha).mp
    (h.zeros _ _ hb ha ((hq.rect_zero hb ha).mpr EventuallyLE.rfl))
  have h₂ := (hq.rect_zero hc' ha).mp
    ((hproj hc ha).symm.trans ((hQ.rect_zero hc' ha).mpr EventuallyLE.rfl))
  filter_upwards [h₁,h₂] with x hx hy using propext ⟨hy,hx⟩

theorem Replacement.support_le : S.supportSigma {p} ≤ hQ.kernelSigma := by
  apply MeasurableSpace.generateFrom_le
  rintro A (⟨ha,hz⟩|⟨p',hp,B,hb,rfl⟩)
  · exact hQ.kernelSigma_null ha hz
  · obtain rfl : p' = p := hp
    have hc : MeasurableSet[hQ.kernelSigma] {x | hQ.conditionalSecond x B = 0} :=
      hQ.kernelSigma_event hb (measurableSet_singleton 0)
    have hd : MeasurableSet {x | 0 < S.eventLimit p' hb x}ᶜ := (measurableSet_lt measurable_const (S.measurable_eventLimit p' hb)).compl
    exact MeasurableSet.of_compl (hQ.kernelSigma_ae hd hc (h.recover hQ F hq hproj hb).symm)

end Mixing
end
end

/-! ## LightMixing.RangeIdentity -/

/-! # Projection on the range factor, including integrable observables -/

section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory Mixing
open scoped ENNReal ProbabilityTheory
namespace Mixing
variable {G X : Type*} [CommGroup G] [m : MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] {S : System G X} {q : Measure (X × X)}
    (j : IsJoining S S q)

theorem IsJoining.test_integral {f : X → ℂ} (hm : Measurable f) (hf : Integrable f S.measure)
    {C : Set X} (hC : MeasurableSet C) :
    (∫ x in C, ∫ y, f y ∂j.conditionalSecond x ∂S.measure) =
      ∫ y, f y ∂(q.restrict (Prod.fst ⁻¹' C)).snd := by
  have hi : Integrable (f ∘ Prod.snd) (S.measure ⊗ₘ j.conditionalSecond) := by
    rw [j.compProd_conditionalSecond]
    exact j.snd.integrable_comp_of_integrable hf
  have he := Measure.setIntegral_compProd hC MeasurableSet.univ hi.integrableOn
  simp only [Function.comp_apply,Measure.restrict_univ,j.compProd_conditionalSecond,
    prod_univ] at he
  rw [← he]
  exact (integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable).symm

theorem IsJoining.range_measurable {f : X → ℂ} (hm : Measurable f) :
    @Measurable X ℂ j.kernelSigma _ (fun x ↦ ∫ y, f y ∂j.conditionalSecond x) := by
  let k : Kernel (WithSigma j.kernelSigma) X :=
    ⟨fun x ↦ j.conditionalSecond x,Measure.measurable_of_measurable_coe _ fun _ ha ↦
      j.kernelSigma_event ha⟩
  have hk (x : X) : IsProbabilityMeasure (j.conditionalSecond x) := inferInstance
  have : IsMarkovKernel k := ⟨fun x ↦ hk x⟩
  exact (hm.stronglyMeasurable.integral_kernel (κ := k)).measurable

end Mixing

namespace LightMixing
universe u
variable {G X V W : Type u} [CommGroup G] [Countable G] {Z : Type*}
  [MeasurableSpace X] [MeasurableSpace V] [mW : MeasurableSpace W] [MeasurableSpace Z]
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace V] [StandardBorelSpace W]
  [StandardBorelSpace Z]
  {S : Mixing.System G X} {L : Mixing.System G V} {R : Mixing.System G W}
  {T : Mixing.System G Z} {p : Ultrafilter G} {q Q : Measure (X × X)}

theorem lemma2_8 (F : FactorMap S T) (h : Replacement q Q F.toFun T.measure)
    (hq : S.LimitCoupling p q) (hQ : IsJoining S S Q)
    (E : FactorMap L S) (K : FactorMap L R) (hi : IndependentFactors K (F.comp E)) :
    Separate (F.comp E) (mW.comap K.toFun ⊔ hQ.kernelSigma.comap E.toFun) ∧
    (∀ f : X → ℂ, Measurable f → Integrable f S.measure →
      @Measurable X ℂ hQ.kernelSigma _ (fun x ↦ ∫ y, f y ∂hQ.conditionalSecond x) ∧
      ∀ C : Set X, MeasurableSet[hQ.kernelSigma] C →
        (∫ x in C, ∫ y, f y ∂hQ.conditionalSecond x ∂S.measure) =
          ∫ x in C, ∫ y, f y ∂hq.joining.conditionalSecond x ∂S.measure) ∧
    ∀ A : Set X, ∀ ha : MeasurableSet A, {x | hQ.conditionalSecond x A = 0} =ᵐ[S.measure]
      {x | S.eventLimit p ha x = 0} := by
  have hg := fun {C A} (hc : MeasurableSet[hQ.kernelSigma] C) (ha : MeasurableSet A) ↦
    h.graph_projection F hq hQ hc ha
  refine ⟨h.separate hQ E K F hq hi,?_,?_⟩
  · intro f hm hf
    refine ⟨hQ.range_measurable hm,?_⟩
    intro C hc
    have hc' := hQ.kernelSigma_le _ hc
    have he : (Q.restrict (Prod.fst ⁻¹' C)).snd = (q.restrict (Prod.fst ⁻¹' C)).snd := by
      ext A ha
      rw [Measure.snd_apply ha,Measure.snd_apply ha,Measure.restrict_apply (measurable_snd ha),
        Measure.restrict_apply (measurable_snd ha),inter_comm]
      exact hg hc ha
    rw [hQ.test_integral hm hf hc',hq.joining.test_integral hm hf hc',he]
  · intro A ha
    refine (h.recover hQ F hq hg ha).trans ?_
    filter_upwards [S.eventLimit_nonneg p ha] with x hx
    exact propext (not_lt.trans ⟨fun h ↦ le_antisymm h hx, fun h ↦ h.le⟩)

end LightMixing
end
end
