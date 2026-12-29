module

public import LightMixing.ConditionalSampling
public import LightMixing.MildExample
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mixing.FMZDisintegration

@[expose] public section

/-! ## LightMixing.DegreeUniform -/

section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal ProbabilityTheory Topology

namespace LightMixing

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {π : X → Y} {ν : Measure Y} {κ : Kernel Y X}

/-- Disintegration over a base event. -/
theorem degree_setLIntegral (hπ : Measurable π) (hκ : κ ∘ₘ ν = μ)
    (hfib : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, π x = y)
    {A : Set X} (hA : MeasurableSet A) {B : Set Y} (hB : MeasurableSet B) :
    (∫⁻ y in B, κ y A ∂ν) = μ (A ∩ π ⁻¹' B) := by
  rw [← hκ, Measure.bind_apply (hA.inter (hπ hB)) κ.aemeasurable, ← lintegral_indicator hB]
  apply lintegral_congr_ae
  filter_upwards [hfib] with y hy
  by_cases e : y ∈ B
  · rw [indicator_of_mem e]
    apply measure_congr
    filter_upwards [hy] with x hx
    exact propext ⟨fun h ↦ ⟨h, show π x ∈ B from hx.symm ▸ e⟩, And.left⟩
  · rw [indicator_of_notMem e]
    symm
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hy] with x hx h
    have hb : π x ∈ B := h.2
    exact e (hx ▸ hb)

/-- Conditional mass cannot decrease on the part of a measure-preserving map
that stays inside the current fiber. -/
theorem degree_partial_le [MeasurableEq Y] [SigmaFinite ν]
    (hπ : Measurable π) (hκ : κ ∘ₘ ν = μ)
    (hfib : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, π x = y)
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) :
    ∀ᵐ y ∂ν, κ y (T ⁻¹' A ∩ {x | π (T x) = π x}) ≤ κ y A := by
  have hD : MeasurableSet (T ⁻¹' A ∩ {x | π (T x) = π x}) :=
    (hT.measurable hA).inter (measurableSet_eq_fun (hπ.comp hT.measurable) hπ)
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (κ.measurable_coe hD)
  intro B hB _
  rw [degree_setLIntegral hπ hκ hfib hD hB, degree_setLIntegral hπ hκ hfib hA hB,
    ← hT.measure_preimage (hA.inter (hπ hB)).nullMeasurableSet]
  apply measure_mono
  rintro x ⟨⟨hx, he⟩, hb⟩
  exact ⟨hx, show π (T x) ∈ B from he.symm ▸ (show π x ∈ B from hb)⟩

/-- On a finite conditional support the preceding comparison holds simultaneously
at every singleton, even when the singleton varies with the fiber. -/
theorem degree_partial_singleton [StandardBorelSpace X] [MeasurableEq Y] [SigmaFinite ν]
    (hπ : Measurable π) (hκ : κ ∘ₘ ν = μ)
    (hfib : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, π x = y)
    {T : X → X} (hT : MeasurePreserving T μ μ) :
    ∀ᵐ y ∂ν, ∀ s : Finset X, (∀ᵐ x ∂κ y, x ∈ s) →
      ∀ x, π (T x) = π x → κ y {x} ≤ κ y {T x} := by
  classical
  let := upgradeStandardBorel X
  have ha (A : TopologicalSpace.countableBasis X) := degree_partial_le hπ hκ hfib hT
    (TopologicalSpace.isOpen_of_mem_countableBasis A.2).measurableSet
  filter_upwards [ae_all_iff.mpr ha] with y hy s hs x hx
  let V := (↑(s.erase (T x)) : Set X)ᶜ
  have hopen : IsOpen V := (s.erase (T x)).finite_toSet.isClosed.isOpen_compl
  have hxV : T x ∈ V := by simp [V]
  obtain ⟨A,hA,hxA,haV⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp (hopen.mem_nhds hxV)
  have he : κ y A = κ y {T x} := by
    apply measure_congr
    filter_upwards [hs] with z hz
    apply propext
    constructor
    · intro h
      by_contra hne
      exact (haV h) (Finset.mem_erase.mpr ⟨hne, hz⟩)
    · rintro (rfl : z = T x)
      exact hxA
  rw [← he]
  apply le_trans _ (hy ⟨A,hA⟩)
  exact measure_mono (singleton_subset_iff.mpr ⟨hxA, hx⟩)

theorem degree_pos_of_ae_finset {m : Measure X} {s : Finset X}
    (hs : ∀ᵐ x ∂m, x ∈ s) : ∀ᵐ x ∂m, 0 < m {x} := by
  have h (x : s) : ∀ᵐ z ∂m, z = (x : X) → 0 < m {(x : X)} := by
    by_cases ex : m {(x : X)} = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp ex] with z hz he
      exact (hz he).elim
    · exact ae_of_all _ fun _ _ ↦ pos_iff_ne_zero.mpr ex
  filter_upwards [hs, ae_all_iff.mpr h] with x hx he using he ⟨x,hx⟩ rfl

theorem degree_mass [MeasurableSingletonClass X] (m : Measure X) (s : Finset X) :
    m (s : Set X) = ∑ x ∈ s, m {x} := by
  have hs : (s : Set X) = ⋃ x ∈ s, ({x} : Set X) := by
    ext x
    simp
  rw [hs, measure_biUnion_finset]
  · exact fun _ _ _ _ hne ↦ disjoint_singleton.mpr hne
  · exact fun x _ ↦ measurableSet_singleton x

theorem degree_atom_property {m : Measure X} {x : X}
    (hx : 0 < m {x}) {p : X → Prop} (hp : ∀ᵐ z ∂m, p z) : p x := by
  by_contra h
  have hzero : m {x} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hp] with z hz he
    exact h (mem_singleton_iff.mp he ▸ hz)
  exact hx.ne' hzero

/-- Proposition 4.1, the degree and uniformity conclusions, including nonergodic systems.
The only data about the factor used here are its support tests and a disintegration. -/
theorem RecordsFiniteSupports.ae_uniform_degree [StandardBorelSpace X] [MeasurableEq Y]
    [Fintype ι] [Nonempty ι] {w : ι → ℝ} {S : ι → X ≃ᵐ X}
    (h : RecordsFiniteSupports μ π w S) (hw : ∀ i, 0 < w i)
    (hS : ∀ i, MeasurePreserving (S i) μ μ) (hπ : Measurable π)
    (ν : Measure Y) [SigmaFinite ν] (κ : Kernel Y X) [IsMarkovKernel κ]
    (hκ : κ ∘ₘ ν = μ) (hfib : ∀ᵐ y ∂ν, ∀ᵐ x ∂κ y, π x = y) :
    ∀ᵐ y ∂ν, ∃ s : Finset X, s.card ≤ Fintype.card ι ∧ (∀ᵐ x ∂κ y, x ∈ s) ∧
      ∀ x ∈ s, π x = y ∧ κ y {x} = (s.card : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨C,hC,hr⟩ := h.conull_rows hw
  rw [← hκ] at hC
  have ht (i : ι) := degree_partial_singleton hπ hκ hfib
    ((MeasurePreserving.symm (S j) (hS j)).comp (hS i))
  filter_upwards [h.ae_degree hw ν κ hκ hfib, hfib,
    Measure.ae_ae_of_ae_comp (p := fun x ↦ x ∈ C) hC, ae_all_iff.mpr ht] with y hd hy hc he
  obtain ⟨s, hcard, hs⟩ := hd
  let t := s.filter (fun x ↦ 0 < κ y {x})
  have htmem : ∀ᵐ x ∂κ y, x ∈ t := by
    filter_upwards [hs, degree_pos_of_ae_finset hs] with x hx he'
    exact Finset.mem_filter.mpr ⟨hx, he'⟩
  have htp (x : X) (hx : x ∈ t) := (Finset.mem_filter.mp hx).2
  have hπt (x : X) (hx : x ∈ t) := degree_atom_property (htp x hx) hy
  have hct (x : X) (hx : x ∈ t) := degree_atom_property (htp x hx) hc
  have hle (x : X) (hx : x ∈ t) (z : X) (hz : z ∈ t) : κ y {x} ≤ κ y {z} := by
    have hrow := hr x (hct x hx) z (hct z hz) ((hπt x hx).trans (hπt z hz).symm)
    have hmem : S j z ∈ range (fun i ↦ S i x) := by rw [hrow]; exact ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    have hm : ((S j).symm ∘ S i) x = z := (S j).symm_apply_eq.mpr hi
    have hpx : π (((S j).symm ∘ S i) x) = π x := by rw [hm, hπt x hx, hπt z hz]
    simpa only [hm] using he i s hs x hpx
  refine ⟨t, (Finset.card_filter_le _ _).trans hcard, htmem, ?_⟩
  intro x hx
  refine ⟨hπt x hx, ENNReal.eq_inv_of_mul_eq_one_left ?_⟩
  have hconst (z : X) (hz : z ∈ t) : κ y {z} = κ y {x} :=
    le_antisymm (hle z hz x hx) (hle x hx z hz)
  have hnull : κ y (t : Set X)ᶜ = 0 := htmem
  have hm := measure_of_measure_compl_eq_zero hnull
  rw [degree_mass, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, measure_univ] at hm
  rw [mul_comm]
  exact hm

end LightMixing
end

/-! ## LightMixing.DegreeErgodic -/

/-! # The degree is constant in an ergodic extension -/

section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped ENNReal ProbabilityTheory Topology

namespace LightMixing

variable {G X Y ι : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] {T : Mixing.System G X} {U : Mixing.System G Y}

/-- The conditional weight of the observed point is a measurable function. -/
theorem degree_measurable_atom (f : X → Y) (hf : Measurable f)
    (κ : Kernel Y X) [IsMarkovKernel κ] : Measurable (fun x ↦ κ (f x) {x}) := by
  have he : MeasurableSet {w : X × X | w.2 = w.1} :=
    measurableSet_eq_fun measurable_snd measurable_fst
  have h : Measurable (fun x : X ↦ (Kernel.id ×ₖ κ.comap f hf) x {w : X × X | w.2 = w.1}) :=
    (Kernel.id ×ₖ κ.comap f hf).measurable_coe he
  convert h using 1
  funext x
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left he]
  rfl

variable [MeasurableEq Y] [Nonempty X] [Fintype ι] [Nonempty ι] {w : ι → ℝ} {S : ι → X ≃ᵐ X}

/-- The canonical conditional measures of a factor carrying the finite support tests. -/
theorem RecordsFiniteSupports.conditional_degree (F : FactorMap T U)
    (h : RecordsFiniteSupports T.measure F.toFun w S)
    (hw : ∀ i, 0 < w i) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure) :
    ∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card ≤ Fintype.card ι ∧
      (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
      ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (s.card : ℝ≥0∞)⁻¹ :=
  h.ae_uniform_degree hw hS F.preserves.measurable _ _ F.comp_conditionalKernel
    F.ae_conditionalKernel_fibre

/-- Ergodicity makes the degree independent of the point of the factor.
No commutativity of the acting group is used. -/
theorem RecordsFiniteSupports.ergodic_degree (F : FactorMap T U)
    (h : RecordsFiniteSupports T.measure F.toFun w S)
    (hw : ∀ i, 0 < w i) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hT : T.IsErgodic) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card ι ∧
      ∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card = n ∧ (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
        ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (n : ℝ≥0∞)⁻¹ := by
  let κ := F.conditionalKernel
  let a : X → ℝ≥0∞ := fun x ↦ κ (F.toFun x) {x}
  have ha : Measurable a := degree_measurable_atom _ F.preserves.measurable _
  have hinv (g : G) : a ∘ T.act g =ᵐ[T.measure] a := by
    have hleft : Function.LeftInverse (T.act g⁻¹) (T.act g) := by
      intro x
      change (T.act g⁻¹ ∘ T.act g) x = x
      rw [← T.act_mul, inv_mul_cancel, T.act_one]
      rfl
    filter_upwards [F.preserves.quasiMeasurePreserving.ae (F.ae_conditionalKernel_equivariant g)]
      with x hx
    have he : T.act g ⁻¹' {T.act g x} = {x} := by
      ext z
      exact hleft.injective.eq_iff
    change F.conditionalKernel (F.toFun (T.act g x)) {T.act g x} = F.conditionalKernel (F.toFun x) {x}
    rw [show F.toFun (T.act g x) = U.act g (F.toFun x) from congrFun (F.equivariant g) x,
      ← hx, Measure.map_apply (T.preserves g).measurable (measurableSet_singleton _), he]
  obtain ⟨c,hc⟩ := Mixing.System.ae_eq_const_of_invariance hT ha hinv
  have hc' : ∀ᵐ x ∂F.conditionalKernel ∘ₘ U.measure, a x = c := by
    rw [F.comp_conditionalKernel]
    exact hc
  have hdeg : ∀ᵐ y ∂U.measure, ∃ s : Finset X,
      0 < s.card ∧ s.card ≤ Fintype.card ι ∧ (s.card : ℝ≥0∞)⁻¹ = c ∧
      (∀ᵐ x ∂κ y, x ∈ s) ∧ ∀ x ∈ s, F.toFun x = y ∧ κ y {x} = (s.card : ℝ≥0∞)⁻¹ := by
    filter_upwards [Measure.ae_ae_of_ae_comp hc', h.conditional_degree F hw hS] with y hy hd
    obtain ⟨s,hs,hmem,hatom⟩ := hd
    obtain ⟨x,hx,hcx⟩ := (hmem.and hy).exists
    refine ⟨s, Finset.card_pos.mpr ⟨x,hx⟩, hs, ?_, hmem, hatom⟩
    obtain ⟨hπ,hx'⟩ := hatom x hx
    change F.conditionalKernel (F.toFun x) {x} = c at hcx
    rw [hπ,hx'] at hcx
    exact hcx
  obtain ⟨_,s,hs,hb,he,_⟩ := hdeg.exists
  refine ⟨s.card,hs,hb,?_⟩
  filter_upwards [hdeg] with y hy
  obtain ⟨t,_,_,ht,htmem,htatom⟩ := hy
  have heq := congrArg (fun x : ℝ≥0∞ ↦ x⁻¹) (ht.trans he.symm)
  simp only [inv_inv] at heq
  have hcard : t.card = s.card := by exact_mod_cast heq
  exact ⟨t,hcard,htmem,by rw [← hcard]; exact htatom⟩

end LightMixing
end

/-! ## LightMixing.DegreeTheorem -/

/-! # Proposition 4.1 on the support factor -/

section

open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing ENNReal ProbabilityTheory Topology

namespace LightMixing

variable {G X Y ι : Type*} [CommGroup G] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y] [Fintype ι] [Nonempty ι]
    {T : Mixing.System G X} {U : Mixing.System G Y}

/-- Proposition 4.1. The factor map can present the support factor modulo null sets
or any larger factor. Its measure disintegration is canonical. -/
theorem proposition4_1 (F : FactorMap T U)
    (hF : ∀ A : Set X, MeasurableSet[T.supportSigma (freeUltrafilters G)] A →
      ∃ B : Set Y, MeasurableSet B ∧ A =ᵐ[T.measure] F.toFun ⁻¹' B)
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (S : ι → X ≃ᵐ X) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ f, ultrafilterOperator T.koopmanRep p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f) :
    ((1 : ℝ) / Fintype.card ι ≤ ∑ i, w i ^ 2) ∧
    (∃ q ∈ freeUltrafilters G, T.IsPartiallyRigidAlong q (∑ i, w i ^ 2)) ∧
    (∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card ≤ Fintype.card ι ∧
      (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
      ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (s.card : ℝ≥0∞)⁻¹) ∧
    (T.IsErgodic → ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card ι ∧
      ∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card = n ∧ (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
        ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (n : ℝ≥0∞)⁻¹) := by
  have hr := recordsFiniteSupports_of_operator T _ hp w S hS hlim F.toFun hF
  have hu := finiteRectangleLimit_of_operator T p w (fun i ↦ S i) hS hlim
  exact ⟨degree_weight_bound w hw1, hu.isPartiallyRigidAlong hp hw hS,
    hr.conditional_degree F hw hS, hr.ergodic_degree F hw hS⟩

end LightMixing
end

/-! ## LightMixing.SupportDegree -/

/-! # Proposition 4.1 with the support model and the escaping sequence constructed -/

section
open MeasureTheory ProbabilityTheory Filter Set Mixing
open scoped Mixing ENNReal ProbabilityTheory Topology

namespace LightMixing

variable {G X ι : Type*} [CommGroup G] [Countable G] [MeasurableSpace X]
  [StandardBorelSpace X] [Nonempty X] [Fintype ι] [Nonempty ι]

/-- For the support factor itself. No model, kernel, or partial rigidity
sequence is assumed in the hypotheses. -/
theorem degree_on_support (T : Mixing.System G X)
    {p : Ultrafilter G} (hp : p ∈ freeUltrafilters G)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (S : ι → X ≃ᵐ X) (hS : ∀ i, MeasurePreserving (S i) T.measure T.measure)
    (hlim : ∀ f, ultrafilterOperator T.koopmanRep p f =
      ∑ i, w i • Lp.compMeasurePreserving (S i) (hS i) f) :
    ((1 : ℝ) / Fintype.card ι ≤ ∑ i, w i ^ 2) ∧
    PartialRigiditySequence T (∑ i, w i ^ 2) ∧
    ∃ (U : Mixing.System G (G × ℕ → ℂ)) (F : FactorMap T U),
      U.IsSupportGenerated (freeUltrafilters G) ∧
      @Measurable X _ (T.supportSigma (freeUltrafilters G)) _ F.toFun ∧
      (∀ A : Set X, MeasurableSet[T.supportSigma (freeUltrafilters G)] A →
        ∃ B, MeasurableSet B ∧ A =ᵐ[T.measure] F.toFun ⁻¹' B) ∧
      (∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card ≤ Fintype.card ι ∧
        (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
        ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (s.card : ℝ≥0∞)⁻¹) ∧
      (T.IsErgodic → ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card ι ∧
        ∀ᵐ y ∂U.measure, ∃ s : Finset X, s.card = n ∧ (∀ᵐ x ∂F.conditionalKernel y, x ∈ s) ∧
          ∀ x ∈ s, F.toFun x = y ∧ F.conditionalKernel y {x} = (n : ℝ≥0∞)⁻¹) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by finiteness⟩
  obtain ⟨U,F,hg,hm,hF⟩ := T.exists_standard_support (freeUltrafilters G)
  obtain ⟨hb,_,hs,he⟩ := proposition4_1 F hF hp w hw hw1 S hS hlim
  have hr := finiteRectangleLimit_of_operator T p w (fun i ↦ S i) hS hlim
  exact ⟨hb,hr.partialRigiditySequence hp hw hS,U,F,hg,hm,hF,hs,he⟩

end LightMixing
end
