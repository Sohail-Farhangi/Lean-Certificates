module
public import Szemeredi.Support
public import Szemeredi.ArrayRealization

@[expose] public section
noncomputable section

open MeasureTheory Set MeasurableSpace ProbabilityTheory Filter
open scoped Topology ENNReal

/-! # Support under local absolute continuity

In Appendix A the singular law only needs to preserve null sets on
each separate observed field. For this variant the conditional
probabilities have to be computed under the reference law, and only
the almost-sure convergence is transported to the second law. -/

namespace Szemeredi.Seeds.LocalAC

variable {J Ω : Type*} [Fintype J] [m₀ : MeasurableSpace Ω]
  (m : J → MeasurableSpace Ω) (hm : ∀ j, m j ≤ m₀)
  (cg : ∀ j, @CountablyGenerated Ω (m j))

variable {ρ ω : Measure Ω} [IsProbabilityMeasure ρ]

/-- The mass identity for the conditional expectation of an event on its local box. -/
private lemma local_mass (hm : ∀ j, m j ≤ m₀) {S : Set J} {E : Set Ω}
    (hE : MeasurableSet[localField m S] E) (n : ℕ) (x : Ω) :
    ρ.real (box m cg S n x ∩ E) = ρ.real (box m cg S n x) *
      ρ[E.indicator (1 : Ω → ℝ) | filtration m cg hm S n] x := by
  let D := box m cg S n x
  let 𝓕 := filtration m cg hm S
  let f := E.indicator (1 : Ω → ℝ)
  have hD : MeasurableSet[𝓕 n] D := box_meas m cg S n x
  have hE' : MeasurableSet E := localField_le m hm S _ hE
  have hf : Integrable f ρ := (integrable_const (1 : ℝ)).indicator hE'
  have hconst : EqOn ρ[f | 𝓕 n] (fun _ => ρ[f | 𝓕 n] x) D :=
    fun _ hy => eq_of_box m cg hy stronglyMeasurable_condExp.measurable
  calc
    ρ.real (D ∩ E) = ∫ y in D, f y ∂ρ := by
      rw [show f = E.indicator 1 from rfl, setIntegral_indicator hE']
      change _ = ∫ _ in D ∩ E, (1 : ℝ) ∂ρ
      rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ y in D, ρ[f | 𝓕 n] y ∂ρ := (setIntegral_condExp (𝓕.le n) hf hD).symm
    _ = ∫ _ in D, ρ[f | 𝓕 n] x ∂ρ :=
      setIntegral_congr_fun (𝓕.le n _ hD) hconst
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

/-- Conditioning on an entire box leaves the local conditional probability unchanged.
Independence is used only between the observation's nodes and the remaining nodes. -/
private lemma global_mass (hm : ∀ j, m j ≤ m₀) (hρ : iIndep m ρ)
    {U S : Set J} (hS : S ⊆ U) {E : Set Ω} (hE : MeasurableSet[localField m S] E)
    (n : ℕ) (x : Ω) :
    ρ.real (box m cg U n x ∩ E) = ρ.real (box m cg U n x) *
      ρ[E.indicator (1 : Ω → ℝ) | filtration m cg hm S n] x := by
  let D := box m cg S n x
  let R := box m cg (U \ S) n x
  have hu : box m cg U n x = D ∩ R := by
    have he : S ∪ (U \ S) = U := by ext j; simp; grind
    change box m cg U n x = _
    unfold D R box
    rw [← Set.biInter_union, he]
  have hD : MeasurableSet[localField m S] D := box_local m cg S n x
  have hR : MeasurableSet[localField m (U \ S)] R := box_local m cg (U \ S) n x
  have hI : Indep (localField m S) (localField m (U \ S)) ρ :=
    indep_iSup_of_disjoint hm hρ disjoint_sdiff_right
  have hsplit : ∀ L, MeasurableSet[localField m S] L →
      ρ.real (L ∩ R) = ρ.real L * ρ.real R := by
    intro L hL
    rw [measureReal_def, measureReal_def, measureReal_def, (Indep_iff _ _ _).mp hI _ _ hL hR,
      ENNReal.toReal_mul]
  rw [hu, inter_right_comm D R E, hsplit _ (hD.inter hE), hsplit _ hD,
    local_mass m cg hm hE n x, mul_right_comm]


omit [Fintype J] in
private lemma convergence (hm : ∀ j, m j ≤ m₀) {S : Set J} {E : Set Ω}
    (hE : MeasurableSet[localField m S] E)
    (hac : ∀ D, MeasurableSet[localField m S] D → ρ D = 0 → ω D = 0) :
    ∀ᵐ x ∂ω, Tendsto (fun n => ρ[E.indicator (1 : Ω → ℝ) | filtration m cg hm S n] x)
      atTop (𝓝 (E.indicator (1 : Ω → ℝ) x)) := by
  have hf : Integrable (E.indicator (1 : Ω → ℝ)) ρ :=
    (integrable_const (1 : ℝ)).indicator (localField_le m hm S _ hE)
  have hm' (n) : Measurable[localField m S]
      ρ[E.indicator (1 : Ω → ℝ) | filtration m cg hm S n] :=
    stronglyMeasurable_condExp.measurable.mono (filtration_le m cg hm S n) le_rfl
  have ht : Measurable[localField m S] (E.indicator (1 : Ω → ℝ)) := by
    let _ := localField m S
    exact measurable_one.indicator hE
  rw [ae_iff]
  refine hac _ (by
    let _ := localField m S
    exact (measurableSet_tendsto_fun (l := atTop) hm' ht).compl) ?_
  rw [← ae_iff]
  apply Integrable.tendsto_ae_condExp hf
  rw [filtration_full m cg hm S]
  exact stronglyMeasurable_const.indicator hE

omit [IsProbabilityMeasure ρ] in
private lemma global_nonzero (hρ : iIndep m ρ) (U : Set J)
    (heq : ∀ j ∈ U, ∀ D, MeasurableSet[m j] D → ρ D = 0 → ω D = 0) :
    ∀ᵐ x ∂ω, ∀ n, ρ (box m cg U n x) ≠ 0 := by
  classical
  refine ae_all_iff.mpr fun n => ?_
  have h : ∀ᵐ x ∂ω, ∀ j, ω (atom m cg n x j) ≠ 0 :=
    ae_all_iff.mpr (atom_ae m cg ω n)
  filter_upwards [h] with x hx
  have hs : box m cg U n x = ⋂ j ∈ U.toFinset, atom m cg n x j := by simp [box]
  have ha : ∀ j, MeasurableSet[m j] (atom m cg n x j) :=
    fun j => level_le m cg n j _ (atom_meas m cg n x j)
  rw [hs, hρ.meas_biInter (fun j _ => ha j)]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => fun hz => hx j (heq j (by simpa using hj) _ (ha j) hz)

include cg in
/-- Transfer of support for finitely many observations of independent seeds.
The witness may be singular on the full space. It suffices that it gives zero mass
to null events in the individual observed subfamilies. -/
theorem support (hm : ∀ j, m j ≤ m₀) (hρ : iIndep m ρ)
    {I : Type*} [Fintype I] (S : I → Set J)
    (heq : ∀ i D, MeasurableSet[localField m (S i)] D → ρ D = 0 → ω D = 0)
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet[localField m (S i)] (E i))
    (hw : 0 < ω (⋂ i, E i)) : 0 < ρ (⋂ i, E i) := by
  let U := ⋃ i, S i
  let p (i : I) (n : ℕ) (x : Ω) :=
    ρ[(E i)ᶜ.indicator (1 : Ω → ℝ) | filtration m cg hm (S i) n] x
  have ht : ∀ᵐ x ∂ω, ∀ i, Tendsto (fun n => p i n x) atTop
      (𝓝 ((E i)ᶜ.indicator (1 : Ω → ℝ) x)) :=
    ae_all_iff.mpr fun i => convergence m cg hm (hE i).compl (heq i)
  have hn : ∀ᵐ x ∂ω, ∀ n, ρ (box m cg U n x) ≠ 0 := by
    apply global_nonzero m cg hρ U
    intro j hj D hD
    obtain ⟨i, hi⟩ := mem_iUnion.mp hj
    exact heq i _ (le_localField m hi _ hD)
  obtain ⟨x, hx, hconv, hbox⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hw.ne'
    (ae_restrict_of_ae (ht.and hn))
  have hlim : Tendsto (fun n => ∑ i, p i n x) atTop (𝓝 (0 : ℝ)) := by
    have hs := tendsto_finsetSum Finset.univ (fun i _ => hconv i)
    have hz : ∀ i, (E i)ᶜ.indicator (1 : Ω → ℝ) x = 0 :=
      fun i => indicator_of_notMem (notMem_compl_iff.mpr (mem_iInter.mp hx i)) _
    simpa only [hz, Finset.sum_const_zero] using hs
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  let D := box m cg U n x
  have hpos : 0 < ρ.real D := ENNReal.toReal_pos (hbox n) (measure_ne_top _ _)
  have hmass : ∀ i, ρ.real (D ∩ (E i)ᶜ) = ρ.real D * p i n x := fun i =>
    global_mass m cg hm hρ (subset_iUnion S i) (hE i).compl n x
  have hu : ρ.real (⋃ i, D ∩ (E i)ᶜ) < ρ.real D := by
    refine lt_of_le_of_lt (measureReal_iUnion_fintype_le _) ?_
    simp_rw [hmass, ← Finset.mul_sum]
    exact mul_lt_of_lt_one_right hpos hn
  have sub : D ⊆ (⋂ i, E i) ∪ (⋃ i, D ∩ (E i)ᶜ) := by
    intro y hy
    by_cases h : y ∈ ⋂ i, E i
    · exact Or.inl h
    rw [mem_iInter, not_forall] at h
    obtain ⟨i, hi⟩ := h
    exact Or.inr (mem_iUnion.mpr ⟨i, hy, hi⟩)
  apply pos_iff_ne_zero.mpr
  intro hz
  have hle := (measureReal_mono (μ := ρ) sub).trans (measureReal_union_le _ _)
  rw [((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hz), zero_add] at hle
  exact hu.not_ge hle

include cg in
/-- Any closed relation among finitely many locally measurable observations
transfers from the reference law to a witness with the specified marginals. -/
theorem closed (hm : ∀ j, m j ≤ m₀) (hρ : iIndep m ρ)
    {I : Type*} [Fintype I] (S : I → Set J)
    (heq : ∀ i D, MeasurableSet[localField m (S i)] D → ρ D = 0 → ω D = 0)
    {Y : I → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    (f : ∀ i, Ω → Y i) (hf : ∀ i, Measurable[localField m (S i)] (f i))
    {C : Set (∀ i, Y i)} (hC : IsClosed C)
    (hr : ∀ᵐ x ∂ρ, (fun i => f i x) ∈ C) :
    ∀ᵐ x ∂ω, (fun i => f i x) ∈ C := by
  let z := fun x i => f i x
  have hz : Measurable z :=
    Measurable.of_eval (fun i => (hf i).mono (localField_le m hm _) le_rfl)
  rw [ae_iff] at hr ⊢
  change ω (z ⁻¹' Cᶜ) = 0
  rw [← Measure.map_apply hz hC.isOpen_compl.measurableSet]
  apply measure_null_of_locally_null
  intro y hy
  obtain ⟨U, hU, hsub⟩ := isOpen_pi_iff'.mp hC.isOpen_compl y hy
  have ho : IsOpen (univ.pi U) :=
    isOpen_set_pi (finite_univ) fun i _ => (hU i).1
  refine ⟨univ.pi U, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds fun i _ => (hU i).2), ?_⟩
  rw [Measure.map_apply hz ho.measurableSet]
  let E := fun i => f i ⁻¹' U i
  have hp : z ⁻¹' univ.pi U = ⋂ i, E i := by
    ext x
    simp only [z, E, mem_preimage, Set.mem_pi, mem_univ, forall_const, mem_iInter]
  rw [hp]
  by_contra hw
  have hpos := support m cg hm hρ S heq E
    (fun i => hf i (hU i).1.measurableSet) (pos_iff_ne_zero.mpr hw)
  have hs : (⋂ i, E i) ⊆ z ⁻¹' Cᶜ := hp ▸ preimage_mono hsub
  exact hpos.ne' (measure_mono_null hs hr)

end Szemeredi.Seeds.LocalAC
