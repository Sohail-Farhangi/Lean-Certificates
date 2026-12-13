module
public import Szemeredi.GraphAbsoluteSeed

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology Classical

namespace Szemeredi.Graph

/-! # Hierarchical support with locally absolutely continuous observations -/

namespace Hierarchy
open Seeds ProbabilityTheory MeasurableSpace

variable {J Y I : Type} [PartialOrder J] [MeasurableSpace Y] [Fintype J] [Fintype I]
  {ρ σ ω : ProbabilityMeasure (Cell J Y)} {S : Set J} (K : Keys ρ)

def LocalNull (ρ ω : ProbabilityMeasure (Cell J Y)) (S : Set J) : Prop :=
  ∀ E, MeasurableSet[field Y S] E → (ρ : Measure (Cell J Y)) E = 0 →
    (ω : Measure (Cell J Y)) E = 0

omit [PartialOrder J] [Fintype I] in
theorem LocalNull.extend (h : LocalNull ρ ω S)
    {E : Set (World J Y)} (he : MeasurableSet E)
    (hs : ∀ v : Aux J, MeasurableSet[field Y S] ((fun x => (x,v)) ⁻¹' E)) :
    extended ρ E = 0 → extended ω E = 0 := by
  rw [Measure.prod_apply_symm he, Measure.prod_apply_symm he,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right he),
    lintegral_eq_zero_iff (measurable_measure_prodMk_right he)]
  intro hv
  filter_upwards [hv] with v hzero
  exact h _ (hs v) hzero

omit [Fintype J] [Fintype I] in
theorem Keys.input_section (v : Aux J) :
    Measurable[field Y S,localField K.info S] (fun x => (x,v)) := by
  apply measurable_iff_comap_le.mpr
  simp only [localField,MeasurableSpace.comap_iSup]
  refine iSup_le fun j => iSup_le fun hj => ?_
  rw [info,Szemeredi.Seeds.observed,MeasurableSpace.comap_comp]
  exact (K.meas_section hj v).comap_le

omit [Fintype I] in
theorem Keys.local_null (h : LocalNull ρ ω S)
    (E : Set (World J Y)) (he : MeasurableSet[localField K.info S] E) :
    extended ρ E = 0 → extended ω E = 0 :=
  h.extend (localField_le _ K.info_le S _ he) fun v => K.input_section v he

omit [Fintype J] [Fintype I] in
theorem Keys.read_lower {f : World J Y → Cell J Y}
    (hf : ∀ j, Measurable[localField K.info (Iic j)] (fun z => f z j))
    (hs : IsLowerSet S) :
    Measurable[localField K.info S,field Y S] f := by
  apply measurable_iff_comap_le.mpr
  simp only [field,localField,MeasurableSpace.comap_iSup]
  refine iSup_le fun j => iSup_le fun hj => ?_
  rw [coordinate,MeasurableSpace.comap_comp]
  exact (hf j).comap_le.trans (iSup_le fun i => iSup_le fun hi =>
    le_localField K.info (hs (mem_Iic.mp hi) hj))

omit [Fintype I] in
theorem Keys.recover_event {f : World J Y → Cell J Y}
    (hf : ∀ j, Measurable[localField K.info (Iic j)] (fun z => f z j))
    (hr : f =ᵐ[extended ρ] Prod.fst)
    (hs : IsLowerSet S) (h : LocalNull ρ ω S)
    {E : Set (Cell J Y)} (he : MeasurableSet[field Y S] E) :
    f ⁻¹' E =ᵐ[extended ω] Prod.fst ⁻¹' E := by
  have hd := K.read_lower hf hs he
  have ht := field_le Y S E he
  have hx := localField_le _ K.info_le S _ hd
  suffices hq : ∀ᵐ z ∂extended ω, f z ∈ E ↔ z.1 ∈ E from
    hq.mono fun _ hz => propext hz
  rw [ae_iff]
  refine h.extend (hx.iff (ht.preimage measurable_fst)).compl
    (fun v => ((K.input_section v hd).iff he).compl) ?_
  rw [← ae_iff]
  filter_upwards [hr] with z hz
  rw [hz]

variable [StandardBorelSpace Y]

/-- In Lemma 4.1, agreeing marginals may be replaced by local absolute
continuity, as used in the removal argument in Appendix A. No reference
assumption at all is required on nodes outside the observed lower sets. -/
theorem support_ac (h : Hierarchy ρ σ)
    {S : I → Set J} (hs : ∀ i, IsLowerSet (S i))
    (hac : ∀ i, LocalNull ρ ω (S i))
    (E : I → Set (Cell J Y)) (he : ∀ i, MeasurableSet[field Y (S i)] (E i))
    (hp : 0 < (ω : Measure (Cell J Y)) (⋂ i, E i)) :
    0 < (ρ : Measure (Cell J Y)) (⋂ i, E i) := by
  obtain ⟨L⟩ := keys_exist h
  choose g hg hr _ using L.readable h
  let f (z : World J Y) (j : J) := g j z
  have ht : f =ᵐ[extended ρ] Prod.fst := (ae_all_iff.mpr hr).mono fun _ hx => funext hx
  have hw : f ⁻¹' (⋂ i, E i) =ᵐ[extended ω] Prod.fst ⁻¹' (⋂ i, E i) := by
    have ht' (i : I) := L.recover_event hg ht (hs i) (hac i) (he i)
    filter_upwards [ae_all_iff.mpr ht'] with z hz
    apply propext
    simp only [mem_preimage,mem_iInter]
    exact forall_congr' fun i => iff_of_eq (hz i)
  have hm : MeasurableSet (⋂ i, E i) := MeasurableSet.iInter fun i => field_le _ _ _ (he i)
  have hh (ν : ProbabilityMeasure (Cell J Y)) :
      MeasurePreserving Prod.fst (extended ν) (ν : Measure (Cell J Y)) := measurePreserving_fst
  rw [← (hh ω).measure_preimage hm.nullMeasurableSet,← measure_congr hw, preimage_iInter] at hp
  have hE : f ⁻¹' (⋂ i, E i) =ᵐ[extended ρ] Prod.fst ⁻¹' (⋂ i, E i) :=
    ht.mono fun _ hz => by simp [hz]
  rw [← (hh ρ).measure_preimage hm.nullMeasurableSet,← measure_congr hE, preimage_iInter]
  exact LocalAC.support L.info (fun j => CountablyGenerated.comap (L.key j)) L.info_le
    (L.independent h) S (fun i => L.local_null (hac i)) _
    (fun i => L.read_lower hg (hs i) (he i)) hp


/-- Closed relations transfer for finitely many observations on
arbitrary lower families of nodes, even for a singular witness. -/
theorem closed_ac (h : Hierarchy ρ σ)
    {S : I → Set J} (hs : ∀ i, IsLowerSet (S i))
    (hac : ∀ i, LocalNull ρ ω (S i))
    {X : I → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (f : ∀ i, Cell J Y → X i) (hf : ∀ i, Measurable[field Y (S i)] (f i))
    {C : Set (∀ i, X i)} (hC : IsClosed C)
    (hr : ∀ᵐ z ∂(ρ : Measure (Cell J Y)), (fun i => f i z) ∈ C) :
    ∀ᵐ z ∂(ω : Measure (Cell J Y)), (fun i => f i z) ∈ C := by
  let z := fun x i => f i x
  have hz : Measurable z :=
    Measurable.of_eval fun i => (hf i).mono (field_le Y _) le_rfl
  rw [ae_iff] at hr ⊢
  change (ω : Measure (Cell J Y)) (z ⁻¹' Cᶜ) = 0
  rw [← Measure.map_apply hz hC.isOpen_compl.measurableSet]
  apply measure_null_of_locally_null
  intro y hy
  obtain ⟨U, hU, hsub⟩ := isOpen_pi_iff'.mp hC.isOpen_compl y hy
  have ho : IsOpen (univ.pi U) := isOpen_set_pi finite_univ fun i _ => (hU i).1
  refine ⟨univ.pi U, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds fun i _ => (hU i).2), ?_⟩
  rw [Measure.map_apply hz ho.measurableSet]
  let E := fun i => f i ⁻¹' U i
  have hp : z ⁻¹' univ.pi U = ⋂ i, E i := by
    ext x
    simp only [z, E, mem_preimage, Set.mem_pi, mem_univ, forall_const, mem_iInter]
  rw [hp]
  by_contra hw
  have hpos := support_ac h hs hac E (fun i => hf i (hU i).1.measurableSet)
    (pos_iff_ne_zero.mpr hw)
  have ht : (⋂ i, E i) ⊆ z ⁻¹' Cᶜ := hp ▸ preimage_mono hsub
  exact hpos.ne' (measure_mono_null ht hr)

omit [PartialOrder J] [Fintype J] [Fintype I] [StandardBorelSpace Y] in
theorem null_of_agreed (h : agreed ρ ω S) : LocalNull ρ ω S :=
  fun E he hz => (h E he).trans hz

end Hierarchy

end Szemeredi.Graph
