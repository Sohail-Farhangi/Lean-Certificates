module
public import Szemeredi.ArrayAgreement
public import Szemeredi.MomentsRealization

/-!
# Exact seed realization of a finite partially ordered hierarchy

Enlarge both the reference and the witness by the same independent
auxiliary uniforms. Randomized inverse keys are independent under the
reference. Local reconstruction holds almost surely under both laws.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph.Hierarchy

open Seeds ProbabilityTheory

variable {J Y : Type} [PartialOrder J] [MeasurableSpace Y] [Fintype J]
  {ρ ω : ProbabilityMeasure (Cell J Y)}

variable (K : Keys ρ)

def Keys.Readable (ω : ProbabilityMeasure (Cell J Y)) (j : J) : Prop :=
  ∃ f : World J Y → Y, Measurable[localField K.info (Iic j)] f ∧
    (∀ᵐ z ∂extended ρ, f z = z.1 j) ∧ (∀ᵐ z ∂extended ω, f z = z.1 j)

theorem Keys.read_step [MeasurableEq Y] (h : Hierarchy ρ ω) (j : J)
    (ih : ∀ i : Iio j, K.Readable ω i.val) : K.Readable ω j := by
  choose f hf hr hw using ih
  let t := fun z => ((fun i => f i z),K.key j z)
  have hs : ∀ i : Iio j, localField K.info (Iic i.val) ≤ localField K.info (Iic j) :=
    fun i => iSup_le fun k => iSup_le fun hk => le_localField K.info
      (show k ∈ Iic j from le_trans hk (le_of_lt i.prop))
  have hm : Measurable[localField K.info (Iic j)] t := by
    let _ := localField K.info (Iic j)
    have hy : Measurable (K.key j) :=
      measurable_iff_comap_le.mpr (le_localField K.info (show j ∈ Iic j from le_rfl))
    exact (Measurable.of_eval (fun i => (hf i).mono (hs i) le_rfl)).prodMk hy
  refine ⟨K.draw j ∘ t,(K.md j).comp hm,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hr,K.recovers j] with z hz he
    have ht : t z = (below j z.1,K.key j z) := Prod.ext (funext hz) rfl
    rw [Function.comp_apply,ht,he]
  · filter_upwards [ae_all_iff.mpr hw,K.recovers_witness h j] with z hz he
    have ht : t z = (below j z.1,K.key j z) := Prod.ext (funext hz) rfl
    rw [Function.comp_apply,ht,he]

theorem Keys.readable [MeasurableEq Y] (h : Hierarchy ρ ω) (j : J) : K.Readable ω j := by
  by_contra hn
  let D := {i | ¬ K.Readable ω i}
  obtain ⟨k,hk,hmin⟩ := (toFinite D).exists_minimal ⟨j,hn⟩
  exact hk (K.read_step h k fun i => by
    by_contra hi
    exact (not_le_of_gt i.prop) (hmin hi (le_of_lt i.prop)))

theorem Keys.read [MeasurableEq Y] (h : Hierarchy ρ ω) :
    ∃ f : World J Y → Cell J Y,
      (∀ j, Measurable[localField K.info (Iic j)] (fun x => f x j)) ∧
      MeasurePreserving f (extended ρ) (ρ : Measure (Cell J Y)) ∧
      MeasurePreserving f (extended ω) (ω : Measure (Cell J Y)) := by
  choose g hg hr hw using K.readable h
  let f := fun z j => g j z
  have hf : Measurable f := Measurable.of_eval fun j =>
    (hg j).mono (localField_le _ K.info_le _) le_rfl
  refine ⟨f,hg,⟨hf,?_⟩,⟨hf,?_⟩⟩
  · have he : f =ᵐ[extended ρ] Prod.fst := by
      filter_upwards [ae_all_iff.mpr hr] with _ he
      exact funext he
    rw [Measure.map_congr he]
    exact measurePreserving_fst.map_eq
  · have he : f =ᵐ[extended ω] Prod.fst := by
      filter_upwards [ae_all_iff.mpr hw] with _ he
      exact funext he
    rw [Measure.map_congr he]
    exact measurePreserving_fst.map_eq

theorem strongRealization [StandardBorelSpace Y] (h : Hierarchy ρ ω) : StrongRealization ρ ω := by
  obtain ⟨L⟩ := keys_exist h
  obtain ⟨f,hf,hr,hw⟩ := L.read h
  exact ⟨World J Y,inferInstance,L.info,⟨extended ρ,inferInstance⟩,⟨extended ω,inferInstance⟩,f,
    L.info_le,fun j => CountablyGenerated.comap (L.key j),L.independent h,
    fun S hs => L.agree_local S hs,hf,hr,hw⟩

theorem realization [StandardBorelSpace Y] (h : Hierarchy ρ ω) : Realization ρ ω := by
  obtain ⟨Ω,m₀,m,α,β,f,hm,hc,hi,he,hf,hr,hw⟩ := h.strongRealization
  exact ⟨Ω,m₀,m,α,β,f,hm,hc,hi,fun j => he _ (h.agree_lower j),hf,hr,hw⟩

end Szemeredi.Graph.Hierarchy
