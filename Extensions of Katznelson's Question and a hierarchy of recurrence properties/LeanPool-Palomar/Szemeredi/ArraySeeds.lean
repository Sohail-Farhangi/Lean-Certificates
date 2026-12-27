module
public import Szemeredi.ArrayFreeze

/-!
# Recombination of independent seeds

The cut used for enlargement is measure preserving on the product of
two copies. This proof needs no absolute continuity between the seed
laws of the reference and the witness.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set MeasurableSpace ProbabilityTheory

namespace Szemeredi.Seeds

variable {Ω : Type*} {m r : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem recombine_mp (hm : m ≤ m₀) (hr : r ≤ m₀) (hall : m₀ = m ⊔ r)
    (hi : Indep m r μ) {T : Ω × Ω → Ω} (ht : Measurable T)
    (h₁ : ∀ A, MeasurableSet[m] A → ∀ x y, T (x,y) ∈ A ↔ x ∈ A)
    (h₂ : ∀ A, MeasurableSet[r] A → ∀ x y, T (x,y) ∈ A ↔ y ∈ A) :
    MeasurePreserving T (μ.prod μ) μ := by
  let C := {D : Set Ω | ∃ A B, MeasurableSet[m] A ∧ MeasurableSet[r] B ∧ D = A ∩ B}
  have hC : IsPiSystem C := by
    rintro _ ⟨A,B,hA,hB,rfl⟩ _ ⟨D,E,hD,hE,rfl⟩ _
    exact ⟨A ∩ D,B ∩ E,hA.inter hD,hB.inter hE,by ext; simp; tauto⟩
  have hg : m₀ = generateFrom C := by
    refine le_antisymm (hall.le.trans (sup_le ?_ ?_)) (generateFrom_le ?_)
    · intro D h
      exact measurableSet_generateFrom ⟨D,univ,h,.univ,(inter_univ D).symm⟩
    · intro D h
      exact measurableSet_generateFrom ⟨univ,D,.univ,h,(univ_inter D).symm⟩
    · rintro _ ⟨A,B,hA,hB,rfl⟩
      exact (hm _ hA).inter (hr _ hB)
  refine ⟨ht, ext_of_generate_finite C hg hC ?_ (by simp)⟩
  rintro _ ⟨A,B,hA,hB,rfl⟩
  have he : T ⁻¹' (A ∩ B) = A ×ˢ B := by
    ext ⟨x,y⟩
    exact and_congr (h₁ A hA x y) (h₂ B hB x y)
  rw [Measure.map_apply ht ((hm _ hA).inter (hr _ hB)), he, Measure.prod_prod,
    (Indep_iff _ _ _).mp hi _ _ hA hB]

namespace Independent

variable {J : Type*} {X : J → Type*} [∀ j, MeasurableSpace (X j)]

abbrev factor (X : J → Type*) [∀ j, MeasurableSpace (X j)] (j : J) :
    MeasurableSpace (∀ i, X i) :=
  MeasurableSpace.comap (fun x => x j) inferInstance

def cut (S : Set J) (z : (∀ i, X i) × (∀ i, X i)) (j : J) : X j := by
  classical
  exact if j ∈ S then z.1 j else z.2 j

theorem measurable_cut (S : Set J) : Measurable (cut (X := X) S) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j ∈ S
  · simp only [cut,ite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [cut,ite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_snd

abbrev agrees (x y : ∀ j, X j) : MeasurableSpace (∀ j, X j) where
  MeasurableSet' A := x ∈ A ↔ y ∈ A
  measurableSet_empty := by simp
  measurableSet_compl _ h := not_congr h
  measurableSet_iUnion _ h := by simp only [mem_iUnion]; exact exists_congr h

theorem fixed {S : Set J} {x y : ∀ j, X j} (h : ∀ j ∈ S, x j = y j)
    {A : Set (∀ j, X j)} (hA : MeasurableSet[localField (factor X) S] A) :
    x ∈ A ↔ y ∈ A := by
  have he : localField (factor X) S ≤ agrees x y := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    rintro _ ⟨D,_,rfl⟩
    change x j ∈ D ↔ y j ∈ D
    rw [h j hj]
  exact he A hA

theorem cut_fixed (S : Set J) (A : Set (∀ j, X j)) (hA : MeasurableSet[localField (factor X) S] A)
    (x y : ∀ j, X j) : cut S (x,y) ∈ A ↔ x ∈ A :=
  fixed (fun j hj => by simp [cut,hj]) hA

theorem factor_le (j : J) : factor X j ≤ (inferInstance : MeasurableSpace (∀ j, X j)) :=
  (measurable_pi_apply j).comap_le

theorem cut_mp {ρ : Measure (∀ j, X j)} [IsProbabilityMeasure ρ]
    (hρ : iIndep (factor X) ρ) (S : Set J) :
    MeasurePreserving (cut S) (ρ.prod ρ) ρ := by
  have h₁ := localField_le (factor X) factor_le S
  have h₂ := localField_le (factor X) factor_le Sᶜ
  refine recombine_mp h₁ h₂ ?_ (indep_iSup_of_disjoint factor_le hρ disjoint_compl_right)
    (measurable_cut _) (cut_fixed S) ?_
  · refine le_antisymm (iSup_le fun j => ?_) (sup_le h₁ h₂)
    by_cases h : j ∈ S
    · exact (le_localField (factor X) h).trans le_sup_left
    · exact (le_localField (factor X) (show j ∈ Sᶜ from h)).trans le_sup_right
  · intro A hA x y
    exact fixed (fun j hj => by simp [cut,show j ∉ S from hj]) hA

/-- Freezing the second draw reduces every observable to the intersection
of its own seed set with the set retained by the first draw. -/
theorem section_meas {S V W : Set J} (h : V ∩ S ⊆ W) (y : ∀ j, X j)
    {A : Set (∀ j, X j)} (hA : MeasurableSet[localField (factor X) V] A) :
    MeasurableSet[localField (factor X) W] ((fun x => cut S (x,y)) ⁻¹' A) := by
  let f := fun x => cut S (x,y)
  have he : (localField (factor X) V).comap f ≤ localField (factor X) W := by
    simp only [localField, comap_iSup]
    refine iSup_le fun j => iSup_le fun hj => ?_
    rw [factor,comap_comp]
    by_cases hs : j ∈ S
    · simp only [f,Function.comp_def,cut,ite_eq_left hs]
      exact le_localField (factor X) (h ⟨hj,hs⟩)
    · simp only [f,Function.comp_def,cut,ite_eq_right hs,comap_const]
      exact bot_le
  exact he _ ⟨A,hA,rfl⟩

end Independent
end Szemeredi.Seeds
