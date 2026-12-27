module
public import Szemeredi.ArrayApprox

/-!
# Moving finite observations into the auxiliary reservoir

The test on the selected node is approximated in L¹ using a finite
family of generators. A permutation fixes this family and places all
outside tests in the parent field.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω : Type*} {𝒞 𝒟 : Set (Set Ω)}

/-- Finite intersections, including the empty one. -/
def finiteMeets (𝒟 : Set (Set Ω)) : Set (Set Ω) :=
  {D | ∃ C ⊆ 𝒟, C.Finite ∧ D = ⋂₀ C}

theorem finiteMeets_pi (𝒟 : Set (Set Ω)) : IsPiSystem (finiteMeets 𝒟) := by
  rintro _ ⟨B,hB,hb,rfl⟩ _ ⟨C,hC,hc,rfl⟩ _
  exact ⟨B ∪ C, union_subset hB hC, hb.union hc, (sInter_union B C).symm⟩

theorem generate_finiteMeets (𝒟 : Set (Set Ω)) :
    generateFrom 𝒟 = generateFrom (finiteMeets 𝒟) := by
  refine le_antisymm (generateFrom_mono ?_) (generateFrom_le ?_)
  · exact fun D h => ⟨{D}, singleton_subset_iff.mpr h, finite_singleton _, by simp⟩
  · rintro _ ⟨B,hB,hb,rfl⟩
    exact MeasurableSet.sInter hb.countable fun D hd => measurableSet_generateFrom (hB hd)

theorem fixed_by_events {T : Ω → Ω}
    (hT : ∀ B ∈ 𝒞, T ⁻¹' B = B) {D : Set Ω} (hD : MeasurableSet[generateFrom 𝒞] D) :
    T ⁻¹' D = D := by
  induction D, hD using generateFrom_induction 𝒞 with
  | hC B hB => exact hT B hB
  | empty => simp
  | compl B _ ih => rw [preimage_compl, ih]
  | iUnion f _ ih => rw [preimage_iUnion]; simp_rw [ih]

theorem fixed_by_events_real {T : Ω → Ω} (hT : ∀ B ∈ 𝒞, T ⁻¹' B = B) {g : Ω → ℝ}
    (hg : Measurable[generateFrom 𝒞] g) (w : Ω) : g (T w) = g w := by
  have h : w ∈ T ⁻¹' (g ⁻¹' {g w}) := by
    rw [fixed_by_events hT (hg (measurableSet_singleton (g w)))]
    exact rfl
  exact h

variable {m p r : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A finite family of node generators can be left fixed while a finite
family of outside generators is moved into the strict parent field. -/
def Movable (μ : Measure Ω) (𝒞 𝒟 : Set (Set Ω)) (p : MeasurableSpace Ω) : Prop :=
  ∀ C ⊆ 𝒞, C.Finite → ∀ D ⊆ 𝒟, D.Finite →
    ∃ T : Ω → Ω, @MeasurePreserving Ω Ω m₀ m₀ T μ μ ∧
      (∀ A ∈ C, T ⁻¹' A = A) ∧ ∀ B ∈ D, MeasurableSet[p] (T ⁻¹' B)

theorem reservoir (hm : m ≤ m₀) (hr : r ≤ m₀) (hp : p ≤ m) (hp' : p ≤ r)
    (hc : 𝒞.Countable) (he : m = generateFrom 𝒞) (hf : r = generateFrom 𝒟)
    (hmove : Movable μ 𝒞 𝒟 p) : RelativeTo μ m r p := by
  refine relative_of_centered hm hr hp' fun A hA => ?_
  let f := residual μ p A
  have hi : Integrable f μ := integrable_residual (hm _ hA)
  have hzero : (∫ x, f x ∂μ) = 0 := integral_residual_zero (hp.trans hm) (hm _ hA)
  refine extend_zero hr (hf.trans (generate_finiteMeets 𝒟)) (finiteMeets_pi _) hi hzero ?_
  rintro _ ⟨D,hD,hfin,rfl⟩
  by_contra hn
  let ε := |∫ x in ⋂₀ D, f x ∂μ| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr hn)
  obtain ⟨C,hC,hcf,g,hg,hgi,herr⟩ :=
    finite_approx hm hc he (measurable_residual hp hA) hi hε
  obtain ⟨T,hT,hfix,hgo⟩ := hmove C hC hcf D hD hfin
  have hB : MeasurableSet (⋂₀ D) :=
    hr _ (hf ▸ MeasurableSet.sInter hfin.countable fun B hb => measurableSet_generateFrom (hD hb))
  have hg' : Measurable g :=
    hg.mono ((generateFrom_mono hC).trans (he ▸ hm)) le_rfl
  have heq := mp_setIntegral hT hg' hB
  simp_rw [fixed_by_events_real hfix hg] at heq
  have hmoved : MeasurableSet[p] (T ⁻¹' ⋂₀ D) := by
    rw [preimage_sInter]
    exact MeasurableSet.biInter hfin.countable hgo
  have h₁ := (setIntegral_dist hgi hi (⋂₀ D)).trans_lt herr
  have h₂ := (setIntegral_dist hgi hi (T ⁻¹' ⋂₀ D)).trans_lt herr
  have hz : (∫ x in T ⁻¹' ⋂₀ D, f x ∂μ) = 0 :=
    setIntegral_residual_parent (hp.trans hm) (hm _ hA) hmoved
  rw [heq, hz, sub_zero] at h₂
  have hs := abs_sub_le (∫ x in ⋂₀ D, f x ∂μ) (∫ x in ⋂₀ D, g x ∂μ) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at hs
  unfold ε at h₁ h₂
  linarith

end Szemeredi.Seeds
