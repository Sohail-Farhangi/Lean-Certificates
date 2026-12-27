module
public import Szemeredi.ArrayTable

/-!
# A countable criterion for the limiting hierarchy

An inequality for rational tables implies the full projection identity.
This avoids evaluating any conditional probabilities at a zero-mass atom.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Table

variable {α Ω : Type*} (v : α → Ω → Bool) {G : Set α}

theorem pattern_field (P : Finset α) :
    generated v (P : Set α) ≤ MeasurableSpace.comap (row v P) inferInstance := by
  apply generateFrom_le
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨{z | z (⟨i, hi⟩ : P) = true}, (show Measurable (fun z : P → Bool => z ⟨i, hi⟩) from
    measurable_pi_apply _) (measurableSet_singleton true), rfl⟩

theorem uniform_approx [Nonempty Ω] {P : Finset α} {f : Ω → ℝ}
    (hf : Measurable[generated v (P : Set α)] f) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : (P → Bool) → ℚ, ∀ x, |table v P q x - f x| ≤ ε := by
  let g := fun t => f (Function.invFun (row v P) t)
  choose q hq using fun t : P → Bool =>
    exists_rat_btwn (show g t - ε < g t + ε by linarith)
  refine ⟨q, fun x => ?_⟩
  obtain ⟨D,_,he⟩ := measurableSet_comap.mp
    (pattern_field v P _ (hf (measurableSet_singleton (f x))))
  have hx : row v P x ∈ D := by
    change x ∈ row v P ⁻¹' D
    rw [he]
    exact rfl
  have heq : g (row v P x) = f x := by
    change Function.invFun (row v P) (row v P x) ∈ f ⁻¹' {f x}
    rw [← he, mem_preimage, Function.invFun_eq (f := row v P) ⟨x,rfl⟩]
    exact hx
  obtain ⟨hl,hu⟩ := hq (row v P x)
  rw [heq] at hl hu
  rw [table, abs_le]
  constructor <;> linarith

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem generated_le (hv : ∀ i, Measurable (v i)) (G : Set α) : generated v G ≤ m₀ := by
  apply generateFrom_le
  rintro _ ⟨i,_,rfl⟩
  exact hv i (measurableSet_singleton true)

theorem approx_table (hv : ∀ i, Measurable (v i)) (hG : G.Countable)
    {f : Ω → ℝ} (hf : Measurable[generated v G] f) (hi : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset α, (P : Set α) ⊆ G ∧ ∃ q : (P → Bool) → ℚ,
      ∀ D : Set Ω, |(∫ x in D, table v P q x ∂μ) - ∫ x in D, f x ∂μ| < ε := by
  classical
  have ne := nonempty_of_isProbabilityMeasure μ
  obtain ⟨C,hC,hf',g,hg,hgi,herr⟩ :=
    finite_approx (generated_le v hv G) (hG.image (event v)) rfl hf hi (half_pos hε)
  obtain ⟨S,hS,hs,rfl⟩ := (exists_subset_image_finite_and (f := event v)
    (s := G) (p := fun t => t = C)).mp ⟨C,hC,hf',rfl⟩
  let P := hs.toFinset
  have hP : (P : Set α) = S := hs.coe_toFinset
  have hg' : Measurable[generated v (P : Set α)] g := by rw [hP]; exact hg
  obtain ⟨q,hq⟩ := uniform_approx v hg' (half_pos hε)
  refine ⟨P,hP ▸ hS,q,fun D => ?_⟩
  have ht := integrable_table (μ := μ) v q (fun i _ => hv i)
  have h₁ := (setIntegral_dist ht hgi D).trans
    (integral_mono (ht.sub hgi).abs (integrable_const (ε/2)) hq)
  rw [integral_const, probReal_univ, one_smul] at h₁
  have h₂ := (setIntegral_dist hgi hi D).trans_lt herr
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt h₁ h₂).trans_eq (add_halves _))

theorem score_eq (hv : ∀ i, Measurable (v i)) (A P : Finset α) (q : (P → Bool) → ℚ)
    (D : Finset α) : (∫ x, score v A P q D x ∂μ) =
      (∫ x in gate v D, bit (gate v A) x ∂μ) - ∫ x in gate v D, table v P q x ∂μ := by
  have hm : ∀ K, MeasurableSet (gate v K) := fun K =>
    (generated_le v hv _) _ (gate_meas v (subset_refl _))
  rw [score, integral_indicator (hm D), integral_sub'
    (integrable_bit (hm A)).integrableOn (integrable_table v q (fun i _ => hv i)).integrableOn]

/-- Every outside gate is dominated in each rational-table test by
some parent gate. The parent gate can depend on the whole test. -/
def Dominated (μ : Measure Ω) (M R G : Set α) : Prop :=
  ∀ A : Finset α, (A : Set α) ⊆ M → ∀ P : Finset α, (P : Set α) ⊆ G →
    ∀ q (D : Finset α), (D : Set α) ⊆ R → ∃ K : Finset α, (K : Set α) ⊆ G ∧
      |∫ x, score v A P q D x ∂μ| ≤ |∫ x, score v A P q K x ∂μ|


/-- The countable family of inequalities is sufficient for relative
independence on the full generated sigma fields. -/
theorem relative_of_dominated (hv : ∀ i, Measurable (v i)) (hG : G.Countable)
    {M R : Set α} (hsub : G ⊆ R) (hdom : Dominated v μ M R G) :
    RelativeTo μ (generated v M) (generated v R) (generated v G) := by
  have hm := generated_le v hv M
  have hr := generated_le v hv R
  have hp : generated v G ≤ generated v R := generateFrom_mono (image_mono hsub)
  refine relative_of_generators hm hr hp (generate_finiteMeets _) (finiteMeets_pi _)
    (generate_finiteMeets _) (finiteMeets_pi _) ?_
  intro E hE B hB
  obtain ⟨A,hA,rfl⟩ := gate_generators v hE
  obtain ⟨D,hD,rfl⟩ := gate_generators v hB
  let g := μ[bit (gate v A) | generated v G]
  let t := (∫ x in gate v D, bit (gate v A) x ∂μ) - ∫ x in gate v D, g x ∂μ
  have hi := integrable_bit (μ := μ) (hm _ (gate_meas v hA))
  rw [residual, integral_sub' hi.integrableOn integrable_condExp.integrableOn]
  change t = 0
  by_contra hn
  have hε := half_pos (abs_pos.mpr hn)
  have hg : Measurable[generated v G] g := stronglyMeasurable_condExp.measurable
  obtain ⟨P,hP,q,hq⟩ := approx_table (μ := μ) v hv hG hg integrable_condExp hε
  obtain ⟨K,hK,hb⟩ := hdom A hA P hP q D hD
  rw [score_eq v hv, score_eq v hv] at hb
  have hK' := hq (gate v K)
  unfold g at hK'
  rw [setIntegral_condExp (hp.trans hr) hi (gate_meas v hK), abs_sub_comm] at hK'
  have hs := (abs_sub_le _ _ _).trans_lt (add_lt_add (hb.trans_lt hK') (hq (gate v D)))
  exact hs.ne (add_halves |t|).symm

end Szemeredi.Seeds.Table
