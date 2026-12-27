module
public import Szemeredi.ArrayRun

/-! # Independent uniforms and the joint law of the sampled diagram -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace ProbabilityTheory

namespace Szemeredi.Seeds.Diagram

variable {X Y : Type*} {p q : MeasurableSpace Y}
  [mX : MeasurableSpace X] [mY : MeasurableSpace Y]

private theorem indep_left_product (ρ : Measure X) [IsProbabilityMeasure ρ]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    (hp : p ≤ mY) (hq : q ≤ mY) (hi : Indep p q ν) :
    Indep (mX.comap (Prod.fst : X × Y → X) ⊔ p.comap Prod.snd)
      (q.comap Prod.snd) (ρ.prod ν) := by
  apply (Indep_iff _ _ _).mpr
  intro A B hA hB
  obtain ⟨D,hD,rfl⟩ := measurableSet_comap.mp hB
  have hm : MeasurableSet A :=
    sup_le measurable_fst.comap_le ((MeasurableSpace.comap_mono hp).trans measurable_snd.comap_le)
      _ hA
  have hs : ∀ x : X, MeasurableSet[p] (Prod.mk x ⁻¹' A) := by
    intro x
    have h : Measurable[p,mX.prod p] (Prod.mk x) := measurable_const.prodMk measurable_id
    exact h hA
  rw [Measure.prod_apply (hm.inter (measurable_snd (hq _ hD))), Measure.prod_apply hm,
    (measurePreserving_snd (μ := ρ) (ν := ν)).measure_preimage (hq _ hD).nullMeasurableSet,
    ← lintegral_mul_const _ (measurable_measure_prodMk_left hm)]
  exact lintegral_congr_ae (Eventually.of_forall fun x =>
    (Indep_iff _ _ _).mp hi _ _ (hs x) hD)

variable {n : ℕ}

abbrev uniforms (n : ℕ) : Measure (Fin n → unitInterval) :=
  Measure.pi fun _ => volume

private theorem prior_indep (i : Fin n) :
    Indep (prior (fields (id : (Fin n → unitInterval) → _)) i.val)
      (fields (id : (Fin n → unitInterval) → _) i) (uniforms n) := by
  let V := fields (id : (Fin n → unitInterval) → _)
  have hi : iIndep V (uniforms n) :=
    (iIndepFun_pi (μ := fun _ : Fin n => (volume : Measure unitInterval))
      (X := fun _ => id) (fun _ => aemeasurable_id)).iIndep
  have hd : Disjoint {j : Fin n | j.val < i.val} {i} := by simp
  have hle : ∀ j, V j ≤ (inferInstance : MeasurableSpace (Fin n → unitInterval)) :=
    fun j => (measurable_pi_apply j).comap_le
  exact indep_of_indep_of_le_right (indep_iSup_of_disjoint hle hi hd)
    (le_localField V (mem_singleton i))

omit [MeasurableSpace Y] in
theorem product_fresh (ρ : Measure (Fin n → X)) [IsProbabilityMeasure ρ] :
    Fresh (ρ.prod (uniforms n)) Prod.fst Prod.snd := by
  constructor
  · intro i
    exact (measurePreserving_eval (fun _ : Fin n => (volume : Measure unitInterval)) i).comp
      measurePreserving_snd
  · intro i
    have hle : ∀ j, fields (id : (Fin n → unitInterval) → _) j ≤
        (inferInstance : MeasurableSpace (Fin n → unitInterval)) :=
      fun j => (measurable_pi_apply j).comap_le
    have h := indep_left_product ρ (prior_le hle _) (hle i) (prior_indep i)
    simp only [prior, fields, observed, MeasurableSpace.comap_iSup, comap_comp] at h
    exact h

theorem Ordered.sample_product [StandardBorelSpace Y] [Nonempty Y]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Parents n} {a : Ω → Fin n → X} {b : Ω → Fin n → Y}
    (h : Ordered μ K a b) (y₀ : Y) :
    ∃ f : Rule K X Y, (∀ i, Measurable (f i)) ∧
      MeasurePreserving (fun z => run f y₀ n z.1 z.2) ((μ.map a).prod (uniforms n))
        (μ.map (fun w => (b w,a w))) := by
  obtain ⟨f,hf,hs⟩ := h.rules y₀
  refine ⟨f,hf,?_⟩
  simpa only [stage_final] using run_preserving h.ma hf y₀ hs
    (measurePreserving_fst (μ := μ.map a) (ν := uniforms n)) (product_fresh _) n le_rfl

end Szemeredi.Seeds.Diagram
