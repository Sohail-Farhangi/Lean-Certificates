module
public import Szemeredi.ArrayRaw
public import Szemeredi.GraphNoise

/-! # Tensor products of the local projection identity -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω U : Type} {a r p : MeasurableSpace Ω} {b s q : MeasurableSpace U}
  [mo : MeasurableSpace Ω] [mu : MeasurableSpace U]
  {μ : Measure Ω} {ν : Measure U} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {A : Set Ω} {B : Set U}

omit mo mu in
theorem rectangles_space (a : MeasurableSpace Ω) (b : MeasurableSpace U) :
    a.prod b = generateFrom (Set.image2 (· ×ˢ ·)
      {E | MeasurableSet[a] E} {D | MeasurableSet[b] D}) := by
  let _ := a
  let _ := b
  exact (generateFrom_eq_prod generateFrom_measurableSet generateFrom_measurableSet
    isCountablySpanning_measurableSet isCountablySpanning_measurableSet).symm

theorem paired_le (ha : a ≤ mo) (hb : b ≤ mu) :
    a.prod b ≤ (inferInstance : MeasurableSpace (Ω × U)) :=
  sup_le_sup (comap_mono ha) (comap_mono hb)

theorem cond_product (hp : p ≤ mo) (hq : q ≤ mu)
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (μ.prod ν)[bit (A ×ˢ B) | p.prod q] =ᵐ[μ.prod ν]
      fun z => μ[bit A | p] z.1 * ν[bit B | q] z.2 := by
  let g := fun z : Ω × U => μ[bit A | p] z.1 * ν[bit B | q] z.2
  have hm : Measurable[p.prod q] g := by
    have hf : Measurable[p.prod q,p] Prod.fst := Measurable.of_comap_le le_sup_left
    have hs : Measurable[p.prod q,q] Prod.snd := Measurable.of_comap_le le_sup_right
    exact (stronglyMeasurable_condExp.measurable.comp hf).mul
      (stronglyMeasurable_condExp.measurable.comp hs)
  have hi : Integrable g (μ.prod ν) := integrable_condExp.mul_prod integrable_condExp
  have ht := integrable_bit (μ := μ.prod ν) (ha.prod hb)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (paired_le hp hq) ht
    (fun _ _ _ => hi.integrableOn) ?_ hm.aestronglyMeasurable).symm
  intro D hd _
  have he : bit (A ×ˢ B) = fun z : Ω × U => bit A z.1 * bit B z.2 := by
    ext z
    by_cases h₁ : z.1 ∈ A <;> by_cases h₂ : z.2 ∈ B <;> simp [bit,h₁,h₂]
  have step : ∀ E F, MeasurableSet[p] E → MeasurableSet[q] F →
      (∫ z in E ×ˢ F, (g - bit (A ×ˢ B)) z ∂μ.prod ν) = 0 := by
    intro E F hE hF
    rw [integral_sub' hi.integrableOn ht.integrableOn,he]
    unfold g
    rw [setIntegral_prod_mul,setIntegral_prod_mul,setIntegral_condExp hp (integrable_bit ha) hE,
      setIntegral_condExp hq (integrable_bit hb) hF,sub_self]
  have hz := step univ univ .univ .univ
  rw [univ_prod_univ,setIntegral_univ] at hz
  have hpi : IsPiSystem (Set.image2 (· ×ˢ ·)
      {E | MeasurableSet[p] E} {D | MeasurableSet[q] D}) := by
    let _ := p
    let _ := q
    exact isPiSystem_measurableSet.prod isPiSystem_measurableSet
  have hh := extend_zero (paired_le hp hq) (rectangles_space p q) hpi
    (hi.sub ht) hz (by rintro _ ⟨E,hE,F,hF,rfl⟩; exact step E F hE hF) D hd
  rw [integral_sub' hi.integrableOn ht.integrableOn,sub_eq_zero] at hh
  exact hh

theorem RelativeTo.tensor (h : RelativeTo μ a r p) (g : RelativeTo ν b s q)
    (ha : a ≤ mo) (hb : b ≤ mu) (hr : r ≤ mo) (hs : s ≤ mu) (hp : p ≤ r) (hq : q ≤ s) :
    RelativeTo (μ.prod ν) (a.prod b) (r.prod s) (p.prod q) := by
  have rect : ∀ (u : MeasurableSpace Ω) (v : MeasurableSpace U),
      IsPiSystem (Set.image2 (· ×ˢ ·) {E | MeasurableSet[u] E} {D | MeasurableSet[v] D}) := by
    intro u v
    exact isPiSystem_measurableSet.prod isPiSystem_measurableSet
  refine relative_of_generators (paired_le ha hb) (paired_le hr hs)
    (sup_le_sup (comap_mono hp) (comap_mono hq))
    (rectangles_space a b) (rect _ _) (rectangles_space r s) (rect _ _) ?_
  rintro _ ⟨A,hA,B,hB,rfl⟩ _ ⟨E,hE,F,hF,rfl⟩
  have ha' := ha _ hA
  have hb' := hb _ hB
  have ht := cond_product (μ := μ) (ν := ν) (hp.trans hr) (hq.trans hs) ha' hb'
  rw [residual,integral_sub' (integrable_bit (ha'.prod hb')).integrableOn
    integrable_condExp.integrableOn,sub_eq_zero,integral_congr_ae (ae_restrict_of_ae ht)]
  have he : bit (A ×ˢ B) = fun z : Ω × U => bit A z.1 * bit B z.2 := by
    ext z
    by_cases h₁ : z.1 ∈ A <;> by_cases h₂ : z.2 ∈ B <;> simp [bit,h₁,h₂]
  rw [he,setIntegral_prod_mul,setIntegral_prod_mul,
    ← integral_congr_ae (ae_restrict_of_ae (h A hA)),
    ← integral_congr_ae (ae_restrict_of_ae (g B hB)),
    setIntegral_condExp hr (integrable_bit ha') hE,setIntegral_condExp hs (integrable_bit hb') hF]

end Szemeredi.Seeds
