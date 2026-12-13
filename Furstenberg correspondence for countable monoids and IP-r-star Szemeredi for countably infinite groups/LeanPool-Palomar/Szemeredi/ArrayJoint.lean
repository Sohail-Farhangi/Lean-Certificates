module
public import Szemeredi.ArrayRealization
public import Szemeredi.MomentsSectionTransfer

/-! # Output laws over a retained mark and conditional box tests -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph.Lift

open Seeds Moments.Sections

variable {Ω T X I : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace X]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Measure T} [IsProbabilityMeasure τ]
  {f g : Ω × T → X} {B : Set Ω} {D : Set X}

def marked (μ : Measure Ω) (τ : Measure T) (f : Ω × T → X) : Measure (Ω × X) :=
  (μ.prod τ).map (fun z => (z.1,f z))

def mass (τ : Measure T) (f : Ω × T → X) (D : Set X) (x : Ω) :=
  ∫ t, bit (f ⁻¹' D) (x,t) ∂τ

theorem mass_meas (hf : Measurable f) (hd : MeasurableSet D) :
    Measurable (mass τ f D) :=
  (show Measurable (bit (f ⁻¹' D)) from measurable_const.indicator (hf hd)).stronglyMeasurable
    |>.integral_prod_right' |>.measurable

theorem mass_integrable (hf : Measurable f) (hd : MeasurableSet D) :
    Integrable (mass τ f D) μ :=
  (integrable_bit (μ := μ.prod τ) (hf hd)).integral_prod_left

theorem mass_integral (hf : Measurable f) (hb : MeasurableSet B) (hd : MeasurableSet D) :
    (∫ x in B, mass τ f D x ∂μ) = (marked μ τ f).real (B ×ˢ D) := by
  have hi : IntegrableOn (bit (f ⁻¹' D)) (B ×ˢ univ) (μ.prod τ) :=
    (integrable_bit (hf hd)).integrableOn
  have he := setIntegral_prod _ hi
  simp only [setIntegral_univ] at he
  refine he.symm.trans ?_
  have hv : (B ×ˢ univ).indicator (bit (f ⁻¹' D)) =
      bit ((fun z => (z.1,f z)) ⁻¹' (B ×ˢ D)) := by
    ext z
    by_cases hx : z.1 ∈ B <;> by_cases ht : f z ∈ D <;> simp [bit,hx,ht]
  rw [← integral_indicator (hb.prod .univ),hv]
  have hm := measurable_fst.prodMk hf
  rw [bit,integral_indicator_one (show MeasurableSet ((fun z => (z.1,f z)) ⁻¹' (B ×ˢ D))
    from hm (hb.prod hd)),marked,measureReal_def,measureReal_def,Measure.map_apply hm (hb.prod hd)]

theorem mass_eq (hf : Measurable f) (hg : Measurable g) (he : marked μ τ f = marked μ τ g)
    (hd : MeasurableSet D) : mass τ f D =ᵐ[μ] mass τ g D := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (mass_integrable hf hd) (mass_integrable hg hd) fun B hb _ => ?_
  rw [mass_integral hf hb hd, mass_integral hg hb hd, he]

theorem marked_eq {C : Set (Set X)} (hc : Generator C)
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ D ∈ C, mass τ f D =ᵐ[μ] mass τ g D) :
    marked μ τ f = marked μ τ g := by
  have hp : IsProbabilityMeasure (marked μ τ f) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk hf).aemeasurable).mpr inferInstance
  have hq : IsProbabilityMeasure (marked μ τ g) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fst.prodMk hg).aemeasurable).mpr inferInstance
  let H := Set.image2 (· ×ˢ ·) {s : Set Ω | MeasurableSet s} C
  have hg' : generateFrom H = Prod.instMeasurableSpace :=
    generateFrom_eq_prod generateFrom_measurableSet hc.generate.symm
      isCountablySpanning_measurableSet ⟨fun _ => univ,fun _ => hc.univ_mem,by ext; simp⟩
  refine ext_of_generate_finite H hg'.symm (isPiSystem_measurableSet.prod hc.pi) ?_ (by simp)
  rintro _ ⟨B,hb,D,hd,rfl⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (marked μ τ f).real _ = (marked μ τ g).real _
  rw [← mass_integral hf hb (hc.meas hd),← mass_integral hg hb (hc.meas hd)]
  exact integral_congr_ae (ae_restrict_of_ae (he D hd))

variable [Fintype I]

def tests (f : Ω × T → Cell I X) (A : I → Set X) (i : I) :=
  bit ((fun z => f z i) ⁻¹' A i)

omit [MeasurableSpace Ω] [MeasurableSpace X] [IsProbabilityMeasure τ] in
theorem mass_box (f : Ω × T → Cell I X) (A : I → Set X) :
    mass τ f (box A) = block τ (tests f A) := by
  funext x
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases h : ∀ i, f (x,t) i ∈ A i
  · simp [bit,box,tests,h]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hn : f (x,t) ∉ box A := fun h => hi (h i)
    simp only [bit,tests,indicator_of_notMem (show (x,t) ∉ f ⁻¹' box A from hn)]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end Szemeredi.Graph.Lift
