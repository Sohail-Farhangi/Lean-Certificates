module

public import PMix.ComponentDecomposition

/-! # Conditional law under an almost everywhere intertwining map -/
@[expose] public section
noncomputable section
namespace PMix.Components
open MeasureTheory Set Filter
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {f g : X → Y} {T : X → X} {R : Y → Y}

theorem push_motion (hT : MeasurePreserving T μ ν) (hf : Measurable f)
    (hg : Measurable g) (hr : Measurable R) (he : R ∘ f =ᵐ[μ] g ∘ T) :
    MeasurePreserving R (μ.map f) (ν.map g) := by
  refine ⟨hr,?_⟩
  rw [Measure.map_map hr hf,Measure.map_congr he,← Measure.map_map hg hT.measurable,hT.map_eq]

theorem push_invariant {S : Set Y} (hf : Measurable f)
    (he : R ∘ f =ᵐ[μ] f ∘ T) (hs : R ⁻¹' S =ᵐ[μ.map f] S) :
    T ⁻¹' (f ⁻¹' S) =ᵐ[μ] f ⁻¹' S := by
  filter_upwards [he,ae_of_ae_map hf.aemeasurable hs] with x hx h
  change (f (T x) ∈ S) = (f x ∈ S)
  rw [← show R (f x) = f (T x) from hx]
  exact h

theorem push_ergodic {I J : Type*} {V : I → X → X} {U : J → Y → Y}
    (hf : Measurable f) (hv : ErgodicLaw V μ)
    (he : ∀ i, ∃ j, U j ∘ f =ᵐ[μ] f ∘ V i) : ErgodicLaw U (μ.map f) := by
  intro S hs h
  have hr : NullMeasurableSet (f ⁻¹' S) μ := by
    obtain ⟨s,hms,heq⟩ := hs
    exact ⟨f ⁻¹' s,hms.preimage hf,ae_of_ae_map hf.aemeasurable heq⟩
  have hi (i) : V i ⁻¹' (f ⁻¹' S) =ᵐ[μ] f ⁻¹' S := by
    obtain ⟨j,hj⟩ := he i
    exact push_invariant hf hj (h j)
  rcases hv _ hr hi with hh|hh
  · left
    change S ∈ ae _
    rw [mem_ae_iff,Measure.map_apply₀ hf.aemeasurable hs.compl,preimage_compl]
    exact mem_ae_iff.mp hh
  right
  change Sᶜ ∈ ae _
  rw [mem_ae_iff,compl_compl,Measure.map_apply₀ hf.aemeasurable hs]
  simpa only [compl_compl] using mem_ae_iff.mp
    (show (f ⁻¹' S)ᶜ ∈ ae μ from hh)

end PMix.Components
