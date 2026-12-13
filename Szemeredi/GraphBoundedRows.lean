module
public import Szemeredi.GraphPhysical

@[expose] public section
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology Classical

namespace Szemeredi.Graph

/-! # Extending the physical law from rectangles to bounded tests

Only fixed one-coordinate marginals are used. Bounded measurable
functions may be inserted at the coordinates before taking an arbitrary
continuous function on their values. The proof works for real or
complex tests, including products and squared distances. -/

namespace CoordinateTests

variable {S Ω Λ J X : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace X]
    [Fintype J] {μ : ProbabilityMeasure Ω} {ν : ProbabilityMeasure Λ}
    {φ : S → Ω → Cell J X} {ψ : Λ → Cell J X} {p : Ultrafilter S}

def Rectangles (μ : ProbabilityMeasure Ω) (ν : ProbabilityMeasure Λ)
    (φ : S → Ω → Cell J X) (ψ : Λ → Cell J X) (p : Ultrafilter S) : Prop :=
  ∀ A : J → Set X, (∀ i, MeasurableSet (A i)) →
    Tendsto (fun s => (μ : Measure Ω).real (φ s ⁻¹' box A)) (p : Filter S)
      (𝓝 ((ν : Measure Λ).real (ψ ⁻¹' box A)))

theorem weak [TopologicalSpace X] [BorelSpace X] [MetrizableSpace X]
    [CompactSpace X] [SecondCountableTopology X] {ρ : J → ProbabilityMeasure X}
    (hm : ∀ s i, MeasurePreserving (fun z => φ s z i) (μ : Measure Ω) (ρ i : Measure X))
    (hn : Measurable ψ) (h : Rectangles μ ν φ ψ p) :
    Tendsto (fun s => μ.map (φ s)) (p : Filter S) (𝓝 (ν.map ψ)) := by
  let laws (s) := μ.map (φ s)
  have hp (s) : MeasurePreserving (φ s) (μ : Measure Ω) (laws s : Measure (Cell J X)) :=
    ⟨Measurable.of_eval fun i => (hm s i).measurable,rfl⟩
  have hi (i : J) (s) : MeasurePreserving (fun z => z i)
      (laws s : Measure (Cell J X)) (ρ i : Measure X) := by
    refine ⟨measurable_pi_apply _,?_⟩
    rw [← (hp s).map_eq,Measure.map_map (measurable_pi_apply _) (hp s).measurable]
    exact (hm s i).map_eq
  have he : limit p laws = ν.map ψ := by
    apply ProbabilityMeasure.toMeasure_injective
    refine ext_of_generate_finite (boxes J X) boxes_gen.generate boxes_gen.pi ?_ (by simp)
    rintro _ ⟨A,hA,rfl⟩
    have ht : Test laws (box A) := by
      rw [show box A = ⋂ i ∈ (Finset.univ : Finset J),
        (fun z : Cell J X => z i) ⁻¹' A i by ext; simp [box]]
      exact Test.biInter _ fun i _ => Test.marginal (continuous_apply i) (hi i) (hA i)
    have hs := ht.tendsto (limit_tendsto p laws)
    simp_rw [← (hp _).measureReal_preimage ht.measurable.nullMeasurableSet] at hs
    rw [ProbabilityMeasure.map_apply' ν hn.aemeasurable ht.measurable]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (tendsto_nhds_unique hs (h A hA))
  exact he ▸ limit_tendsto p laws

variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    [RCLike 𝕜'] {ρ : J → ProbabilityMeasure X}

theorem bounded
    (hm : ∀ s i, MeasurePreserving (fun z => φ s z i) (μ : Measure Ω) (ρ i : Measure X))
    (hn : Measurable ψ) (h : Rectangles μ ν φ ψ p)
    {f : J → X → 𝕜} (hf : ∀ i, Measurable (f i))
    {B : ℝ} (hb : ∀ i x, ‖f i x‖ ≤ B)
    {F : Cell J 𝕜 → 𝕜'} (hF : Continuous F) :
    Tendsto (fun s => ∫ z, F (fun i => f i (φ s z i)) ∂(μ : Measure Ω)) (p : Filter S)
      (𝓝 (∫ z, F (fun i => f i (ψ z i)) ∂(ν : Measure Λ))) := by
  let K := Metric.closedBall (0 : 𝕜) B
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let w (i : J) (x : X) : K := ⟨f i x,by simpa [K,Metric.mem_closedBall] using hb i x⟩
  have hw (i) : Measurable (w i) := (hf i).subtype_mk
  let c (x : Cell J X) (i : J) := w i (x i)
  have hc : Measurable c := Measurable.of_eval fun i => (hw i).comp (measurable_pi_apply i)
  have hp (s i) : MeasurePreserving (fun z => c (φ s z) i)
      (μ : Measure Ω) ((ρ i).map (w i) : Measure K) :=
    (show MeasurePreserving (w i) (ρ i : Measure X) ((ρ i).map (w i) : Measure K)
      from ⟨hw i,rfl⟩).comp (hm s i)
  have ht : Rectangles μ ν (fun s => c ∘ φ s) (c ∘ ψ) p :=
    fun A ha => h (fun i => w i ⁻¹' A i) (fun i => (ha i).preimage (hw i))
  have H := weak (φ := fun s => c ∘ φ s) hp (hc.comp hn) ht
  let U : BoundedContinuousFunction (Cell J K) 𝕜' :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => F (fun i => x i),
      hF.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply _))⟩
  have hr := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜').mp H U
  have hs (s) : Measurable (c ∘ φ s) := Measurable.of_eval fun i => (hp s i).measurable
  change Tendsto (fun s => ∫ x, U x ∂(μ : Measure Ω).map (c ∘ φ s)) (p : Filter S)
    (𝓝 (∫ x, U x ∂(ν : Measure Λ).map (c ∘ ψ))) at hr
  simp_rw [integral_map (hs _).aemeasurable U.continuous.aestronglyMeasurable,
    integral_map (hc.comp hn).aemeasurable U.continuous.aestronglyMeasurable] at hr
  exact hr

theorem product
    (hm : ∀ s i, MeasurePreserving (fun z => φ s z i) (μ : Measure Ω) (ρ i : Measure X))
    (hn : Measurable ψ) (h : Rectangles μ ν φ ψ p)
    {f : J → X → 𝕜} (hf : ∀ i, Measurable (f i)) {B : ℝ} (hb : ∀ i x, ‖f i x‖ ≤ B) :
    Tendsto (fun s => ∫ z, ∏ i, f i (φ s z i) ∂(μ : Measure Ω)) (p : Filter S)
      (𝓝 (∫ z, ∏ i, f i (ψ z i) ∂(ν : Measure Λ))) :=
  bounded hm hn h hf hb (F := fun x => ∏ i, x i)
    (continuous_finsetProd _ fun i _ => continuous_apply i)

end CoordinateTests

end Szemeredi.Graph
