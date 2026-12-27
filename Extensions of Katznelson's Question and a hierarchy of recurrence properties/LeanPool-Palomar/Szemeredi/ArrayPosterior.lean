module
public import Szemeredi.ArraySample
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Posterior sampling of the output grid

The marks A include all retained distinguished data. The labels D
are the full array, and Y denotes fresh nodes in the other family.
Equal joint laws of the marks and labels suffice. No pointwise version
of an equality of conditional probabilities is assumed.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory

namespace Szemeredi.Seeds

variable {Ω X Y A D : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace A] [MeasurableSpace D]

def sampled (g : Ω → X) (f : X × unitInterval → Y) (z : Ω × unitInterval) : X × Y :=
  (g z.1, f (g z.1,z.2))

theorem measurable_sampled {g : Ω → X} {f : X × unitInterval → Y}
    (hg : Measurable g) (hf : Measurable f) : Measurable (sampled g f) :=
  (hg.comp measurable_fst).prodMk (hf.comp ((hg.comp measurable_fst).prodMk measurable_snd))

theorem law_sample (μ : Measure Ω) [IsFiniteMeasure μ] {g : Ω → X} (hg : Measurable g)
    {K : Kernel X Y} [IsMarkovKernel K] {f : X × unitInterval → Y}
    (hf : Measurable f) (he : ∀ x, Measure.map (fun u => f (x,u)) volume = K x) :
    (μ.prod volume).map (sampled g f) = μ.map g ⊗ₘ K := by
  ext E hE
  have ht := measurable_sampled hg hf
  rw [Measure.map_apply ht hE, Measure.prod_apply (ht hE), Measure.compProd_apply hE,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hg]
  refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
  change volume _ = K (g x) (Prod.mk (g x) ⁻¹' E)
  rw [← he, Measure.map_apply (show Measurable (fun u => f (g x,u)) from hf.comp measurable_prodMk_left)
    (measurable_prodMk_left hE)]
  rfl

variable [StandardBorelSpace Y] [Nonempty Y]

/-- Sample the conditional law of Y given the marked observation.
The joint push-forward is exactly the desired law. -/
theorem sample_conditional (μ : Measure Ω) [IsFiniteMeasure μ]
    {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) [IsFiniteMeasure ρ]
    {g : Ω → X} {h : Z → X} {k : Z → Y} (hg : Measurable g)
    (hh : Measurable h) (hk : Measurable k) (hl : μ.map g = ρ.map h) :
    ∃ f : X × unitInterval → Y, Measurable f ∧
      (∀ x, Measure.map (fun u => f (x,u)) volume = condDistrib k h ρ x) ∧
      (μ.prod volume).map (sampled g f) = ρ.map (fun z => (h z,k z)) := by
  obtain ⟨f,hf,he⟩ := sample_kernel (condDistrib k h ρ)
  refine ⟨f,hf,he,?_⟩
  rw [law_sample μ hg hf he, hl, compProd_map_condDistrib hh.aemeasurable hk.aemeasurable]

def posteriorDraw (a : Ω → A) (b : Ω → D) (f : (A × D) × unitInterval → Y)
    (z : Ω × unitInterval) : A × Y :=
  (a z.1, f ((a z.1,b z.1),z.2))

/-- The posterior draw leaves the marks untouched, recovers the original
label array and gives the target output law jointly with those marks.
In particular ρ can be the law obtained by adding the B-nodes above the
designated output cell using its fresh reference kernel. -/
theorem sample_posterior [MeasurableEq D] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ρ : Measure (A × Y)) [IsFiniteMeasure ρ]
    {a : Ω → A} {b : Ω → D} {c : A × Y → D}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hl : μ.map (fun x => (a x,b x)) = ρ.map (fun y => (y.1,c y))) :
    ∃ f : (A × D) × unitInterval → Y, Measurable f ∧
      (∀ x, Measure.map (fun u => f (x,u)) volume =
        condDistrib Prod.snd (fun y => (y.1,c y)) ρ x) ∧
      MeasurePreserving (posteriorDraw a b f) (μ.prod volume) ρ ∧
      ∀ᵐ z ∂(μ.prod (volume : Measure unitInterval)), c (posteriorDraw a b f z) = b z.1 := by
  let g := fun x => (a x,b x)
  let h := fun y : A × Y => (y.1,c y)
  have hg : Measurable g := ha.prodMk hb
  have hh : Measurable h := measurable_fst.prodMk hc
  obtain ⟨f,hf,he,ht⟩ := sample_conditional μ ρ hg hh measurable_snd hl
  have hm := measurable_sampled hg hf
  let proj := fun z : (A × D) × Y => (z.1.1,z.2)
  have hp : Measurable proj := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  refine ⟨f,hf,he,⟨hp.comp hm,?_⟩,?_⟩
  · change (μ.prod volume).map (proj ∘ sampled g f) = ρ
    rw [← Measure.map_map hp hm, ht, Measure.map_map hp (hh.prodMk measurable_snd)]
    exact Measure.map_id
  · have hs : MeasurableSet {z : (A × D) × Y | c (proj z) = z.1.2} :=
      measurableSet_eq_fun (hc.comp hp) (measurable_snd.comp measurable_fst)
    apply (ae_map_iff hm.aemeasurable hs).mp
    rw [ht]
    apply (ae_map_iff (hh.prodMk measurable_snd).aemeasurable hs).mpr
    exact Eventually.of_forall fun _ => rfl

end Szemeredi.Seeds
