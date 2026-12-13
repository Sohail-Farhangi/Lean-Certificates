module
public import Szemeredi.ArrayRelative
public import Szemeredi.ArrayEquivariant

/-!
# Sampling a node over its local inputs

The kernel projected onto parents produces the right joint law even
when a larger collection of previously sampled variables is retained.
The reference measure on the previous state is arbitrary.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ProbabilityTheory

namespace Szemeredi.Seeds

variable {Ω X Y P : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace P] {μ : Measure Ω} [IsFiniteMeasure μ]

abbrev observed {Z : Type*} [MeasurableSpace Z] (g : Ω → Z) : MeasurableSpace Ω :=
  MeasurableSpace.comap g inferInstance

def appendSample (p : X → P) (f : P × unitInterval → Y) (z : X × unitInterval) : X × Y :=
  (z.1, f (p z.1,z.2))

theorem measurable_appendSample {p : X → P} {f : P × unitInterval → Y}
    (hp : Measurable p) (hf : Measurable f) : Measurable (appendSample p f) :=
  measurable_fst.prodMk (hf.comp (hp.prodMap measurable_id))

variable [StandardBorelSpace Y] [Nonempty Y]

theorem RelativeTo.condDistrib {g : Ω → X} {p : Ω → P} {y : Ω → Y}
    (h : RelativeTo μ (observed y) (observed g) (observed p))
    (hg : Measurable g) (hp : Measurable p) (hy : Measurable y)
    {D : Set Y} (hd : MeasurableSet D) :
    ∀ᵐ w ∂μ, ProbabilityTheory.condDistrib y g μ (g w) D =
      ProbabilityTheory.condDistrib y p μ (p w) D := by
  have hh := h (y ⁻¹' D) ⟨D,hd,rfl⟩
  have he := (condDistrib_ae_eq_condExp (μ := μ) hg hy hd).trans
    (hh.trans (condDistrib_ae_eq_condExp hp hy hd).symm)
  filter_upwards [he] with w hw
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hw

theorem local_kernel {g : Ω → X} {p : X → P} {y : Ω → Y}
    (hg : Measurable g) (hp : Measurable p) (hy : Measurable y)
    (h : RelativeTo μ (observed y) (observed g) (observed (p ∘ g))) :
    μ.map g ⊗ₘ (condDistrib y (p ∘ g) μ).comap p hp = μ.map (fun w => (g w,y w)) := by
  apply Measure.ext_prod
  intro B D hb hd
  rw [Measure.compProd_apply_prod hb hd, setLIntegral_map hb (Kernel.measurable_coe _ hd) hg,
    Measure.map_apply (hg.prodMk hy) (hb.prod hd), mk_preimage_prod,
    ← setLIntegral_preimage_condDistrib hg hy.aemeasurable hd hb]
  exact lintegral_congr_ae (ae_restrict_of_ae
    ((h.condDistrib hg (hp.comp hg) hy hd).mono fun w hw => hw.symm))

/-- Given the previous state X, the fresh Y can be generated from just
its parent summary P and an independent uniform. This includes the
entire previously sampled X in the conclusion. -/
theorem local_sampler {g : Ω → X} {p : X → P} {y : Ω → Y}
    (hg : Measurable g) (hp : Measurable p) (hy : Measurable y)
    (h : RelativeTo μ (observed y) (observed g) (observed (p ∘ g))) :
    ∃ f : P × unitInterval → Y, Measurable f ∧
      (∀ x, Measure.map (fun u => f (x,u)) volume = condDistrib y (p ∘ g) μ x) ∧
      MeasurePreserving (appendSample p f) ((μ.map g).prod volume)
        (μ.map (fun w => (g w,y w))) := by
  obtain ⟨f,hf,he⟩ := sample_kernel (condDistrib y (p ∘ g) μ)
  refine ⟨f,hf,he,⟨measurable_appendSample hp hf,?_⟩⟩
  exact (law_sample_full hp hf he).trans (local_kernel hg hp hy h)

end Szemeredi.Seeds
