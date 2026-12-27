module
public import Szemeredi.ArrayPosterior

/-!
# Symmetry of the posterior coupling

The sampling function itself need not be equivariant in its fresh
uniform. Uniqueness of conditional probabilities shows that the joint
law of the old data and the posterior sample is invariant.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory

namespace Szemeredi.Seeds

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ρ : Measure Z} [IsFiniteMeasure ρ]

theorem map_compProd_comap {g : Ω → X} (hg : Measurable g)
    (K : Kernel X Y) [IsMarkovKernel K] :
    (μ ⊗ₘ K.comap g hg).map (Prod.map g id) = μ.map g ⊗ₘ K := by
  ext E hE
  have ht : Measurable (Prod.map g (id : Y → Y)) := hg.prodMap measurable_id
  rw [Measure.map_apply ht hE, Measure.compProd_apply (ht hE), Measure.compProd_apply hE,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hg]
  rfl

theorem law_sample_full {g : Ω → X} (hg : Measurable g)
    {K : Kernel X Y} [IsMarkovKernel K] {f : X × unitInterval → Y}
    (hf : Measurable f) (he : ∀ x, Measure.map (fun u => f (x,u)) volume = K x) :
    (μ.prod volume).map (fun z => (z.1, f (g z.1,z.2))) = μ ⊗ₘ K.comap g hg := by
  let F := fun z : Ω × unitInterval => f (g z.1,z.2)
  have hm : Measurable F := hf.comp (hg.prodMap measurable_id)
  have ht := law_sample μ (g := id) measurable_id (K := K.comap g hg) hm
    (fun x => he (g x))
  rw [Measure.map_id] at ht
  exact ht

variable [StandardBorelSpace Y] [Nonempty Y]

theorem posterior_equivariance {h : Z → X} {k : Z → Y} (hh : Measurable h)
    (hk : Measurable k) (a : X ≃ᵐ X) {b : Y → Y} (hb : Measurable b)
    (ha : MeasurePreserving a (ρ.map h) (ρ.map h))
    (ht : MeasurePreserving (Prod.map a b) (ρ.map (fun z => (h z,k z)))
      (ρ.map (fun z => (h z,k z)))) :
    (condDistrib k h ρ).map b =ᵐ[ρ.map h]
      (condDistrib k h ρ).comap a a.measurable := by
  refine (condDistrib_comp (μ := ρ) hh.aemeasurable hk.aemeasurable hb).symm.trans ?_
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hh (hb.comp hk) ?_
  have inj : Function.Injective (Measure.map (Prod.map a (id : Y → Y))) :=
    (a.prodCongr (MeasurableEquiv.refl Y)).measurableEmbedding.map_injective
  apply inj
  rw [map_compProd_comap,ha.map_eq,compProd_map_condDistrib hh.aemeasurable hk.aemeasurable]
  rw [Measure.map_map (a.measurable.prodMap measurable_id) (hh.prodMk (hb.comp hk))]
  have he := ht.map_eq
  rw [Measure.map_map ht.measurable (hh.prodMk hk)] at he
  exact he

/-- A symmetry of both underlying distributions which acts on the
recorded label and marks in the same way preserves the posterior coupling. -/
theorem posterior_invariant {g : Ω → X} {h : Z → X} {k : Z → Y}
    (hg : Measurable g) (hh : Measurable h) (hk : Measurable k) (hl : μ.map g = ρ.map h)
    {σ : Ω → Ω} (hs : MeasurePreserving σ μ μ)
    (a : X ≃ᵐ X) {b : Y → Y} (hb : Measurable b) (hc : ∀ w, g (σ w) = a (g w))
    (ht : MeasurePreserving (Prod.map a b) (ρ.map (fun z => (h z,k z)))
      (ρ.map (fun z => (h z,k z))))
    {f : X × unitInterval → Y} (hf : Measurable f)
    (he : ∀ x, Measure.map (fun u => f (x,u)) volume = condDistrib k h ρ x) :
    let π := (μ.prod volume).map (fun z => (z.1, f (g z.1,z.2)))
    MeasurePreserving (Prod.map σ b) π π := by
  have ha : MeasurePreserving a (ρ.map h) (ρ.map h) := by
    refine ⟨a.measurable, ?_⟩
    rw [← hl,Measure.map_map a.measurable hg,← show g ∘ σ = a ∘ g from funext hc,
      ← Measure.map_map hg hs.measurable,hs.map_eq]
  let K := condDistrib k h ρ
  have hK := posterior_equivariance hh hk a hb ha ht
  rw [← hl] at hK
  have hp : (K.comap g hg).map b =ᵐ[μ] (K.comap g hg).comap σ hs.measurable := by
    filter_upwards [ae_of_ae_map hg.aemeasurable hK] with x hx
    rw [Kernel.map_apply _ hb, Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply, hc]
    rw [Kernel.map_apply _ hb, Kernel.comap_apply] at hx
    exact hx
  dsimp only
  rw [law_sample_full hg hf he]
  refine ⟨hs.measurable.prodMap hb, ?_⟩
  change (μ ⊗ₘ K.comap g hg).map ((Prod.map σ id) ∘ (Prod.map id b)) = _
  rw [← Measure.map_map (hs.measurable.prodMap measurable_id) (measurable_id.prodMap hb),
    ← Measure.compProd_map hb, Measure.compProd_congr hp, map_compProd_comap, hs.map_eq]

end Szemeredi.Seeds
