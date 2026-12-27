module
public import Szemeredi.ArrayEquivariant
public import Szemeredi.GraphNoise

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Coupling the old and new grids over the marked label law -/

namespace Posterior
open ProbabilityTheory Seeds

variable {Ω A Y D : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace Y]
    [MeasurableSpace D] {μ : Measure Ω} {ρ : Measure (A × Y)}
    {a : Ω → A} {b : Ω → D} {c : A × Y → D}

/-- The change of auxiliary grid preserves the entire law of the marks. -/
structure Coupling (μ : Measure Ω) (ρ : Measure (A × Y)) (a : Ω → A) (b : Ω → D)
    (c : A × Y → D) (π : Measure (Ω × Y)) : Prop where
  first : MeasurePreserving Prod.fst π μ
  second : MeasurePreserving (Prod.map a id) π ρ
  labels : ∀ᵐ z ∂π, c (a z.1,z.2) = b z.1
  invariant : ∀ {σ : Ω → Ω}, MeasurePreserving σ μ μ →
    ∀ (s : A ≃ᵐ A) (t : D ≃ᵐ D) {u : Y → Y}, Measurable u →
    (∀ z, a (σ z) = s (a z)) → (∀ z, b (σ z) = t (b z)) →
    MeasurePreserving (Prod.map s u) ρ ρ →
    (∀ᵐ z ∂ρ, c (s z.1,u z.2) = t (c z)) → MeasurePreserving (Prod.map σ u) π π

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

omit [IsProbabilityMeasure ρ] in
theorem graph_symm (hc : Measurable c) (s : A ≃ᵐ A) (t : D ≃ᵐ D)
    {u : Y → Y} (hu : Measurable u)
    (hs : MeasurePreserving (Prod.map s u) ρ ρ)
    (he : ∀ᵐ z ∂ρ, c (s z.1,u z.2) = t (c z)) :
    let g := fun z : A × Y => ((z.1,c z),z.2)
    MeasurePreserving (Prod.map (s.prodCongr t) u) (ρ.map g) (ρ.map g) := by
  intro g
  have hg : Measurable g := (measurable_fst.prodMk hc).prodMk measurable_snd
  have ht := (s.prodCongr t).measurable.prodMap hu
  refine ⟨ht,?_⟩
  rw [Measure.map_map ht hg]
  have h : Prod.map (s.prodCongr t) u ∘ g =ᵐ[ρ] g ∘ Prod.map s u :=
    he.mono fun _ hz => Prod.ext (Prod.ext rfl hz.symm) rfl
  rw [Measure.map_congr h,← Measure.map_map hg hs.measurable,hs.map_eq]

theorem coupling [StandardBorelSpace Y] [Nonempty Y] [MeasurableEq D]
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hl : μ.map (fun x => (a x,b x)) = ρ.map (fun y => (y.1,c y))) :
    ∃ π : ProbabilityMeasure (Ω × Y), Coupling μ ρ a b c (π : Measure (Ω × Y)) := by
  obtain ⟨f,hf,he,ht,hl'⟩ := sample_posterior μ ρ ha hb hc hl
  let K := fun z : Ω × unitInterval => (z.1,f ((a z.1,b z.1),z.2))
  have hk : Measurable K :=
    measurable_fst.prodMk (hf.comp (((ha.prodMk hb).comp measurable_fst).prodMk measurable_snd))
  let π := (μ.prod volume).map K
  have hp : IsProbabilityMeasure π := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).mpr inferInstance
  refine ⟨⟨π,hp⟩,⟨measurable_fst,?_⟩,⟨ha.prodMap measurable_id,?_⟩,?_,?_⟩
  · change π.map Prod.fst = μ
    unfold π
    rw [Measure.map_map measurable_fst hk]
    exact measurePreserving_fst.map_eq
  · change π.map (Prod.map a id) = ρ
    unfold π
    rw [Measure.map_map (ha.prodMap measurable_id) hk]
    exact ht.map_eq
  · exact (ae_map_iff hk.aemeasurable (measurableSet_eq_fun
      (hc.comp (ha.prodMap measurable_id)) (hb.comp measurable_fst))).mpr hl'
  · intro σ hs s t u hu ha' hb' hρ heq
    exact posterior_invariant (ha.prodMk hb) (measurable_fst.prodMk hc) measurable_snd hl
      hs (s.prodCongr t) hu (fun w => Prod.ext (ha' w) (hb' w)) (graph_symm hc s t hu hρ heq)
      hf he

end Posterior
end Szemeredi.Graph
