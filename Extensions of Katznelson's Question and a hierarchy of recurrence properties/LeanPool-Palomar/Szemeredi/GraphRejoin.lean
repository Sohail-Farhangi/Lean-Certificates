module
public import Szemeredi.GraphPosterior
public import Szemeredi.MomentsTrace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The joint law with a mark routed through the trace -/

namespace Rejoin
open ProbabilityTheory Seeds
open scoped ProbabilityTheory

abbrev V := (volume : Measure unitInterval)

variable {X Y Z W Ω Λ : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] [MeasurableSpace Ω] [MeasurableSpace Λ]
    {τ : Measure W} {π : Measure Λ} {μ : Measure Ω} {ν : Measure Z}
    [IsProbabilityMeasure τ] [IsProbabilityMeasure π] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]

theorem pair_law {d : W → Z} {x : W → X}
    {f : Z × unitInterval → X} {g : Z × unitInterval → Y}
    (hd : Measurable d) (hx : Measurable x) (hf : Measurable f) (hg : Measurable g)
    (hs : τ.map (fun w => (d w,x w)) = (ν.prod V).map (fun z => (z.1,f z))) :
    (τ.prod V).map (fun z => (g (d z.1,z.2),x z.1)) =
    (ν.prod (V.prod V)).map (fun z => (g (z.1,z.2.2), f (z.1,z.2.1))) := by
  let a := fun t : (Z × X) × unitInterval => (g (t.1.1,t.2),t.1.2)
  have ha : Measurable a :=
    (hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have h₁ : MeasurePreserving (fun w => (d w,x w)) τ
      ((ν.prod V).map (fun z => (z.1,f z))) := ⟨hd.prodMk hx,hs⟩
  have h₂ : MeasurePreserving (fun z => (z.1,f z)) (ν.prod V)
      ((ν.prod V).map (fun z => (z.1,f z))) := ⟨measurable_fst.prodMk hf,rfl⟩
  have ht := h₁.prod (MeasurePreserving.id V)
  have hu := (h₂.prod (MeasurePreserving.id V)).comp (measurePreserving_prodAssoc ν V V).symm
  exact calc
    _ = ((τ.prod V).map _).map a := (Measure.map_map ha ht.measurable).symm
    _ = ((ν.prod (V.prod V)).map _).map a := by rw [ht.map_eq,hu.map_eq]
    _ = _ := Measure.map_map ha hu.measurable


theorem reverse_law {D : Λ → Z} {y : Λ → Y}
    {f : Z × unitInterval → X} {g : Z × unitInterval → Y}
    (hD : Measurable D) (hy : Measurable y) (hf : Measurable f) (hg : Measurable g)
    (hs : π.map (fun w => (D w,y w)) = (ν.prod V).map (fun z => (z.1,g z))) :
    (π.prod V).map (fun z => (y z.1,f (D z.1,z.2))) =
    (ν.prod (V.prod V)).map (fun z => (g (z.1,z.2.2), f (z.1,z.2.1))) := by
  have ht := pair_law hD hy hg hf hs
  let u := fun z : Z × unitInterval × unitInterval => (f (z.1,z.2.2),g (z.1,z.2.1))
  have hu : Measurable u :=
    (hf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
      (hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hp : MeasurePreserving (Prod.map id Prod.swap) (ν.prod (V.prod V)) (ν.prod (V.prod V)) :=
    (MeasurePreserving.id ν).prod Measure.measurePreserving_swap
  have hv : Measurable (fun z : Λ × unitInterval => (f (D z.1,z.2),y z.1)) :=
    (hf.comp (hD.prodMap measurable_id)).prodMk (hy.comp measurable_fst)
  change _ = (ν.prod (V.prod V)).map u at ht
  change (π.prod V).map (Prod.swap ∘ (fun z => (f (D z.1,z.2),y z.1))) =
    (ν.prod (V.prod V)).map ((Prod.swap ∘ u) ∘ Prod.map id Prod.swap)
  rw [← Measure.map_map (measurable_swap.comp hu) hp.measurable,hp.map_eq,
    ← Measure.map_map measurable_swap hv,ht,Measure.map_map measurable_swap hu]


/-- Disintegrating the auxiliary variable over the traced label also couples
the physical point carried by the origin, with no independence assumed
between that point and the trace. -/
theorem route [StandardBorelSpace Y] [Nonempty Y]
    {d : W → Z} {x : W → X} {D : Λ → Z} {y : Λ → Y} {w : Ω → W} {v : Ω → Y}
    {f : Z × unitInterval → X}
    (hw : MeasurePreserving w μ τ) (hv : Measurable v)
    (hd : Measurable d) (hx : Measurable x) (hD : Measurable D) (hy : Measurable y)
    (hf : Measurable f) (he : τ.map d = π.map D)
    (hs : τ.map (fun z => (d z,x z)) = ((τ.map d).prod V).map (fun z => (z.1,f z)))
    (hc : condDistrib v w μ =ᵐ[τ] condDistrib y D π ∘ d) :
    μ.map (fun z => (v z,x (w z))) =
      (π.prod V).map (fun z => (y z.1,f (D z.1,z.2))) := by
  let K := condDistrib y D π
  obtain ⟨g,hg,hk⟩ := sample_kernel K
  have hν : IsProbabilityMeasure (τ.map d) :=
    (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr inferInstance
  have hg' : π.map (fun z => (D z,y z)) = ((τ.map d).prod V).map (fun z => (z.1,g z)) := by
    rw [he,← compProd_map_condDistrib hD.aemeasurable hy.aemeasurable]
    have h := law_sample (π.map D) (g := id) measurable_id hg hk
    rw [Measure.map_id] at h
    exact h.symm
  rw [reverse_law hD hy hf hg hg',← pair_law hd hx hf hg hs]
  have ht : (τ.prod V).map (fun z => (z.1,g (d z.1,z.2))) = μ.map (fun z => (w z,v z)) := by
    have h : K.comap d hd =ᵐ[τ] condDistrib v w μ := hc.symm
    rw [law_sample_full hd hg hk,Measure.compProd_congr h,← hw.map_eq,
      compProd_map_condDistrib hw.measurable.aemeasurable hv.aemeasurable]
  let a := fun z : W × Y => (z.2,x z.1)
  have ha : Measurable a := measurable_snd.prodMk (hx.comp measurable_fst)
  have hb : Measurable (fun z : W × unitInterval => (z.1,g (d z.1,z.2))) :=
    measurable_fst.prodMk (hg.comp (hd.prodMap measurable_id))
  have ht' := congrArg (Measure.map a) ht.symm
  rw [Measure.map_map ha (hw.measurable.prodMk hv),Measure.map_map ha hb] at ht'
  exact ht'

end Rejoin
end Szemeredi.Graph
