module
public import Szemeredi.GraphRejoin

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Sampling the new physical variable given the witness trace -/

namespace Rejoin
open ProbabilityTheory Seeds

variable {X Y Z W Ω Λ : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] [MeasurableSpace Ω] [MeasurableSpace Λ]
    [StandardBorelSpace X] [Nonempty X] {τ : Measure W} {π : Measure Λ}
    [IsProbabilityMeasure τ] [IsProbabilityMeasure π] {d : W → Z} {x : W → X}

structure Sample (τ : Measure W) [IsProbabilityMeasure τ] (d : W → Z) (x : W → X) where
  hd : Measurable d
  hx : Measurable x
  draw : Z × unitInterval → X
  hf : Measurable draw
  kernel : ∀ z, V.map (fun u => draw (z,u)) = condDistrib x d τ z
  pair : τ.map (fun w => (d w,x w)) = ((τ.map d).prod V).map (fun z => (z.1,draw z))

theorem sample_exists (hd : Measurable d) (hx : Measurable x) :
    Nonempty (Sample τ d x) := by
  obtain ⟨f,hf,hk⟩ := sample_kernel (condDistrib x d τ)
  have h := law_sample (τ.map d) (g := id) measurable_id hf hk
  rw [Measure.map_id,compProd_map_condDistrib hd.aemeasurable hx.aemeasurable] at h
  exact ⟨⟨hd,hx,f,hf,hk,h.symm⟩⟩

namespace Sample
variable (P : Sample τ d x)

def joint (π : Measure Λ) (D : Λ → Z) : Measure (Λ × X) :=
  (π.prod V).map (fun z => (z.1,P.draw (D z.1,z.2)))

omit [IsProbabilityMeasure π] in
theorem drawn {D : Λ → Z} (hD : Measurable D) :
    MeasurePreserving (fun z => (z.1,P.draw (D z.1,z.2))) (π.prod V) (P.joint π D) :=
  ⟨measurable_fst.prodMk (P.hf.comp (hD.prodMap measurable_id)),rfl⟩


omit [IsProbabilityMeasure π] in
theorem project {D : Λ → Z} (hD : Measurable D) :
    MeasurePreserving Prod.fst (P.joint π D) π := by
  refine ⟨measurable_fst,?_⟩
  rw [← (P.drawn (π := π) hD).map_eq,Measure.map_map measurable_fst (P.drawn (π := π) hD).measurable]
  exact measurePreserving_fst.map_eq

theorem entrance {D : Λ → Z} {y : Λ → Y} {w : Ω → W} {v : Ω → Y} {μ : Measure Ω}
    [IsProbabilityMeasure μ] [StandardBorelSpace Y] [Nonempty Y]
    (hw : MeasurePreserving w μ τ) (hv : Measurable v) (hD : Measurable D)
    (hy : Measurable y) (he : τ.map d = π.map D)
    (hc : condDistrib v w μ =ᵐ[τ] condDistrib y D π ∘ d) :
    μ.map (fun z => (v z,x (w z))) = (P.joint π D).map (Prod.map y id) := by
  rw [← (P.drawn (π := π) hD).map_eq,Measure.map_map (hy.prodMap measurable_id) (P.drawn (π := π) hD).measurable]
  exact route hw hv P.hd P.hx hD hy P.hf he P.pair hc

theorem symmetry {D : Λ → Z} (hD : Measurable D) (he : τ.map d = π.map D)
    {R : Λ → Λ} (hr : MeasurePreserving R π π) {T : W → W} (ht : MeasurePreserving T τ τ)
    (a : Z ≃ᵐ Z) {b : X → X} (hb : Measurable b) (hc : ∀ w, D (R w) = a (D w))
    (hd : ∀ᵐ w ∂τ, d (T w) = a (d w)) (hx : ∀ᵐ w ∂τ, x (T w) = b (x w)) :
    MeasurePreserving (Prod.map R b) (P.joint π D) (P.joint π D) := by
  refine posterior_invariant hD P.hd P.hx he.symm hr a hb hc ?_ P.hf P.kernel
  have hm := a.measurable.prodMap hb
  have hn := P.hd.prodMk P.hx
  refine ⟨hm,?_⟩
  rw [Measure.map_map hm hn]
  have h : Prod.map a b ∘ (fun w => (d w,x w)) =ᵐ[τ] (fun w => (d w,x w)) ∘ T :=
    (hd.and hx).mono fun _ hz => Prod.ext hz.1.symm hz.2.symm
  rw [Measure.map_congr h,← Measure.map_map hn ht.measurable,ht.map_eq]

end Sample
end Rejoin
end Szemeredi.Graph
