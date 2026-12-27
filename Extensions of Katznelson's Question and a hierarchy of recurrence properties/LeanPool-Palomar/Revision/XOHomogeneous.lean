module
public import Revision.XOOrbit

/-! §1.5. Compact homogeneous skew products are valid compact steps. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.One
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

variable {Z Y : Process} {K F : Type} [MetricSpace K] [CompactSpace K] [Group K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace F] [MulAction K F] [MulAction.IsPretransitive K F] [MeasurableSMul₂ K F]

/-- Takes the fibre law, the ordinary generator and its model over the base as input.
No assumption on the ergodicity of the auxiliary compact group cover is needed. -/
theorem homogeneous (q : Y.Y → Z.Y) (ρ : Measure F) [IsProbabilityMeasure ρ]
    [SMulInvariantMeasure K F ρ] (a : Z.Y → K) (ha : AEMeasurable a Z.μ)
    (π : Z.Y × F → Y.Y) (hp : MeasurePreserving π (Z.μ.prod ρ) Y.μ)
    (hb : ∀ᵐ x ∂Z.μ.prod ρ, q (π x) = x.1)
    (he : ∀ᵐ x ∂Z.μ.prod ρ, π (Z.R 1 x.1, a x.1 • x.2) = Y.R 1 (π x)) :
    BasedStep (Z:=Z) (Y:=Y) q := by
  have hn : Nonempty F := by
    by_contra h
    have he : (Set.univ : Set F) = ∅ := Set.eq_empty_of_forall_notMem (fun x _ => h ⟨x⟩)
    have hh : ρ Set.univ = 1 := measure_univ
    rw [he, measure_empty] at hh
    exact zero_ne_one hh
  obtain ⟨p⟩ := hn
  let ν : Measure K := CompactGrid.law
  have : ν.IsOpenPosMeasure := by unfold ν CompactGrid.law; infer_instance
  let f : Z.Y × K → Z.Y × F := fun x => (x.1, x.2 • p)
  have hm : MeasurePreserving f (Z.μ.prod ν) (Z.μ.prod ρ) :=
    (MeasurePreserving.id Z.μ).prod (haar_orbit (K:=K) ρ p)
  refine (generator_iff (Z:=Z) (Y:=Y) q).mp ⟨K,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,ν,inferInstance,inferInstance,inferInstance,
    a,ha,π ∘ f,hp.comp hm,hm.quasiMeasurePreserving.ae hb,?_⟩
  filter_upwards [hm.quasiMeasurePreserving.ae he] with x hx
  simpa only [f, Function.comp_apply, mul_smul] using hx

end Katznelson.Lifting.One
end
