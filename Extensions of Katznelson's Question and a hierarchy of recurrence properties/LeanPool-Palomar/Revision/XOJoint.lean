module
public import Revision.XOOrbit
public import Revision.XSJoin

/-! §21.2. Joint towers: a homogeneous compact successor for a pair of generators. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

variable {Z P : Plane} {K F : Type} [MetricSpace K] [CompactSpace K] [Group K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace F] [MulAction K F] [MulAction.IsPretransitive K F] [MeasurableSMul₂ K F]

/-- Only the base needs joint ergodicity; neither generator is assumed ergodic.
The fibre law is given, not defined by hand using a quotient. -/
theorem Joint.step_homogeneous (h : Joint Z) (hz : Z.ergodic)
    (ρ : Measure F) [IsProbabilityMeasure ρ] [SMulInvariantMeasure K F ρ]
    (c : Pair → Z.X → K) (π : Z.X × F → P.X) (hp : MeasurePreserving π (Z.μ.prod ρ) P.μ)
    (he : ∀ j, ∀ᵐ x ∂Z.μ.prod ρ, π (Z.S j x.1,c j x.1 • x.2) = P.S j (π x)) :
    Joint P := by
  have hn : Nonempty F := by
    by_contra h'
    have he' : (Set.univ : Set F) = ∅ := Set.eq_empty_of_forall_notMem (fun x _ => h' ⟨x⟩)
    have hh : ρ Set.univ = 1 := measure_univ
    rw [he', measure_empty] at hh
    exact zero_ne_one hh
  obtain ⟨p⟩ := hn
  let f : Z.X × K → Z.X × F := fun x => (x.1, x.2 • p)
  have hm : MeasurePreserving f (Z.μ.prod CompactGrid.law) (Z.μ.prod ρ) :=
    (MeasurePreserving.id Z.μ).prod (One.haar_orbit (K:=K) ρ p)
  refine Joint.step (K:=K) (ν:=CompactGrid.law) h hz ⟨π ∘ f,hp.comp hm,c,?_⟩
  intro j
  filter_upwards [hm.quasiMeasurePreserving.ae (he j)] with x hx
  simpa only [f, Function.comp_apply, mul_smul] using hx

end Katznelson.Lifting.Averaging
end
