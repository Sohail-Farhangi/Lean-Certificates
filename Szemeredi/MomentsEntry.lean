module

public import Szemeredi.MomentsReplicaTrace
public import Szemeredi.ArrayGridLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell Face FaceAction coordinate field Hierarchy Motion field_le)
open Szemeredi.Seeds (RelativeTo localField le_localField observed observed_pi)
open Szemeredi.Seeds.Grid (Node support cell address origin support_cell cell_address cell_of_le)

variable {d : ℕ} {X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)} {α β : ProbabilityMeasure (Cell (Node d) X)}
  {D : FaceAction S (Face d) X} {q : Ultrafilter S}
  {Z : Type} [mz : MeasurableSpace Z] {L : Cell (Face d) X → Z}
open Szemeredi.Graph (cylinders cylinders_gen)

attribute [local instance] Ultrafilter.mul

open ProbabilityTheory
variable {J : ProbabilityMeasure (Pair (Face d) X)} {ℓ : Cell (Face d) X → Z}
  [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]


/-! ## The entrance laws on their original sample spaces

Projection of the joint graph to the origin, and to the old grid, removes
the auxiliary output variables from both conditional kernels. -/

structure Entry (J : ProbabilityMeasure (Pair (Face d) X))
    (ρ ν : ProbabilityMeasure (Cell (Face d) X)) (α β : ProbabilityMeasure (Cell (Node d) X))
    (L ℓ : Cell (Face d) X → Z) : Prop where
  label : Measurable L
  meas : Measurable ℓ
  value : L ∘ Prod.snd =ᵐ[(J : Measure _)] ℓ ∘ Prod.fst
  law : (ν : Measure _).map ℓ = (ρ : Measure _).map L
  same : (β : Measure _).map (punctured L) = (α : Measure _).map (punctured L)
  recovery : ∃ r : (Off d → Z) → Z, Measurable r ∧
    L ∘ view 0 =ᵐ[(α : Measure _)] r ∘ punctured L ∧
    ℓ ∘ view 0 =ᵐ[(β : Measure _)] r ∘ punctured L
  origin : condDistrib Prod.snd Prod.fst (J : Measure _) =ᵐ[(ν : Measure _)]
    (condDistrib id L (ρ : Measure _)) ∘ ℓ
  puncture : condDistrib (punctured L) (view 0) (β : Measure _) =ᵐ[(ν : Measure _)]
    (condDistrib (punctured L) (L ∘ view 0) (α : Measure _)) ∘ ℓ

theorem transport_kernel {A B C E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace E] [StandardBorelSpace C] [Nonempty C]
    {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : A → B} {g : B → E} {h : B → C} {τ : Measure E}
    (hf : MeasurePreserving f μ ν) (hg : Measurable g) (hh : Measurable h)
    (hp : MeasurePreserving (g ∘ f) μ τ) :
    condDistrib h g ν =ᵐ[τ] condDistrib (h ∘ f) (g ∘ f) μ := by
  have hk := condDistrib_map (ν := μ) (f := f) hg.aemeasurable hh.aemeasurable
    hf.measurable.aemeasurable
  obtain ⟨_,rfl⟩ := hf
  rwa [hp.map_eq] at hk

theorem Entry.of_graph {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → Cell (Node d) X} {V : Ω → Cell (Face d) X}
    (H : GridLaw ρ ν α β) (hl : Measurable L)
    (hx : MeasurePreserving x μ (β : Measure _))
    (hj : MeasurePreserving (fun z => (view 0 (x z),V z)) μ (J : Measure _))
    (ht : Trace.Conclusion μ (α : Measure _) ν ρ (view 0 ∘ x) V (view 0)
      (punctured L ∘ x) (punctured L) L ℓ) : Entry J ρ ν α β L ℓ := by
  have ha := punctured_meas hl
  have hz := H.witness.comp hx
  have hv : Measurable V := measurable_snd.comp hj.measurable
  obtain ⟨r,hr,hα,hβ⟩ := ht.recovery
  refine ⟨hl,ht.meas,?_,ht.law,?_,⟨r,hr,hα,?_⟩,?_,?_⟩
  · rw [← hj.map_eq]
    exact (ae_map_iff hj.measurable.aemeasurable
      (measurableSet_eq_fun (hl.comp measurable_snd) (ht.meas.comp measurable_fst))).mpr ht.value
  · have he := congrArg (Measure.map Prod.snd) ht.joint
    rw [Measure.map_map measurable_snd (hv.prodMk (ha.comp hx.measurable)),
      Measure.map_map measurable_snd ((view_meas 0).prodMk ha)] at he
    rw [← hx.map_eq,Measure.map_map ha hx.measurable]
    exact he
  · rw [← hx.map_eq]
    exact (ae_map_iff hx.measurable.aemeasurable
      (measurableSet_eq_fun (ht.meas.comp (view_meas 0)) (hr.comp ha))).mpr hβ
  · exact (transport_kernel hj measurable_fst measurable_snd hz).trans ht.origin
  · exact (transport_kernel hx (view_meas 0) ha hz).trans ht.puncture

end Szemeredi.Moments.Grid
