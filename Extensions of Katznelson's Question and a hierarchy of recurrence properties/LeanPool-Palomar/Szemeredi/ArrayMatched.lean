module
public import Szemeredi.ArraySymmetry

/-! # The two samplers have identical labels and the target conditional law -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Keys)
open Graph.Lift

variable {d : ℕ} {X M Z : Type} [MeasurableSpace X] [MeasurableSpace M] [MeasurableSpace Z]
  {ρ : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)
  {o v : M → X} {ℓ : Cell (Face d) X → Z}
  {π : Measure (Full d M)} {μ : Measure (Paired d M)}
  {ξ : Measure (Cell (Face d) M)} {W : Trial d M → Full d X}

abbrev chosen (K : Keys ρ) (v : M → X) (z : Paired d M) := outcome K v z ∘ branch 0
abbrev setup (z : Paired d M) := originAt 0 z.1

omit [MeasurableSpace M] in
theorem on_branch (o : M → X) (z : Source d M) :
    augment K (each o) z ∘ branch 0 = fresh K (each o) (originAt 0 z) :=
  grow_branch K 0 (each o z.1,z.2)

theorem selected_label (hc : Coupled K π ℓ o v μ) (s : Fin d → ℕ) :
    ∀ᵐ z ∂μ, ℓ (chosen K v z ∘ cell s) = ℓ (fresh K (each o) (setup z) ∘ cell s) := by
  let t := fun i => shell 0 (s i)
  have hh : branch (0 : Fin d → ℕ) ∘ cell s = cell t := funext fun i => reindex_cell _ _ _
  filter_upwards [hc.labels] with z hz
  rw [setup,← on_branch]
  unfold chosen
  rw [Function.comp_assoc,Function.comp_assoc,hh]
  exact congrFun hz t

variable [IsProbabilityMeasure π]
  (hp : MeasurePreserving (fun x => x ∘ cell 0) π ξ)
  (hc : Coupled K π ℓ o v μ)

include hp hc in
theorem selected_fresh (hv : Measurable v) :
    μ.map (fun z => ((setup z).1,chosen K v z)) = marked ξ (noise _) (fresh K (each v)) := by
  have hm := (originAt_mp hp).comp hc.second
  have he : (fun z => ((setup z).1,chosen K v z)) =
      (fun t => (t.1,fresh K (each v) t)) ∘ (originAt 0 ∘ Prod.map Prod.fst id) := by
    funext z
    exact Prod.ext rfl (on_branch K v (z.1.1,z.2))
  rw [he,← Measure.map_map (measurable_fst.prodMk (fresh_meas K (each_meas hv))) hm.measurable,
    hm.map_eq]
  rfl

theorem chosen_meas (hv : Measurable v) : Measurable (chosen K v (M := M)) := by
  apply Measurable.of_eval
  intro u
  exact (measurable_pi_apply _).comp ((augment_meas K (each_meas hv)).comp (measurable_fst.prodMap measurable_id))

abbrev recasts (μ : Measure (Paired d M)) (v : M → X)
    (ξ : Measure (Cell (Face d) M)) (W : Trial d M → Full d X) : Prop :=
  MeasurePreserving (fun z => (onTrial z,W z)) (trialLaw d ξ)
    (μ.map fun w => (setup w,chosen K v w))

include hp hc in
theorem recasts_fresh (hv : Measurable v) (hr : recasts K μ v ξ W) :
    marked ξ ((noise (Node d)).prod (draws (Face d))) W = marked ξ (noise _) (fresh K (each v)) := by
  have ht := congrArg (fun θ => Measure.map (fun w : Pack d M × Full d X => (w.1.1,w.2)) θ) hr.map_eq
  have hm : Measurable (fun w : Pack d M × Full d X => (w.1.1,w.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hk : Measurable (fun z => (setup z,chosen K v z)) :=
    ((originAt_mp hp).comp hc.first).measurable.prodMk (chosen_meas K hv)
  rw [Measure.map_map hm hr.measurable, Measure.map_map hm hk] at ht
  exact ht.trans (selected_fresh K hp hc hv)

include hp hc in
theorem recasts_label [MeasurableEq Z] (ho : Measurable o) (hv : Measurable v) (hℓ : Measurable ℓ)
    (hr : recasts K μ v ξ W) (s : Fin d → ℕ) :
    ∀ᵐ z ∂trialLaw d ξ, ℓ (W z ∘ cell s) = ℓ (fresh K (each o) (onTrial z) ∘ cell s) := by
  let E := {w : Pack d M × Full d X | ℓ (w.2 ∘ cell s) = ℓ (fresh K (each o) w.1 ∘ cell s)}
  have he : MeasurableSet E :=
    measurableSet_eq_fun (hℓ.comp (Measurable.of_eval fun _ => (measurable_pi_apply _).comp measurable_snd))
      (hℓ.comp (Measurable.of_eval fun _ => (measurable_pi_apply _).comp
        ((fresh_meas K (each_meas ho)).comp measurable_fst)))
  have hm : Measurable (fun z => (setup z,chosen K v z)) :=
    ((originAt_mp hp).comp hc.first).measurable.prodMk (chosen_meas K hv)
  have hg : ∀ᵐ w ∂μ.map (fun z => (setup z,chosen K v z)), w ∈ E :=
    (ae_map_iff hm.aemeasurable he).mpr (selected_label K hc s)
  exact hr.quasiMeasurePreserving.ae hg

end Szemeredi.Seeds.Grid
