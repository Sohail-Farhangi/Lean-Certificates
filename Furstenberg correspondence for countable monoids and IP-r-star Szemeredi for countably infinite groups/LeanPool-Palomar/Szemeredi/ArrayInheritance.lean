module
public import Szemeredi.MomentsGridLaw

/-! # Hierarchy of an arbitrary compatible whole-grid coupling -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Moments.Grid

open Szemeredi.Graph (Cell Face Hierarchy)
open Szemeredi.Seeds.Grid

variable {d : ℕ} {X : Type} [MeasurableSpace X]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)} {α β : ProbabilityMeasure (Cell (Node d) X)}

theorem GridLaw.hierarchy (H : GridLaw ρ ν α β) (h : Hierarchy ρ ν)
    (δ : ProbabilityMeasure (Cell (Node d) X))
    (hd : ∀ s, MeasurePreserving (fun x => x ∘ cell s) (δ : Measure (Cell (Node d) X))
      (ρ : Measure (Cell (Face d) X)) ∨
      MeasurePreserving (fun x => x ∘ cell s) (δ : Measure (Cell (Node d) X))
      (ν : Measure (Cell (Face d) X))) : Hierarchy α δ := by
  refine ⟨H.reference_fresh,?_,?_⟩
  · intro j i hij
    obtain ⟨f,hf,hr,hw⟩ := h.restrict _ _ (support_mono hij)
    have hi : cell (address j) (support i) = i := cell_of_le (i := support j) (by rwa [cell_address])
    refine ⟨f,hf,?_,?_⟩
    · simpa only [Function.comp_apply,hi,cell_address] using
        (H.reference (address j)).quasiMeasurePreserving.ae hr
    · rcases hd (address j) with ha|ha
      · simpa only [Function.comp_apply,hi,cell_address] using ha.quasiMeasurePreserving.ae hr
      · simpa only [Function.comp_apply,hi,cell_address] using ha.quasiMeasurePreserving.ae hw
  · intro j
    have he (μ : Measure (Cell (Node d) X)) (ξ : Measure (Cell (Face d) X))
        (hp : MeasurePreserving (fun x => x ∘ cell (address j)) μ ξ) :
        μ.map (fun x => x j) = ξ.map (fun y => y (support j)) := by
      rw [← hp.map_eq,Measure.map_map (measurable_pi_apply _) hp.measurable]
      simp [Function.comp_def]
    rw [he _ _ (H.reference (address j))]
    rcases hd (address j) with ha|ha
    · exact (he _ _ ha).symm
    · exact (h.agree _).trans (he _ _ ha).symm

end Szemeredi.Moments.Grid
