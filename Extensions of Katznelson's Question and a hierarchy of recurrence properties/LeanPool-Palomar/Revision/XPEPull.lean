module
public import Revision.XPEModel

/-! Pulling back all finite observables, and the exact intersection identity on cylinders. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound.Symbols
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Lifting MeasureTheory
open scoped ENNReal

variable {Z Y : Process} {A : Set Z.Y}
theorem pull (p : Z.Y → Y.Y) (hp : MeasurePreserving p Z.μ Y.μ)
    (he : ∀ j y, p (Z.R j y) = Y.R j (p y)) (hz : ZeroEntropy Z) : ZeroEntropy Y := by
  intro E _ _ _ _ f hf ε hε
  filter_upwards [hz (f ∘ p) (hf.comp hp.measurable) ε hε] with k hk
  refine le_trans (le_of_eq ?_) hk
  unfold info observableEntropy
  apply congrArg shannonEntropy
  funext a
  have h : name Z (f ∘ p) k = name Y f k ∘ p := by
    ext z i
    simp only [name,Function.comp_apply,he]
  simp only [h,Set.preimage_comp,measureReal_def]
  rw [hp.measure_preimage ((name_meas hf k) (measurableSet_singleton a)).nullMeasurableSet]

theorem probabilities (h : MeasurableSet A) (I : Finset ℤ) :
    (law h : Measure Bits) {x | ∀ i ∈ I, x i = 1} = Z.μ (block Z A I) := by
  have hm : MeasurableSet {x : Bits | ∀ i ∈ I, x i = 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.biInter I.countable_toSet
      (fun i _ => (measurable_pi_apply i) (measurableSet_singleton 1))
  rw [← (read_mp h).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext x
  simp [read,block]


end Katznelson.TailBound.Symbols
end
