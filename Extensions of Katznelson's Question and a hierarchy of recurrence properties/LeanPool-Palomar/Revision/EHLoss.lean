module
public import Revision.EHUpper

/-! Adjoining a finite observation decreases conditional entropy by at most its own entropy. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


variable {X A B C : Type} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Fintype A] [Fintype B] [Fintype C]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {f : X → A} {g : X → B} {h : X → C}
variable [Nonempty A] [Nonempty B] [Nonempty C]

omit [Nonempty C] in
theorem cost_loss (μ : Measure X) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    cost μ g f ≤ cost μ g (fun x => (f x,h x)) + observableEntropy μ h := by
  have hm : observableEntropy μ (fun x => (f x,g x)) ≤
      observableEntropy μ (fun x => ((f x,h x),g x)) :=
    entropy_le μ ((hf.prodMk hh).prodMk hg)
      (fun _ _ hx => congrArg (fun z : (A × C) × B => (z.1.1,z.2)) hx)
  unfold cost
  linarith [observableEntropy_prod_le μ hf hh]

end Katznelson.TailBound
end
