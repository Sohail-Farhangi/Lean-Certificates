module
public import Revision.EHSub
public import Revision.EHRefine

/-! Conditional information and monotonicity under refinement of finite observables. -/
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

def cost (μ : Measure X) (g : X → B) (f : X → A) :=
  observableEntropy μ (fun x => (f x,g x)) - observableEntropy μ f

variable [Nonempty A] [Nonempty B] [Nonempty C]

omit [Nonempty B] in
theorem cost_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f)
    (hg : Measurable g) : 0 ≤ cost μ g f := by
  apply sub_nonneg.mpr
  exact entropy_le μ (hf.prodMk hg) (fun _ _ h => congrArg Prod.fst h)

theorem cost_anti (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) (hd : Determines h f) :
    cost μ g h ≤ cost μ g f := by
  have he := entropy_submod μ hf hg hh
  have h₁ : observableEntropy μ (fun x => (f x,h x)) = observableEntropy μ h := by
    refine entropy_eq μ (hf.prodMk hh) hh ?_
    intro x y
    exact ⟨fun e => congrArg Prod.snd e,fun e => Prod.ext (hd _ _ e) e⟩
  have h₂ : observableEntropy μ (fun x => (f x,g x,h x)) =
      observableEntropy μ (fun x => (h x,g x)) := by
    refine entropy_eq μ (hf.prodMk (hg.prodMk hh)) (hh.prodMk hg) ?_
    intro x y
    simp only [Prod.mk.injEq]
    exact ⟨fun e => ⟨e.2.2,e.2.1⟩,fun e => ⟨hd _ _ e.1,e.2,e.1⟩⟩
  rw [h₁,h₂] at he
  unfold cost
  linarith

end Katznelson.TailBound
end
