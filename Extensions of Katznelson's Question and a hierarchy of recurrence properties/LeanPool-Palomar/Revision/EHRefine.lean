module
public import Revision.EHFiniteObservableEntropy

/-! Entropy monotonicity from equality on fibers, without choosing measurable inverses. -/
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

def Determines (f : X → A) (g : X → B) := ∀ x y, f x = f y → g x = g y

omit mX [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem Determines.factors [Nonempty B] (h : Determines f g) : ∃ p, g = p ∘ f := by
  classical
  have he (a : A) : ∃ b, ∀ x, f x = a → g x = b := by
    by_cases h' : ∃ x, f x = a
    · obtain ⟨x,rfl⟩ := h'
      exact ⟨g x,fun y hy => h y x hy⟩
    exact ⟨Classical.arbitrary B,fun x hx => (h' ⟨x,hx⟩).elim⟩
  choose p hp using he
  exact ⟨p,funext fun x => hp _ x rfl⟩

theorem entropy_le [Nonempty B] (μ : Measure X) [IsProbabilityMeasure μ] (hf : Measurable f)
    (h : Determines f g) : observableEntropy μ g ≤ observableEntropy μ f := by
  obtain ⟨p,rfl⟩ := h.factors
  exact observableEntropy_comp_le μ hf (measurable_of_finite p)

theorem entropy_eq [Nonempty A] [Nonempty B] (μ : Measure X) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x y, f x = f y ↔ g x = g y) : observableEntropy μ f = observableEntropy μ g :=
  le_antisymm (entropy_le μ hg (fun x y => (h x y).mpr)) (entropy_le μ hf (fun x y => (h x y).mp))

end Katznelson.TailBound
end
