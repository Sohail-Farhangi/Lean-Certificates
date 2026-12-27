module
public import Revision.UComponents

/-! Integrated laws give the component criterion, allowing measurable models and almost everywhere conjugacies. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


open scoped ENNReal
def Mixture (P : Process → Prop) (Y : Process) :=
  ∃ (I : Type) (_ : MeasurableSpace I) (ρ : Measure I) (_ : IsProbabilityMeasure ρ)
    (Z : I → Process) (p : ∀ i, Chart (Z i) Y), (∀ᵐ i ∂ρ, P (Z i)) ∧
    ∀ A, MeasurableSet A →
      AEMeasurable (fun i => (Z i).μ ((p i).π ⁻¹' A)) ρ ∧
      Y.μ A = ∫⁻ i, (Z i).μ ((p i).π ⁻¹' A) ∂ρ

theorem Mixture.components {P : Process → Prop} {Y : Process} (h : Mixture P Y) :
    ByComponents P Y := by
  obtain ⟨I,m,ρ,_,Z,p,hz,he⟩ := h
  refine ⟨I,m,ρ,Z,p,hz,fun A ha => ?_⟩
  obtain ⟨meas,e⟩ := he _ ha
  rw [e]
  exact lintegral_eq_zero_iff' meas

theorem ByComponents.mono {P Q : Process → Prop} {Y : Process}
    (h : ByComponents P Y) (f : ∀ Z, P Z → Q Z) : ByComponents Q Y := by
  obtain ⟨I,m,ρ,Z,p,hz,he⟩ := h
  exact ⟨I,m,ρ,Z,p,hz.mono (fun _ hi => f _ hi),he⟩


end Katznelson.Lifting
end
