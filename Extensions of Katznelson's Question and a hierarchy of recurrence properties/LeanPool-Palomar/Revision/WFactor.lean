module
public import Revision.WModel
public import Katznelson.Factor

/-! Composition with an equivariant probability-preserving factor preserves the compact cover. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

theorem SkewStep.factor {Z X Y : Process} (h : SkewStep Z X) (π : X.Y → Y.Y)
    (hp : MeasurePreserving π X.μ Y.μ) (he : ∀ j x, π (X.R j x) = Y.R j (π x)) :
    SkewStep Z Y := by
  obtain ⟨K,_,_,_,_,_,_,η,_,_,_,a,⟨p⟩⟩ := h
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    η,inferInstance,inferInstance,inferInstance,a,⟨⟨π ∘ p.π,hp.comp p.mp,?_⟩⟩⟩
  intro j
  filter_upwards [p.intertwine j] with z hz
  rw [comp_apply,comp_apply,hz,he]

end Katznelson.Lifting
end
