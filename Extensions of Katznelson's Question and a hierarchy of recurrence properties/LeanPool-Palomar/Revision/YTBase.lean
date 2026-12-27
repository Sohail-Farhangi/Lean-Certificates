module
public import Revision.WModel

/-! Compact covers over the specified lower factor. The base identity is needed to project finite-rank coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Reduction

def BasedStep {Z Y : Process} (q : Y.Y → Z.Y) : Prop :=
  ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (_ : Group K)
    (_ : IsTopologicalGroup K) (_ : MeasurableSpace K) (_ : BorelSpace K)
    (ν : Measure K) (_ : IsProbabilityMeasure ν) (_ : ν.IsMulLeftInvariant)
    (_ : ν.IsOpenPosMeasure), ∃ (a : Raw Z K) (p : RawCover a ν Y),
      ∀ᵐ x ∂Z.μ.prod ν, q (p.π x) = x.1

inductive BasedTower : Process → Prop where
  | point {Z : Process} (hz : Subsingleton Z.Y) : BasedTower Z
  | step {Z Y : Process} (h : BasedTower Z) (q : Levels.Factor Y Z)
      (s : BasedStep (Y:=Y) (Z:=Z) q.π) : BasedTower Y
  | limit {Y : Process} {I : Type} [Countable I] (X : I → Process)
      (h : ∀ i, BasedTower (X i)) (a : Levels.Approx Y (fun Z => ∃ i, X i = Z)) :
      BasedTower Y

theorem BasedStep.factor {Z X Y : Process} {q : X.Y → Z.Y} {v : Y.Y → Z.Y}
    (h : BasedStep (Y:=X) (Z:=Z) q) (π : X.Y → Y.Y) (hp : MeasurePreserving π X.μ Y.μ)
    (he : ∀ j x, π (X.R j x) = Y.R j (π x)) (hb : ∀ x, v (π x) = q x) :
    BasedStep (Y:=Y) (Z:=Z) v := by
  obtain ⟨K,_,_,_,_,_,_,η,_,_,_,a,p,ha⟩ := h
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    η,inferInstance,inferInstance,inferInstance,a,⟨π ∘ p.π,hp.comp p.mp,?_⟩,?_⟩
  · intro j
    filter_upwards [p.intertwine j] with z hz
    rw [comp_apply,comp_apply,hz,he]
  · exact ha.mono fun z hz => (hb _).trans hz

end Katznelson.Lifting
end
