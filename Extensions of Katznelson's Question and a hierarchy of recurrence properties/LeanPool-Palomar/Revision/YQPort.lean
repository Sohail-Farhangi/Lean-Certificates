module
public import Revision.YQEquiv
public import Revision.YTTop
public import Revision.ZLetter

/-! A coordinate map whose action by a chosen family of symmetries is an integer shift of the target process. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Acts (B μ)} {A : Base (B.state μ)} {Y Z : Process}

structure Port (H : Acts (B μ)) (Z : Process) where
  π : Ω → Z.Y
  mp : MeasurePreserving π μ Z.μ
  moves : ∀ g ∈ H, ∃ j : ℤ, ∀ z, g (B.pull mp z) = B.pull mp (B.pull (Z.mp j) z)

structure Saturated (A : Base (B.state μ)) (H : Acts (B μ)) : Prop where
  erg : Transitive (B.state μ) H
  stable : Averaging.ZeroMean.Stable A H
  capture : ∀ x, Letter A H x → x ∈ A.S

namespace Port
variable (p : Port H Y) (q : Levels.Factor Y Z)

def below : Port H Z where
  π := q.π ∘ p.π
  mp := q.mp.comp p.mp
  moves g hg := by
    obtain ⟨j,hj⟩ := p.moves g hg
    refine ⟨j,fun z => ?_⟩
    rw [← B.pull_comp p.mp q.mp,← B.pull_comp p.mp q.mp,hj,intertwine q.mp (Y.mp j) (Z.mp j) (q.eq j)]

def Inside (p : Port H Y) (A : Base (B.state μ)) : Prop := ∀ z, B.pull p.mp z ∈ A.S
end Port

end Katznelson.Lifting.Fibres
end
