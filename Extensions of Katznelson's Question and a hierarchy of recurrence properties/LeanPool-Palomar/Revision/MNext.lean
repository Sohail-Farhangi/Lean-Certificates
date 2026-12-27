module
public import Revision.MPhase

/-! Each additional prefix augments the measurable height bound by one. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain



open Lifting MeasureTheory
variable {n k : ℕ} {g : Motion (X n)} {d : Base}
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : System Y} {μ : ProbabilityMeasure Y}

theorem Model.next (C : Model g (k+1) S) (h : Tri g d) (hk : k < n)
    (hu : ∃! η, S.InvariantLaw η) (he : S.ErgodicLaw μ)
    {ν : ProbabilityMeasure (Trunc n k)} (hz : (lower h k).ErgodicLaw ν)
    (ht : Height (k+1) (measured hz.1)) : Height (k+1+1) (measured he.1) := by
  let e := Continuous.homeoOfEquivCompactToT2
    (f:=Equiv.ofBijective (C.pairMap hk) ⟨C.pairMap_inj hk,C.pairMap_onto hk⟩)
    (C.pairMap_cont hk)
  exact add_level ht (pair_ergodic hz) hu he e.toMeasurableEquiv
    (Model.phase g hk) (fun j => (Model.phase_cont hk j).measurable) (C.pairMap_acts hk h)

end Katznelson.Stack
end
