module
public import Revision.ZRule
public import Revision.ZFinite

/-! An ergodic action has finite multiplicity for every orthogonal matrix rule over an invariant base. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Rule
theorem finite (A : Rule Y H ι) (he : Transitive φ H) : FiniteDimensional ℝ A.sol :=
  State.finite A.sol (A.inner he)

theorem dim (A : Rule Y H ι) (he : Transitive φ H) :
    Module.finrank ℝ A.sol ≤ Fintype.card ι := by
  have := A.finite he
  simpa using State.bounded_rank A.sol (A.inner he) ⊤
end Rule

end Katznelson.Lifting.Averaging.ZeroMean
end
