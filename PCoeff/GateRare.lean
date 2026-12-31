module

public import PCoeff.GateShrink
public import PCoeff.GateGoal

/-! # A version that only charges large products not counted at the enlarged threshold -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open Peak Hinge.Strand

def RareExceptions := ∀ k, 4 ≤ k → ∀ (π : Equiv.Perm (Fin k)) (S : Shining π),
  Peak.Symmetric S → Solitary S.row → Gate.SmallExcess S

theorem theoremC_of_rare (h : RareExceptions) : TheoremC := by
  apply theoremC_of_twin
  intro k hk π S ht hs
  exact ⟨_,Gate.of_excess hk ht hs (h k hk π S ht hs)⟩

end Prism
end PMix.Fixed
