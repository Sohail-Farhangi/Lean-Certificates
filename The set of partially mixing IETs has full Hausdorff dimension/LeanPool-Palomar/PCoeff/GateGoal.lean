module

public import PCoeff.GateFinal
public import PCoeff.TwinGoal

/-! # Reduction to large products on solitary charts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open Peak Hinge.Strand

def LargeProducts := ∀ k, 4 ≤ k → ∀ (π : Equiv.Perm (Fin k)) (S : Shining π),
  Peak.Symmetric S → Solitary S.row → Gate.Vanishing S

theorem theoremC_of_large (h : LargeProducts) : TheoremC := by
  apply theoremC_of_twin
  intro k hk π S ht hs
  exact ⟨_,Gate.of_vanishing hk ht hs (h k hk π S ht hs)⟩

end Prism
end PMix.Fixed
