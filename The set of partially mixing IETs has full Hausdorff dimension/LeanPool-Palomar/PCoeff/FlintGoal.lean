module

public import PCoeff.FlintLimitGoal

/-! # A smaller outstanding estimate for the dimension expansion -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
open Peak Hinge.Strand

def PinnedEstimate := ∀ k, 4 ≤ k → ∀ (π : Equiv.Perm (Fin k)) (S : Shining π),
  Peak.Symmetric S → Solitary S.row → Gate.NegligiblePins S

theorem theoremC_of_pinned (h : PinnedEstimate) : TheoremC := by
  apply theoremC_of_twin
  intro k hk π S ht hs
  exact ⟨_,Gate.pin_limit hk ht hs (fun A ↦ A.full_signal S.standard (by omega) hs)
    (h k hk π S ht hs)⟩

end Prism
end PMix.Fixed
