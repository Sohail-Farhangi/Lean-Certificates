module

public import PCoeff.MoorPins

/-! # The remaining estimate after the standard terminal windows -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
open Peak Hinge.Strand

def ExileEstimate := ∀ k, 4 ≤ k → ∀ (π : Equiv.Perm (Fin k)) (S : Shining π),
  Peak.Symmetric S → Solitary S.row → Gate.TailEstimate S

theorem theoremC_of_exiled (h : ExileEstimate) : TheoremC := by
  apply theoremC_of_pinned
  intro k hk π S ht hs
  exact (h k hk π S ht hs).pins hk ht hs

end Prism
end PMix.Fixed
