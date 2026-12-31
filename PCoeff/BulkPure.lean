module

public import PCoeff.BulkBudget
public import PCoeff.ShiningTarget

/-! # Genuine insertions from solitary charts -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}


open Peak PMix.Lineage
variable {n : ℕ} {π : Equiv.Perm (Fin (n+2))} (S : Shining π)

theorem genuine (hk : 4 ≤ n+2) (hs : Solitary S.row)
    (h : PMix.Lineage.Reach S) :
    (chartSection S).Insert Set.univ true := by
  obtain ⟨O,hg⟩ := clean S.standard hs
  exact from_open_chart S hk ((hs _ (reach_self _)).nonflat hk) O hg h

end Prism
end PMix.Fixed
