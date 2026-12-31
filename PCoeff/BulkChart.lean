module

public import PCoeff.BulkExcess
public import PCoeff.PrismChart
public import PCoeff.TraverseEnlarge

/-! # Two possible regimes for the stationary volume of an arbitrary chart -/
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

open Peak Return
variable {π : Equiv.Perm (Fin k)} (S : Shining π)


def hitRatio (u : ℝ) := bulk (test S.row S.L S.R) u / scale k u

def Regular := ∃ κ : ℝ, 0 < κ ∧ Tendsto (hitRatio S) (𝓝[>] 0) (𝓝 κ)

def Abundant := Tendsto (hitRatio S) (𝓝[>] 0) atTop

theorem uniform : Enlarges (test S.row S.L S.R) :=
  enlarged S.cut S.standard S.bent S.swept (Mosaic.rail_of S.label.axis) S.small S.zone.1

theorem principal (h : Regular S) :
    ∃ κ, GeoLead (test S.row S.L S.R) κ := by
  obtain ⟨κ,hκ,ht⟩ := h
  exact ⟨κ,lead_of_limit S.cut S.standard _ (uniform S) hκ ht⟩

theorem secondary (h : Abundant S) :
    Secondary S.cut S.margin (test S.row S.L S.R) :=
  excess_of_limit S.cut S.margin S.standard S.clean _ (uniform S) h

end Prism
end PMix.Fixed
