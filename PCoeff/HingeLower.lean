module

public import PCoeff.HingeLift
public import PCoeff.HingeRecurring
public import PCoeff.BulkChart

/-! # A positive lower limit from a reachable three-label pattern -/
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


open Hinge Dock Peak Return
variable {π : Equiv.Perm (Fin k)} (S : Shining π)

def Substantial := ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), c ≤ hitRatio S u

theorem fan_lower (hp : Reach S.row p) (L : Fan p i j w) (hs' : Simple p) :
    Substantial S := by
  obtain ⟨d,hd,hv⟩ := L.toLoop.nursery_pos j (by
    have := S.cut.ne
    obtain ⟨l,h⟩ := hp
    obtain ⟨x,hx⟩ := S.standard.bulk_nonempty
    exact ⟨_,undo_inside h S.standard.1 hx.1⟩)
  obtain ⟨σ,hσ,hM⟩ := exp_moment S.cut S.standard
  have hh := Dock.recurring S.cut S.standard S.clean hp L hs' hd
    (Mosaic.rail_of S.label.axis) S.zone.1 S.small hσ hM
  obtain ⟨c,hc,h⟩ := steady S.cut.rank hσ (sharePrice_pos S.cut S.standard hv) (mass_nn S.cut σ)
    (g:=fun u ↦ Return.bulk (test S.row S.L S.R) (budget k d * u)) hh
  exact undo_scale k (budget_pos k hd) hc (g:=Return.bulk (test S.row S.L S.R)) h

end Prism
end PMix.Fixed
