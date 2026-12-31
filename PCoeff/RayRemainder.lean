module

public import PCoeff.RayCapture

/-! # An exact reduction of Theorem C to the contribution outside the fan windows -/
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


open Hinge Hinge.Strand Dock


def fanRatio := massRatio S.row S.L S.R (captured S.row S.L S.R)
def extraRatio := massRatio S.row S.L S.R (other S.row S.L S.R)

theorem fan_limit (hk : 4 ≤ k) (hs : Solitary S.row) :
    Tendsto (fanRatio S) (𝓝[>] 0) (𝓝 (coefficient S.row S.L S.R)) :=
  captured_limit S.cut S.standard S.clean (by omega) hs S.small
    (fun x hx ↦ (S.zone.1 x hx).1)

theorem split_ratio (u : ℝ) : fanRatio S u + extraRatio S u = hitRatio S u := by
  have := law_one S.cut S.standard
  have hm : MeasurableSet (flashes S.row S.L S.R u) :=
    MeasurableSet.iUnion fun h ↦ h.broad_meas S.cut u
  rw [fanRatio,extraRatio,massRatio,massRatio,← add_div,captured,other,
    measureReal_inter_add_sdiff hm]
  rfl

def Remaining := ∀ k, 4 ≤ k → ∀ (π : Equiv.Perm (Fin k)) (S : Shining π),
  Solitary S.row → ∃ κ, Tendsto (extraRatio S) (𝓝[>] 0) (𝓝 κ)

theorem theoremC_of_remaining (h : Remaining) : TheoremC := by
  apply theoremC_of_convergence
  intro k hk π S hs
  obtain ⟨κ,hκ⟩ := h k hk π S hs
  exact ⟨_,((fan_limit S hk hs).add hκ).congr (split_ratio S)⟩

end Prism
end PMix.Fixed
