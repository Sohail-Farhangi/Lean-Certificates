module

public import PCoeff.HingeInitial
public import PCoeff.HingeMinimum
public import PCoeff.HingeLower
public import PCoeff.SolitaryGoal

/-! # A positive lower limit on every stationary chart -/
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


open Hinge Peak

theorem fan_all (hk : 4 ≤ k) (hs : Solitary r) (h : Axis r o w A B) :
    Can r := minimal (initial hk hs h)

theorem substantial {π : Equiv.Perm (Fin k)} (S : Shining π)
    (hk : 4 ≤ k) : Substantial S := by
  by_cases hs : Solitary S.row
  · obtain ⟨p,i,j,w,hp,L⟩ := fan_all hk hs S.label.axis
    exact fan_lower S hp L (hs p hp)
  · exact ⟨1,one_pos,(abundant_of_not_solitary S hk hs).eventually (eventually_ge_atTop 1)⟩

def SolitaryConvergence := ∀ k, 4 ≤ k → ∀ (π : Equiv.Perm (Fin k)) (S : Shining π),
  Solitary S.row → ∃ κ, Tendsto (hitRatio S) (𝓝[>] 0) (𝓝 κ)

theorem theoremC_of_convergence (h : SolitaryConvergence) : TheoremC := by
  apply theoremC_of_solitary
  intro k hk π S hs
  obtain ⟨κ,hκ⟩ := h k hk π S hs
  obtain ⟨c,hc,hh⟩ := substantial S hk
  exact ⟨κ,hc.trans_le (ge_of_tendsto hκ hh),hκ⟩

end Prism
end PMix.Fixed
