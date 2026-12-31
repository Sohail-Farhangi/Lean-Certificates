module

public import PCoeff.TapeLimits

/-! # Covariance of the incoming coordinate under translations -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Tape
variable {ξ ζ : Tape.Path (Gaps r A J)} {s t : ℤ}


theorem past_move (ξ : Tape.Path (Gaps r A J)) (i t : ℤ) :
    pastAt C hs (fun j ↦ ξ (i+j)) t = pastAt C hs ξ (i+t) := by
  apply rear_unique C hs
  intro n
  have h : rearWord (fun j ↦ ξ (i+j)) t n = rearWord ξ (i+t) n := by
    funext j
    simp [rearWord,part,sub_eq_add_neg,add_assoc]
  rw [← h]
  exact past_tile C hs _ t n

end Return

end PMix.Fixed
