module

public import PCoeff.SpotScales
public import PCoeff.Detector

/-! # All positive-time translations localized by the window on a bilateral tape -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}


open Tape

variable (C : Channeled π) (ξ : Tape.Path (Gaps C.row C.L C.R))

def spot (i : ℤ) : Spot C :=
  ⟨future C.cut ξ i,pastAt C.cut C.standard ξ i,
   future_base C.cut ξ i,past_source C.cut C.standard ξ i⟩

theorem spot_step (i : ℤ) :
    (C.spot ξ i).Step (C.spot ξ (i+1)) (part ξ i 1) := by
  constructor
  · simpa only [spot,Nat.cast_one] using (future_word C.cut ξ i 1).symm
  · simpa only [spot,Nat.cast_one] using (past_word C.cut C.standard ξ i 1).symm

theorem localize (hf : ∀ i, (C.spot ξ i).free) (hl : u < Room.fine k C.eps)
    (i : ℤ) (ht : 0 < t) (he : (C.spot ξ i).admits t u) :
    ∃ j, (window C.cut C.standard (test C.row C.L C.R) u).hit ξ j := by
  by_contra! hn
  refine Spot.excludes (C.spot_step ξ) hf ?_ hl i ht he
  intro j
  have hj : part ξ j 1 0 = ξ j := by simp [part]
  rw [hj]
  exact hn j

end Peak.Channeled

end PMix.Fixed
