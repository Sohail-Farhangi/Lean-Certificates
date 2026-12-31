module

public import PCoeff.FabricFree
public import PCoeff.SpotBound

/-! # One separated point suffices on the whole tape -/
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

theorem spot_free_nat (i : ℤ) (n : ℕ) :
    (C.spot ξ i).free ↔ (C.spot ξ (i+n)).free := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,ih]
    exact (C.spot_step ξ (i+n)).route.free

theorem spot_free (i j : ℤ) :
    (C.spot ξ i).free ↔ (C.spot ξ j).free := by
  rcases le_total i j with h|h
  · simpa only [show i + ((j-i).toNat:ℤ) = j by omega] using C.spot_free_nat ξ i (j-i).toNat
  simpa only [show j + ((i-j).toNat:ℤ) = i by omega] using (C.spot_free_nat ξ j (i-j).toNat).symm

end Peak.Channeled

end PMix.Fixed
