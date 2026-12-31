module

public import PCoeff.Decode

/-! # Forward and backward indices of the decoded tape -/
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

open Sector
variable {U V : Set (Space k)}

variable {e : Endpoints k}


include C in
theorem decode_front (w : Block r A J n) (hw : e.1 ∈ tile w) :
    part (decode r A J e) 0 n = w := by
  funext ⟨i,hi⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv (α:=Gaps r A J) (i+1) m).surjective w
  change decode r A J e (0+i) = Fin.append u v (Fin.castAdd m (Fin.last i))
  rw [zero_add,Fin.append_left]
  rw [show (↑i : ℤ) = Int.ofNat i from rfl,decode]
  rw [Tape.select_eq (C.disjoint _) (front_drop C _ _ hw)]

include C hs hc in
theorem decode_rear (w : Block r A J n) (hw : e.2 ∈ rear w) :
    part (decode r A J e) (-(n:ℤ)) n = w := by
  funext ⟨i,hi⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hi
  have he : n = i+(m+1) := by omega
  clear hm
  subst n
  obtain ⟨⟨u,v⟩,rfl⟩ := (Fin.appendEquiv (α:=Gaps r A J) i (m+1)).surjective w
  change decode r A J e (-↑(i+(m+1):ℕ)+i) = Fin.append u v (Fin.natAdd i 0)
  rw [show -↑(i+(m+1):ℕ)+i = Int.negSucc m by omega,Fin.append_right,decode]
  rw [Tape.select_eq (rear_disjoint C hs hc _) (rear_forget C hs _ _ hw)]

end Return

end PMix.Fixed
