module
public import Katznelson.RouteFleet
public import Katznelson.RouteCost

/-! The role graph has exactly one different low coordinate and a common band across all of the active earlier masks. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {S : Set Profile} (P : Plan S) (A : Fleet) (n i : ℕ)

/-- Only actual channels occur. There are no such channels between
the start of the batch and the role's high endpoint. -/
abbrev Active := {u : Fin (start n) // i ≤ u.val ∧ P.atRank u.val (ask i) ≠ P.p n (ask i)}

abbrev Factor (u : Active P n i) := (A u.val.val).C.Y (slot u.property.1)
abbrev Sample (u : Active P n i) := (A u.val.val).C.T
abbrev Label := ZMod (q i) × ∀ u : Active P n i, Factor P A n i u

def step (u : Active P n i) : Fin (q i) → Sample P A n i u → Factor P A n i u :=
  ((A u.val.val).C.data (slot u.property.1)).step

def moves := Channels.simultaneous (step P A n i)

def side : Label P A n i → Label P A n i → Prop :=
  Channels.edges (Channels.combine (Channels.mixed (moves P A n i)))

theorem ratio : Thin (side P A n i) (η i) := by
  apply Channels.low_ratio (NeZero.pos _) (lower i)
  exact Channels.common (β:=fun _ => 1/(q i:ℝ)) (s:=step P A n i)
    (fun u => ((A u.val.val).C.data (slot u.property.1)).fair) (fun _ => le_rfl)

theorem unequal {a b : Label P A n i} (he : side P A n i a b) : a.1.val ≠ b.1.val := by
  obtain ⟨⟨d,j⟩,rfl⟩ := he
  change a.1.val ≠ (a.1+d.val).val
  intro h
  have hy : a.1 = a.1+d.val := by simpa using congrArg (fun k : ℕ => (k : ZMod (q i))) h
  exact d.property (add_left_cancel (hy.symm.trans (add_zero _).symm))

end Katznelson.Routing
end
