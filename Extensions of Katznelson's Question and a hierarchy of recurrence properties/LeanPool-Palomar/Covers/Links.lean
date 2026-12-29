module
public import Covers.Specs

/-! Restriction to a block preserves the one-exception Fourier estimate, even for empty products. -/
@[expose] public section
noncomputable section
namespace Katznelson.Gears
open Finset Switches Routing
open scoped ENNReal

variable {r : Specs} {S : Set Profile} (P : Plan S) (A : Factory r) (n i : ℕ)

abbrev Mask (u : Active P n i) := (A u.val.val).C.Y (slot u.property.1)
abbrev Ticket (u : Active P n i) := (A u.val.val).C.T
abbrev LabelAt := ZMod (q i) × ∀ u : Active P n i, Mask P A n i u

def stride (u : Active P n i) : Fin (width i) → Ticket P A n i u → Mask P A n i u :=
  ((A u.val.val).C.data (slot u.property.1)).step

def steps (j : ℕ) := Channels.simultaneous (fun u b => stride P A n i u (pick i j b))

def link (j : ℕ) : LabelAt P A n i → LabelAt P A n i → Prop :=
  Channels.edges (Channels.combine (Channels.mixed (steps P A n i j)))

theorem density (j : ℕ) : Thin (link P A n i j) (η i) := by
  apply Channels.low_ratio (NeZero.pos _) (lower i)
  apply Channels.joint
  intro u ψ
  have hf := ((A u.val.val).C.data (slot u.property.1)).fair ψ
  exact ⟨fun b => hf.bounded _,fun _ _ h => hf.early _ _ (pick_mono i j h)⟩

end Katznelson.Gears
end
