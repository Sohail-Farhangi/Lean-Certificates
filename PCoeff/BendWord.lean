module

public import PCoeff.BowerBarrier
public import PCoeff.MirrorWalk

/-! # Reverse the words read along a reflected Rauzy path -/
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

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Bend
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}


theorem letter (e : Arrow (Fin k)) (i : Fin k) :
    (Mirror.change e).word i = (e.word i).reverse := by
  have ha : List.range 1 = [0] := rfl
  have hb : List.range 2 = [0,1] := rfl
  obtain ⟨σ,j,w⟩ := e
  cases σ <;> by_cases hi : i = w <;>
    simp [Arrow.word,Arrow.height,Arrow.label,Arrow.entry,Arrow.exit,Mirror.change,
      Mirror.side,hi,ha,hb]

theorem expand {f g : Fin k → List (Fin k)} (hg : ∀ i, g i = (f i).reverse) (U : List (Fin k)) :
    U.reverse.flatMap g = (U.flatMap f).reverse := by
  induction U with
  | nil => rfl
  | cons i U ih =>
    rw [List.reverse_cons,List.flatMap_append,ih,List.flatMap_cons,List.flatMap_cons,List.reverse_append]
    simp [hg]

theorem word (M : List (Arrow (Fin k))) (i : Fin k) :
    itinerary (M.map Mirror.change) i = (itinerary M i).reverse := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    rw [List.map_cons,PMix.Rauzy.itinerary,PMix.Rauzy.itinerary,ih]
    exact expand (letter _) _

theorem unfold_word (M : List (Arrow (Fin k))) (U : List (Fin k)) :
    unfoldPath (M.map Mirror.change) U.reverse = (unfoldPath M U).reverse :=
  expand (word _) _

end Bend

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
