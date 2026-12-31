module

public import PCoeff.BendTogether

/-! # Area and traffic bound at any later cut -/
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


def Outcome (r : Rows (Fin k)) (v z : Space k) (a b c : ℝ) :=
  ∃ o w h, PairAt r v z a b h o w ∧ h*min a b ≤ c

theorem outcome (hk₀ : 4 ≤ k) (ht₀ : Peak.Symmetric T) (hr : Solitary T.row) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : d = |T.row.jump (widthMap H x) ⬝ᵥ f|)
    (hd : 0 < d) (hd' : d ≤ T.eps) (hk : k < N₀)
    (h₁ : Column T (widthMap H x) z d a u N₀ q M y i)
    (h₂ : Column T (widthMap H x) z d a u N₀ r (M++l) Y j)
    (h : Walk q l r) (hw : Widths l y Y) (hi : i ∉ itinerary l j)
    (h' : Walk r N r₁) (hw' : Widths N Y v) (hu : 0 ≤ u) :
    Outcome r₁ v (undo ((M++l)++N) z)
      (y i*height q (undo M z) i) (Y j*height r (undo (M++l) z) j) (limit N₀*u*d) := by
  have h₀ := divide hk₀ ht₀ hr he hf hs hd hd' hk h₁ h₂ h hw hi h' hw'
  have hv : ∀ m, 0 < height r (undo l (undo M z)) m := by
    rw [← undo_append h₁.path h]
    exact he.ahead h₂.path
  obtain ⟨o,w,_,_,hp⟩ := pair (h₁.path.valid T.standard.1) h hw (he.ahead h₁.path) hv h' hw' h₀
  rw [← undo_append h₁.path (h.append h'),← List.append_assoc,← undo_append h₁.path h] at hp
  have ha := (T.toChanneled.bounds he.wide he.tall).2.2
  refine ⟨o,w,_,hp,joint ⟨T.small.le.trans ha.1,ha.2⟩ hu ?_ ?_ h₁.gap h₂.gap⟩
  · exact mul_pos ((h₁.path.width_iff.mp h₁.widths).1 _) (he.ahead h₁.path _)
  exact mul_pos ((h.width_iff.mp hw).1 _) (he.ahead h₂.path _)

end Bend

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
