module

public import PCoeff.MapleScreen

/-! # Restrictions to the remainder after cutting off any initial segment -/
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
namespace Maple
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

open Willow Wren

theorem Screen.after (S₀ : Screen σ D t A₀ p (M++l) x z)
    (h : Walk p M q) (hw : Widths M x y) :
    Screen σ D t A₀ q l y (undo M z) := by
  constructor
  · intro r N Y hp hN hY
    have hp' : M++N <+: M++l := by
      obtain ⟨J,rfl⟩ := hp
      exact ⟨J,List.append_assoc ..⟩
    have hh := S₀.flag hp' (h.append hN) (Cliff.widen h hw hN hY)
    rwa [undo_append h hN] at hh
  intro r N Y p₁ e J X hp hN hY hJ hX hs he m hm
  have hp' : M++N++(e::J) <+: M++l := by
    obtain ⟨L,rfl⟩ := hp
    exact ⟨L,by simp only [List.append_assoc]⟩
  have hh := S₀.cost hp' (h.append hN) (Cliff.widen h hw hN hY) hJ hX hs he m hm
  rwa [undo_append h hN,List.append_assoc,undo_append h (hN.append hJ)] at hh

end Maple

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
