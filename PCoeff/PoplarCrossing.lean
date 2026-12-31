module

public import PCoeff.PoplarBarred

/-! # Combining two breaches on the same losing label -/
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
namespace Poplar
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

open Riding.Alto

open Birch

open Beech Riding.Ria


def Crossing (D D' t : ℝ) (p : Rows (Fin k)) (l : List (Arrow (Fin k)))
    (x z : Space k) (i : Fin k) :=
  ∃ q v y j, v <+: l ∧ Walk p v q ∧ Widths v x y ∧ Guard D t p v x z ∧
    Ends q i j ∧ i ≠ j ∧ D' < y i ∧ y i < y j ∧
    t < height q (undo v z) i + height q (undo v z) j

theorem crossing (h : Breach D t p l x z) : ∃ i, Crossing D D t p l x z i := by
  obtain ⟨q,v,y,e,hv,hw,hy,hg,h₀,h₁,h₂,h₃⟩ := h
  refine ⟨e.loser,q,v,y,e.winner,(List.prefix_append ..).trans hv,hw,hy,hg,h₀.swap,
    ?_,h₁,h₂,h₃⟩
  exact fun hh ↦ h₂.ne (congrArg y hh)

theorem combine (h : Crossing D D t p l x z i) (h' : Crossing b b t p l x z i) :
    Crossing D b t p l x z i := by
  obtain ⟨q,M,y,j,hM,hq,hy,hg,he,hn,h₁,h₂,h₃⟩ := h
  obtain ⟨r,N,Y,o,hN,hr,hY,hg',he',hn',h₁',h₂',h₃'⟩ := h'
  rcases le_total M.length N.length with hl|hl
  · obtain ⟨v,rfl,hv⟩ := hq.rest hr hy hY hl
    have ha := Edge.width_mono (Cape.later hq hy hv hY) i
    exact ⟨q,M,y,j,hM,hq,hy,hg,he,hn,h₁'.trans_le ha,h₂,h₃⟩
  obtain ⟨v,rfl,hv⟩ := hr.rest hq hY hy hl
  exact ⟨r,N,Y,o,hN,hr,hY,fun _ _ _ hu hw hw' ↦
    hg (hu.trans (List.prefix_append ..)) hw hw',he',hn',h₁',h₂',h₃'⟩

end Poplar

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
