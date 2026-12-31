module

public import PCoeff.YewGain

/-! # A decrease of level carried by a descendant -/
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
namespace Yew
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

open Elm

theorem split (h : Walk q l r) (hw : Widths l y Y) (hq : q.Valid)
    (hv : v ∈ cone q) (hd : 0 ≤ d) (hR : 0 ≤ R) (hn : l ≠ []) (hj' : i ∈ itinerary l j)
    (hi : Pier.lit (height r (undo l v)) i d R)
    (hj : Pier.lit (height r (undo l v)) j d R) (hy : y i ≤ 2*(Y i+Y j))
    (hs : Stable y Y (height q v) (height r (undo l v)) d R →
      ¬ nearby q y (height q v) d R ∧ nearby r Y (height r (undo l v)) d R) :
    Gain q y v i d R := by
  have hh := height_mono h hq hv
  have hc := dwindles hw hd hR hh
  have hl (m) : level r Y (height r (undo l v)) m d R < level q y (height q v) i d R := by
    rcases hc.eq_or_lt with he|he
    · obtain ⟨ha,hb⟩ := hs (keep hw hd hR hh he.ge)
      exact contact hc ha hb
    exact lower_level he
  rcases le_total (Y j) (Y i) with ht|ht
  · exact ⟨r,l,Y,i,h,hw,hn,hl i,by linarith only [ht,hy],hi,Bend.self ..⟩
  exact ⟨r,l,Y,j,h,hw,hn,hl j,by linarith only [ht,hy],hj,hj'⟩

theorem released (h : Walk q l r) (hw : Widths l y Y) (hq : q.Valid)
    (hv : v ∈ cone q) (hd : 0 ≤ d) (hR : 0 ≤ R) (hn : l ≠ []) (hj' : i ∈ itinerary l j)
    (hi : Pier.lit (height r (undo l v)) i d R)
    (hj : Pier.lit (height r (undo l v)) j d R) (hy : y i ≤ 2*(Y i+Y j))
    (hs : ¬ Stable y Y (height q v) (height r (undo l v)) d R) :
    Gain q y v i d R :=
  Yew.split h hw hq hv hd hR hn hj' hi hj hy fun h' ↦ (hs h').elim

end Yew

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
