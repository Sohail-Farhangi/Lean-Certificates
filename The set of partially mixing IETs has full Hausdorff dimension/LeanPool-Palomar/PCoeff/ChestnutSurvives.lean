module

public import PCoeff.ChestnutObstruction

/-! # Retaining a wide descendant at any fixed scale -/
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
namespace Chestnut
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

open Yew
variable {B₀ : ℝ} {p₁ : Rows (Fin k)} {v₁ : Space k}


open Rowan

theorem survives (hc : Survey T H x z f d R u)
    (hd : d ≤ T.eps) (ht : Peak.Symmetric T)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hr : R*(Riding.Fennel.rate b*u) < 1) (h₀ : 16*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : Walk q l r) (hY : Widths l y Y) (hp : M++l <+: spell H)
    (ho : Chestnut.cost k b L*d ≤ Y o) (ha : k*(32*u) < Y o*height r (undo (M++l) z) o)
    (ha' : Chestnut.cost k b L*u ≤ Y o*height r (undo (M++l) z) o)
    (hi : Pier.lit (height q (undo M z)) i d R) (hy : Chestnut.cost k b L*d ≤ y i) :
    ∃ j, i ∈ itinerary l j ∧ L*d ≤ Y j ∧
      height q (undo M z) i ≤ height r (undo (M++l) z) j := by
  let φ := Chestnut.bill k b L
  have hs := Rowan.ladder φ
  have ht₀ : Active q y (undo M z) i d R (Rowan.steps φ) :=
    ⟨hi,(mul_le_mul_of_nonneg_right (hs.mono (ceiling ..)) hc.pos.le).trans hy⟩
  by_contra! hh
  have he : Beyond r Y (undo (M++l) z) o l i d R L := by
    have hh' (j) (h₁ : i ∈ itinerary l j) (h₂ : L*d ≤ Y j) : False := by
      have h₃ := Rowan.rise hl (h.valid T.standard.1) (hc.entrance.ahead h) h₁
      rw [← undo_append h hl] at h₃
      exact (hh j h₁ h₂).not_ge h₃
    exact ⟨fun h₁ ↦ hh' o h₁ ((mul_le_mul_of_nonneg_right (Chestnut.floor k b L _) hc.pos.le).trans ho),
      fun j h₁ h₂ _ ↦ hh' j h₁ h₂⟩
  obtain ⟨p,N,X,j,J,P,hJ,hJ',hX,hE⟩ :=
    Rowan.tip hc hs (Chestnut.floor k b L 0) h hw hl hY he ht₀ le_rfl
  rw [← hJ] at ha ha' hp
  exact Chestnut.obstruction P hJ' hX hE hp hd ht hb hr h₀ ho ha ha'

end Chestnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
