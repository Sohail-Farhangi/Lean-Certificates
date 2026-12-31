module

public import PCoeff.ShaleCheaper
public import PCoeff.ShaleSteer

/-! # Coldness at any useful low cut of a comparison -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Cliff
variable {E₀ : ℝ}


theorem no_hot (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z) (hf : Short H f)
    (hd : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (h : Walk T.row l q)
    (hw : Widths l (widthMap H x) y)
    (hi : missed T.row (widthMap H x) f < height q (undo l z) i * (y i-d))
    (hc : Cold T (widthMap H x) z f R u)
    (hh : WindowCost q y (undo l z) d t R (wallRate T*u)) :
    ∀ m n, ¬ Hot q y (undo l z) m n d R := by
  subst d
  have hz := source_base T.cut T.standard he.tall
  have ht := Flint.time h T.standard.1 hw (slice_normal T.cut he.wide)
    (fun j ↦ (height_le hz.1 j).trans_eq hz.2) (he.ahead h) le_rfl hi
  obtain ⟨D,rfl,hD⟩ := inside hx he.tall hf h hw ht
  exact hc q D hD y hw t hh

theorem widen (h : Walk p l q) (hw : Widths l x y) (h' : Walk q J r) (hw' : Widths J y Y) :
    Widths (l++J) x Y := by
  apply (h.append h').width_iff.mpr
  rw [product_append,← mulVec_mulVec,← (h'.width_iff.mp hw').2]
  exact ⟨(h'.width_iff.mp hw').1,(h.width_iff.mp hw).2⟩

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
