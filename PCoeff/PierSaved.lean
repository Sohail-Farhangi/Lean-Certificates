module

public import PCoeff.PierBill

/-! # Retaining a quarter of the marked width at lower rank -/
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
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom


def Saved (q : Rows (Fin k)) (y v : Space k) (i : Fin k) (d R : ℝ) :=
  ∃ r l Y j, Walk q l r ∧ Widths l y Y ∧ l ≠ [] ∧
    level r Y (height r (undo l v)) j d R < level q y (height q v) i d R ∧
    y i ≤ 4*Y j ∧ lit (height r (undo l v)) j d R

theorem Saved.goes (hc : Saved q y v i d R) (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hb : bill q y (height q v) i d R K ≤ y i) : Goes q y v i d R K := by
  obtain ⟨r,l,Y,j,h,hw,hn,hl,ht,hj⟩ := hc
  exact ⟨r,l,Y,j,h,hw,hn,quarter hd hK hl hb ht,hj⟩

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
