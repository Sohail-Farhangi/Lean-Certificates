module

public import PCoeff.ElmExterior

/-! # Except for very thin labels every exterior column has small area -/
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
namespace Elm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}


def Dust (y v : Space k) (d a : ℝ) := ∀ m, y m < d → y m*v m ≤ a

def Outside (y v : Space k) (i j : Fin k) (a : ℝ) :=
  ∀ m, i ≠ m → j ≠ m → y m*v m ≤ a

theorem Duo.outside (D : Duo q y (undo M z) i j d R)
    (hc : Survey T H x z f d R u) (hd : d ≤ T.eps) (ht : Peak.Symmetric T)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hr : R*(Riding.Fennel.rate b*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (ha : 32*u ≤ a) (ha' : 16 ≤ R*a) (hs : Dust y (height q (undo M z)) d a) :
    Outside y (height q (undo M z)) i j a := by
  intro m hi hj
  rcases lt_or_ge (y m) d with hh|hh
  · exact hs m hh
  rcases le_or_gt (16*d) (y m) with hm|hm
  · exact (D.exterior hc hd ht hb hr h hw hi hj hm).le.trans ha
  have he := hc.third hc.budget h hw D.tall D.other D.ne hj.symm hi.symm
    (by linarith only [D.gap,D.fits,hc.pos]) (by linarith only [D.broad,hc.pos]) hh
  have hv := hc.entrance.ahead h m
  by_contra! hn
  apply he
  unfold Pier.lit
  linarith only [ha',mul_le_mul_of_nonneg_left hn.le hc.large,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm.le hv.le) hc.large]

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
