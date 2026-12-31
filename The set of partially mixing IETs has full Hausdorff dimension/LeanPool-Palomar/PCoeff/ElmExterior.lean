module

public import PCoeff.ElmDuo

/-! # Exterior area at an isolated change of winner -/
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

theorem Duo.exterior (D : Duo q y (undo M z) i j d R)
    (hc : Survey T H x z f d R u) (hd : d ≤ T.eps) (ht : Peak.Symmetric T)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hr : R*(Riding.Fennel.rate b*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : i ≠ m) (hj : j ≠ m) (hm : 16*d ≤ y m) :
    y m*height q (undo M z) m < 32*u := by
  have hh := hc.needs h hw D.tall (by linarith only [D.fits,D.gap,hc.pos])
  have hu := Poplar.more hc.exit h hw hh.1 hb
  have h₀ : Riding.Fennel.rate b*u < d*height q (undo M z) j := by
    rw [mul_comm d]
    exact lt_of_mul_lt_mul_left (hr.trans_le D.tall) hc.large
  exact Alder.bound hc.size ht hc.solitary hc.entrance hc.rate hc.win hc.shift hc.pos hd h hw
    hu (at_end D.ends) D.gap D.fits D.close D.ne hj hi h₀ hm

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
