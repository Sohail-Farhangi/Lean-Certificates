module

public import PCoeff.BoomExhaust

/-! # The broad-column exclusion at any affordable critical scale -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

namespace Launch
variable (hc : Launch T H x z f d R a K u)
include hc


variable {D : Port T.row T.L T.R q}

theorem ridge (h : RidgeAt T (widthMap H x) z f q D y e δ b)
    (hδ : (K+3*(2*(k:ℝ)+1))*d ≤ δ) (hδ' : 2*δ ≤ R*d)
    (hb : 0 ≤ b) (hb' : (k:ℝ)*(2*b) ≤ R*(wallRate T*u))
    (hi : 1 ≤ R * (height q (undo D.start z) e.winner*d)) :
    (widthMap H x,z) ∈ rare T (floorAt R) (fare R) u := by
  have hv := hc.check.entrance.ahead D.left
  have hy := sub_pos.mp (pos_of_mul_pos_right (hb.trans_lt h.critical.openAt)
    (hv _).le)
  exact hc.wide_tall D.left h.widths hi (hδ.trans hy.le)
    ((stock_upper hv hδ' (by positivity) h.critical.bound).trans hb')

end Launch

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
