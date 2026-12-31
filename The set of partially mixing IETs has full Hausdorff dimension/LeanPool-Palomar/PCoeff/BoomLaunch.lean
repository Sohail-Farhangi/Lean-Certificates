module

public import PCoeff.BoomUnsigned
public import PCoeff.HelmThin

/-! # Uniform displacement and height parameters for a succession of comparisons -/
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


structure Launch (T : Shining π) (H : Block T.row T.L T.R 1) (x z f : Space k)
    (d R a K u : ℝ) : Prop where
  size : 4 ≤ k
  symmetry : Peak.Symmetric T
  solitary : Solitary T.row
  ready : Ready T a R u
  exit : x ∈ slice T.R
  win : Wins H u x z f
  check : Chill T (widthMap H x) z f d R u
  budget : R*(wallRate T*u) < 1
  margin : R*d ≤ T.eps
  time : 0 ≤ height T.row z ⬝ᵥ f
  cap : (height T.row z ⬝ᵥ f)*d ≤ R
  rate : 0 ≤ u
  wide : 5 ≤ K
  small : 2 ≤ a*K

namespace Launch
variable (hc : Launch T H x z f d R a K u)
include hc

theorem pay (hi : 1 ≤ R * (b*d)) : wallRate T*u < b*d :=
  lt_of_mul_lt_mul_left (hc.budget.trans_le hi) (zero_le_one.trans hc.check.large)

theorem ample (h : Walk T.row M q) (hi : 1 ≤ R * (height q (undo M z) i*d))
    (hl : K*d ≤ y i) :
    missed T.row (widthMap H x) f < height q (undo M z) i * (y i-3*d) :=
  (hc.check.payment.trans_lt (hc.pay hi)).trans_le (mul_le_mul_of_nonneg_left
    (by linarith only [hl,hc.check.pos,mul_le_mul_of_nonneg_right hc.wide hc.check.pos.le])
    (hc.check.entrance.ahead h i).le)

end Launch

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
