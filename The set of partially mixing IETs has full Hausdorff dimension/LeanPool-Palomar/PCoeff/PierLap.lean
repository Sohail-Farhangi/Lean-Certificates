module

public import PCoeff.PierFunds
public import PCoeff.PierExtract

/-! # A terminal with room for one full lap is exceptional -/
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


structure Cruise (T : Shining π) (H : Block T.row T.L T.R 1) (x z f : Space k)
    (d R R' a K u : ℝ) : Prop where
  main : Launch T H x z f d R' a K u
  large : 1 ≤ R
  time : (height T.row z ⬝ᵥ f)*d ≤ R
  bigger : R ≤ R'
  room : (k:ℝ)*fare R ≤ R'

namespace Cruise
variable (c₀ : Cruise T H x z f d R R' a K u)
include c₀

theorem lap (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (ht : Terminal q.top i ∨ Terminal q.bottom i)
    (hi : 1 ≤ R * (height q (undo M z) i*d))
    (hl : (K+3*(2*(k:ℝ)+1))*d ≤ y i) (hg : |q.jump y i| + d ≤ y i) :
    (widthMap H x,z) ∈ rare T (floorAt R') (fare R') u := by
  have hc := c₀.main
  have he := hc.check.entrance
  have hd := hc.check.pos
  have hz := he.ahead h i
  have hr := mul_le_mul_of_nonneg_right c₀.bigger hd.le
  have h₁ := hi.trans (mul_le_mul_of_nonneg_right c₀.bigger (mul_nonneg hz.le hd.le))
  have h₂ : K*d ≤ y i := (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hd.le).trans hl
  have h₃ := after_tower T.cut T.standard h he.tall i he.wide hw
  have h₄ : y i ≤ R'*d := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [h₃,h₁]
  obtain ⟨hw',hg',hR⟩ := Pier.extract hc.solitary hc.exit he hc.rate hc.win h hw hc.check.shift
    hd (hr.trans hc.margin) hc.time c₀.time c₀.large hi (hc.ample h h₁ h₂) hg
  apply hc.wide_tall h hw h₁ hl
  refine (funds hc.solitary he h hw ht hg' h₄ (hR.trans hr)
    (mul_nonneg (fare_pos _).le hc.rate) hw'.2).trans ?_
  have hb := measureReal_nonneg.trans hc.check.payment
  linarith only [mul_le_mul_of_nonneg_right c₀.room hb]

end Cruise

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
