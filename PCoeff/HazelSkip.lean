module

public import PCoeff.HazelTrim

/-! # Any earlier sweep over only short opponents omits the target -/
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
namespace Hazel
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

open Traverse.Bank.Trove

theorem Clean.omitted (hc : Clean (M++l) i) (hn : l ≠ [])
    (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y) (he : Ends p w j)
    (hd : D < y i) (hg : |p.jump x w| = Bank.tails D p x) :
    w ∉ PMix.Rauzy.itinerary l i := by
  by_cases hh : w = i
  · subst w
    exact (hc.stop hn (Bank.Trove.tied hp he hg h hw hd)).elim
  exact Bank.Trove.avoid hp he hg h hw hh hd

theorem Clean.skips (hc : Clean (M++l) i) (hn : l ≠ [])
    (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y) (he : Ends p w j)
    (hd : D < y i) (hf : Bank.facing p w W) (ht : Bank.thin D x W) :
    w ∉ PMix.Rauzy.itinerary l i := by
  intro hh
  have hx := hw.positive
  have hw' := hd.trans_le (Bank.Trove.fits h hw hh)
  have hg : |p.jump x w| = Bank.tails D p x := by
    rw [hf.distance hp hx,hf.tails_eq hw']
    exact (Bank.tail_below hx _ _).2.mpr ht
  exact hc.omitted hn h hp hw he hd hg hh

end Hazel

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
