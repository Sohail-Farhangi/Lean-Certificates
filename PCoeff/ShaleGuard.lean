module

public import PCoeff.ShaleChill

/-! # Passing the exclusion test across any affordable sequence of thin wins -/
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


theorem Chill.guard (hc : Chill T x z f d R u) (h : Walk T.row l q) (hw : Widths l x y)
    (hp : Terminal q.top i ∨ Terminal q.bottom i) (hn : ¬ Signed q (undo l f))
    (h' : Walk q (arrows σ i W.reverse) r) (hw' : Widths (arrows σ i W.reverse) y Y)
    (hi : i ∉ W) (hy : Y i ≤ y i) (hY : ∀ m, m ≠ i → Y m = y m)
    (hW : ∀ m ∈ W, y m ≤ R*d)
    (hh : WindowCost q y (undo l z) d (height T.row z ⬝ᵥ f) R (wallRate T*u))
    (hu : missed T.row x f < height q (undo l z) i * (Y i-d)) :
    ∀ m n, ¬ Hot r Y (undo (l++arrows σ i W.reverse) z) m n d R := by
  rw [← stable T.standard.1 h hi hi h' z] at hu
  apply hc.reject (h.append h') (widen h hw h' hw') hu
  refine ⟨hh.time,hh.cap,fun m ↦ ?_,cheaper hc.entrance h h' hi hy hY hW
    (zero_le_one.trans hc.large) (measureReal_nonneg.trans hc.payment) hh⟩
  rw [hc.shift] at hu
  exact (Deck.preserved hc.entrance h hw hp hn hh.time h' hw' (still hi hi) hu m).trans hc.payment

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
