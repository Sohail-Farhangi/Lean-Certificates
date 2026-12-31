module

public import PCoeff.DeckSign
public import PCoeff.FlintPair
public import PCoeff.FlintChange

/-! # Unsigned pivots control every continuation preserving the test pole -/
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

namespace Deck
open RankBand Tide

open Harbor Flint
variable {n₀ : ℕ} {F₁ : ℝ}


theorem preserved (hx : Entrance T x z) (h : Walk T.row l q) (hw : Widths l x y)
    (hp : Terminal q.top i ∨ Terminal q.bottom i)
    (hn : ¬ Signed q (undo l f)) (ht : 0 ≤ height T.row z ⬝ᵥ f)
    (h' : Walk q J r) (hw' : Widths J y Y)
    (he : pole (l++J) i = pole l i)
    (hi : missed T.row x f < height r (undo (l++J) z) i * (Y i - |T.row.jump x ⬝ᵥ f|))
    (m : Fin k) : (height r (undo (l++J) z) m - height T.row z ⬝ᵥ f) * Y m ≤ missed T.row x f := by
  have hh : Widths (l++J) x Y := by
    apply (h.append h').width_iff.mpr
    rw [product_append,← mulVec_mulVec,← (h'.width_iff.mp hw').2]
    exact ⟨(h'.width_iff.mp hw').1,(h.width_iff.mp hw).2⟩
  have hz := source_base T.cut T.standard hx.tall
  have hz' (m) := (fee_pos T.cut).trans_le (source_floor T.cut T.standard hx.tall m)
  by_contra! hm
  have hb := paired (h.append h') T.standard.1 hh (slice_normal T.cut hx.wide) hz'
    (fun j ↦ (height_le hz.1 j).trans_eq hz.2) (hx.ahead (h.append h') i).le ht hi hm
  exact hn (power_sign (h.valid T.standard.1) hp
    (Flint.change (h.append h') T.standard.1 h he hb))

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
