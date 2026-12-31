module

public import PCoeff.DeckClip

/-! # A single budget for every group above a row level -/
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

theorem cumulative (hk : 4 ≤ k) (hr : Solitary T.row) (hx : Entrance T x z)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row l q) (hw : Widths l x y)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|)
    (ha : 0 ≤ a) (hS : ∀ m ∈ S, a ≤ wing σ q (undo l z) m) :
    a*(sumClip S y |s| - |s|) ≤ wallRate T*u := by
  have hz := source_base T.cut T.standard hx.tall
  have hg : RankBand.rim T.row x f s ≤ |s| := (Coil.funded hk T.standard hr T.standard hw.positive hx.ind hx.pos
    (abs_pos.mp hd) f).1
  have he := (le_add_of_nonneg_left hd.le).trans (rate_bound hx hu hf hs)
  have hc := undo_cone h T.standard.1 hz.1
  have hh := Tide.clip_rows h T.standard.1 hw (z:=undo l z) (by rw [cancel h]; exact hz.1)
    (by rw [cancel h]; exact fun m ↦ (height_le hz.1 m).trans_eq hz.2) zero_lt_one ha f s
  have hv := bill (h.width_iff.mp hw).1 (wing_nn hc σ) hd.le ha hS
  have hg' := mul_le_mul_of_nonneg_left hg ha
  simp only [one_mul] at hh
  unfold wing at hv
  split at hv
  · linarith only [hv,hh.2,hg',he]
  linarith only [hv,hh.1,hg',he]

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
