module

public import PCoeff.DeckRecord
public import PCoeff.DeckCumulative

/-! # Transferring the common cost along an auxiliary path -/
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


theorem continued (hk : 4 ≤ k) (hr : Solitary T.row) (hx : Entrance T x z)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row l q) (hw : Widths l x y)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|)
    (h' : Walk q J r) (hw' : Widths J y Y)
    (ha : 0 ≤ a) (hS : ∀ m ∈ S, ∃ w, (⟨σ,w,m⟩ : Arrow (Fin k)) ∈ J ∧
      a ≤ height q (undo l z) w) :
    a*(sumClip S Y |s| - |s|) ≤ wallRate T*u := by
  have hh : Widths (l++J) x Y := by
    apply (h.append h').width_iff.mpr
    rw [product_append,← mulVec_mulVec,← (h'.width_iff.mp hw').2]
    exact ⟨(h'.width_iff.mp hw').1,(h.width_iff.mp hw).2⟩
  refine cumulative (σ:=σ) hk hr hx hu hf (h.append h') hh hs hd ha ?_
  intro m hm
  obtain ⟨w,he,hv⟩ := hS m hm
  have hc := undo_cone h T.standard.1 (source_base T.cut T.standard hx.tall).1
  rw [undo_append h h']
  have ht := (record h' (h.valid T.standard.1) (z:=undo J (undo l z)) (by rwa [cancel h'])).2 _ he
  rw [cancel h'] at ht
  exact hv.trans ht

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
