module

public import PCoeff.MoorRoller
public import PCoeff.MoorLetter

/-! # A single short relation in both remainder cases -/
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


theorem Facing.short (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : Entrance T x z) (hz : z ∈ inlet T.row T.L)
    (hu : Gently T.toChanneled u) (hu' : 0 < u) (hf : Above T.row x z f (1-u))
    (hw : Widths l x y) (h : Walk T.row l q)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|)
    (hh : Facing q y (undo l z) i j |s| R u) :
    ∃ W : List (Fin k), W ≠ [] ∧ W.length ≤ 2*k ∧
      |spanLen W (undo l z)| * |s| ≤ max (roller k R) (wallRate T)*u := by
  rcases le_or_gt (2*Cove.rest y i j) |s| with he|he
  · obtain ⟨W,hn,hl,hm⟩ := two_broad hk ht hr hx hz hu hu' hf h hw hs hd hh.different
      hh.left hh.right he
    exact ⟨W,hn,hl,hm.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hu'.le)⟩
  obtain ⟨m,hm,hw'⟩ := large_letter hh.different hd he
  have hc := undo_cone h T.standard.1 (source_base T.cut T.standard hx.tall).1
  have hl := hh.letter (h.valid T.standard.1) hc hd hm hw'
  refine ⟨[m],by simp,by simp; omega,?_⟩
  have hh' : 2*k*R ≤ roller k R := (le_max_right ..).trans (le_max_right ..)
  simpa [spanLen] using hl.trans
    (mul_le_mul_of_nonneg_right (hh'.trans (le_max_left _ (wallRate T))) hu'.le)

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
