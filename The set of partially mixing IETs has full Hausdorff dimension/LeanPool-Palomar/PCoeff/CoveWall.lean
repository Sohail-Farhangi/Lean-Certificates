module

public import PCoeff.CoveInside
public import PCoeff.CoveFace

/-! # The short-wall test for a winning comparison at an arbitrary cut -/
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


theorem short_wall (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : Entrance T x z) (hz : z ∈ inlet T.row T.L)
    (hu : Gently T.toChanneled u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row l q) (hw : Widths l x y)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|) (hτ : 0 ≤ τ)
    (hb : Cove.Broad y s u τ i j) (he : |s| + volumeLoss T.row x f s ≤ τ * |s|) :
    ∃ W : List (Fin k), W ≠ [] ∧ W.length ≤ 2*k ∧ |spanLen W (undo l z)| ≤ τ := by
  have h₀ := inlet_inside (T:=T) hz
  have hn := (source_base T.cut T.standard hx.tall).2
  have hg := (Coil.funded hk T.standard hr T.standard hw.positive hx.ind hx.pos
    (abs_pos.mp hd) f).1
  obtain ⟨β,hβ⟩ : ∃ β, 0 ≤ ∑ m, direct β (undo l z) m := by
    rcases le_total 0 (∑ m, undo l z m) with h'|h'
    · exact ⟨false,h'⟩
    exact ⟨true,by simpa [direct] using h'⟩
  have hh := edge_face β h T.standard.1 hw h₀ (fun m ↦ (height_le (interior_subset h₀) m).trans_eq hn)
    hg hd hb he
  have hp := passages_of_face hk ht hr hx.wide hu hx.tall hf hx.ind h hw hβ
  rw [← hs] at hp
  obtain ⟨W,hW,hL,hm⟩ := Cove.short_sum (by omega) (face_valid β (h.valid T.standard.1))
    (face_solo β h hr) hp (fun m ↦ ((h.width_iff.mp hw).1 m).le)
    (face_inside β h T.standard.1 h₀) (by rw [face_height]; exact hx.ahead h)
    hβ hτ hb hh
  refine ⟨W,hW,hL,?_⟩
  cases β
  · exact hm
  change |spanLen W (-(undo l z))| ≤ τ at hm
  rwa [Cove.span_negative,abs_neg] at hm

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
