module

public import PCoeff.SeaRoom
public import PCoeff.TwinScore
public import PCoeff.TwinRoom
public import PCoeff.FlowBarrier

/-! # The passage restriction at either orientation of any cut -/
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


open Riding.Sea

theorem undo_direct (h : Walk p l q) (β : Bool) (z : Fin k → ℝ) :
    undo (trace β l) (direct β z) = direct β (undo l z) := by
  have he := cancel' (face_walk β h) (direct β (undo l z))
  rwa [direct_mul,cancel h] at he

theorem passages_of_face (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : x ∈ slice T.R) (hu : Channeled.Spot.Gently T.toChanneled u)
    (hz : z ∈ source T.row T.L) (hw : Above T.row x z f (1-u)) (hi : Independent x)
    (h : Walk T.row l q) (hy : Widths l x y)
    (hb : 0 ≤ ∑ i, direct β (undo l z) i) :
    Uniform (face β q) y (direct β (undo l z)) (T.row.jump x ⬝ᵥ f) u := by
  obtain ⟨g,m,hR⟩ := sym_room hk ht hr hx hz β
  have ha := (T.toChanneled.bounds hx hz).2.2
  have hs := Return.drift T.cut T.standard T.bent T.swept hu.1 hx hz hw
  let s := T.row.jump x ⬝ᵥ f
  let b := if β then -s else s
  have he : |b| = |s| := by unfold b; split <;> simp
  have ht' : Edge.value (face β T.row) x (direct β z) f b = Edge.value T.row x z f s := by
    cases β
    · rfl
    exact Mirror.cost T.standard.1 hy.positive z f s
  have hh := room (f:=f) (s:=b) (u:=u) hR
    (by rw [face_height]; exact T.small.trans_le ha.1)
    (by rw [face_height]; exact ha.2) (he.trans_le (hs.trans hu.2.2.2.1.le))
    (by rw [face_height,ht']; exact hw.2) (face_walk β h) (trace_widths β h hy)
    (by rw [undo_direct h]; exact hb) (widths_independent h hy hi)
  rw [undo_direct h] at hh
  intro i j U
  simpa only [he] using hh i j U

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
