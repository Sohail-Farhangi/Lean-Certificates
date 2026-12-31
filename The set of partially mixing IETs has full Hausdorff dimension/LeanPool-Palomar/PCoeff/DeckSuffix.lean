module

public import PCoeff.DeckRun
public import PCoeff.DeckContinued

/-! # A common bound for any affordable final segment -/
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


theorem suffix (hk : 4 ≤ k) (hr : Solitary T.row) (hx : Entrance T x z)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row l q) (hw : Widths l x y)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|)
    (ht : q = orient σ (A++[i]) (B++i::(C++W))) (hl : spanLen W y < y i) :
    height q (undo l z) i * (sumClip W.toFinset y |s| - |s|) ≤ wallRate T*u := by
  obtain ⟨hi,r,hw'⟩ := sweep (h.valid T.standard.1) ht
  obtain ⟨X,hX,hx'⟩ := sweep_fit hw' (h.width_iff.mp hw).1 hi hl
  rw [sub_width (S:=W.toFinset) (X:=X) (fun m hm ↦ hx' m (List.mem_toFinset.mp hm))]
  refine continued (σ:=σ) hk hr hx hu hf h hw hs hd hw' hX (hx.ahead h i).le ?_
  intro m hm
  exact ⟨i,List.mem_map.mpr ⟨m,List.mem_reverse.mpr (List.mem_toFinset.mp hm),rfl⟩,le_rfl⟩

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
