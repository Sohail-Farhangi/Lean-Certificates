module

public import PCoeff.ReefCapture

/-! # Forbidden pairs at all intermediate cuts -/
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


def Hot (q : Rows (Fin k)) (y v : Space k) (i j : Fin k) (d R : ℝ) :=
  Terminal q.top i ∧ Terminal q.bottom j ∧ i ≠ j ∧ d ≤ y i ∧ d ≤ y j ∧
  ((1 ≤ R * (height q v i * d) ∧ (d + y j ≤ y i ∨ 1 ≤ R * (height q v j * d))) ∨
   (1 ≤ R * (height q v j * d) ∧ d + y i ≤ y j))
theorem hot_capture (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : Entrance T x z) (hz : z ∈ inlet T.row T.L)
    (hu : Gently T.toChanneled u) (hu' : u ∈ Ioc (0:ℝ) 1)
    (hf : Above T.row x z f (1-u)) (D : Port T.row T.L T.R q)
    (hD : x ∈ raw (marked T.L T.R D.gap.val)) (hw : Widths D.start x y)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|) (hR : 0 ≤ R)
    (hb : 2*R*wallRate T*u < 1)
    (ht' : WindowCost q y (undo D.start z) |s| t R (wallRate T*u))
    (ho : Hot q y (undo D.start z) i j |s| R) : (x,z) ∈ cover T R u := by
  obtain ⟨hi,hj,hij,hl,hg,ho⟩ := ho
  obtain ⟨A,B,C,D₁,hh⟩ := wharf_of_ends (D.left.valid T.standard.1) hi hj hij
  rcases ho with ⟨h₁,h₂|h₂⟩|⟨h₁,h₂⟩
  · exact step_capture (β:=false) hk ht hr hx hz hu hu' hf D hD hw hs hd hR hb ht'
      (i:=i) (j:=j) (A:=A) (B:=B) (C:=C) (D₁:=D₁) ⟨hh,h₁,hg,h₂⟩
  · exact pair_capture hk ht hr hx hz hu hu' hf D hD hw hs hd hR hb ht'
      (i:=i) (j:=j) ⟨hij,hi,hj,hl,hg,h₁,h₂⟩
  exact step_capture (β:=true) hk ht hr hx hz hu hu' hf D hD hw hs hd hR hb ht'
    (i:=j) (j:=i) (A:=C) (B:=D₁) (C:=A) (D₁:=B) ⟨hh.reverse,by rwa [face_height],hl,h₂⟩

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
