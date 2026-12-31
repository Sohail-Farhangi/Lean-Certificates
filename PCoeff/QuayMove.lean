module

public import PCoeff.QuayOnce
public import PCoeff.QuayPush

/-! # A single win can be taken in the original coordinates -/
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


theorem one_move (hwf : Wharf (face β p) i j A B C D₁) (hx : ∀ m, 0 < x m)
    (hz : z ∈ cone p) (hh : d + x j ≤ x i) (hd : 0 < d) :
    ∃ J r y, Walk p J r ∧ Widths J x y ∧
      Push (face β p) (face β r) i j x (direct β z) y (direct β (undo J z)) d := by
  obtain ⟨q,y,hs,hw,hi,he⟩ := once hwf hx hh hd
  let e : Arrow (Fin k) := ⟨.top,i,j⟩
  have hl : Walk (face β p) [e] q := .cons hs (.nil _)
  have inv (r : Rows (Fin k)) : face β (face β r) = r := by cases β <;> rfl
  have ht := face_walk β hl
  rw [inv] at ht
  refine ⟨_,_,_,ht,trace_widths β hl hw,?_⟩
  rw [inv]
  refine push hwf.valid hs hi he (face_cone β hz) ?_
  have hy := congrArg (direct β) (cancel ht z)
  rw [trace_matrix,← direct_mul,trace_matrix,product,List.map_singleton,List.prod_singleton] at hy
  exact hy

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
