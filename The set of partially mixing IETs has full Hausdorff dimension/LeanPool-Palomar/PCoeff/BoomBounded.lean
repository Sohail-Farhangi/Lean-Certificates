module

public import PCoeff.BoomTurn

/-! # At bounded total width, a broad tall column forces an exceptional visit -/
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


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

namespace Launch
variable (hc : Launch T H x z f d R a K u)
include hc


theorem bounded (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : 1 ≤ R * (height q (undo M z) i*d)) (hl : (K+3*N₀)*d ≤ y i)
    (hm : ∀ m, y m ≤ R*d) (hs : ∑ m, y m ≤ N₀*(K*d)) :
    (widthMap H x,z) ∈ rare T (floorAt R) (fare R) u := by
  induction N₀ generalizing M q y i with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hs
    exact ((h.width_iff.mp hw).1 i).not_ge
      ((Finset.single_le_sum (f:=y) (s:=Finset.univ)
        (fun m _ ↦ ((h.width_iff.mp hw).1 m).le) (Finset.mem_univ i)).trans hs) |>.elim
  | succ n ih =>
    rw [Nat.cast_succ] at hl hs
    have hd := hc.check.pos
    have h₀ : (K+3*n)*d ≤ y i-3*d := by linarith only [hl]
    have h₁ : K*d ≤ y i-3*d := (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hd.le).trans h₀
    rcases hc.turn h hw hi (h₁.trans (sub_le_self _ (by positivity))) hm with hu|
      ⟨r,N,Y,j,h',hw',hY,hs',hl',hh⟩
    · exact hu
    exact ih h' hw' (hi.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hh hd.le) (zero_le_one.trans hc.check.large)))
      (h₀.trans hl') (fun m ↦ (hY m).trans (hm m)) (by linarith only [hs,hs',h₁])

end Launch

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
