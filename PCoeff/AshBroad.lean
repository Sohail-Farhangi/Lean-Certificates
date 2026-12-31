module

public import PCoeff.AshMore

/-! # Time-independent selection of a broad terminal sweep -/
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
namespace Ash
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier


namespace Survey
variable (c₀ : Survey T H x z f d R u)
include c₀

theorem exhaust (hK : 12 ≤ K)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R)
    (hl : Pier.bill q y (height q (undo M z)) i d R K ≤ y i)
    (hN : (spell H).length ≤ M.length + N₀) :
    Opening T H x z d R K M := by
  induction N₀ generalizing M q i y with
  | zero =>
    have ht := (c₀.more hK h hw hi hl).1
    omega
  | succ n ih =>
    rcases (c₀.more hK h hw hi hl).2 with hu|⟨r,l,Y,j,h',hw',hn,hl',hj⟩
    · exact hu
    rw [← undo_append h h'] at hl' hj
    obtain ⟨q',N,y',i',j',hN',hh⟩ := ih (h.append h') (widen h hw h' hw') hj hl' (by
      rw [List.length_append]
      have := List.length_pos_iff.mpr hn
      omega)
    exact ⟨q',N,y',i',j',(List.prefix_append _ _).trans hN',hh⟩

theorem broad (hK : 12 ≤ K)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R) (hl : 4^(12*k+3) * K * d ≤ y i) :
    Opening T H x z d R K M := by
  refine c₀.exhaust hK h hw hi ?_ (Nat.le_add_left (spell H).length M.length)
  rw [mul_assoc] at hl
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
    (ceiling _ _ _ _ _ _)) (mul_nonneg (by linarith only [hK]) c₀.pos.le)).trans hl

end Survey

end Ash

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
