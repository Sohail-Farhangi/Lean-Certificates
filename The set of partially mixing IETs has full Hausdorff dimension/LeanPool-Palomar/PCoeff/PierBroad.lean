module

public import PCoeff.PierMore

/-! # Uniform exclusion of all sufficiently broad active columns at all cuts -/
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
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

namespace Cruise
variable (c₀ : Cruise T H x z f d R R' a K u)
include c₀

theorem exhaust (hb : 2*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R)
    (hl : Pier.bill q y (height q (undo M z)) i d R (baseWidth k K) ≤ y i)
    (hN : (spell H).length ≤ M.length + N₀) :
    (widthMap H x,z) ∈ rare T (floorAt R') (fare R') u := by
  induction N₀ generalizing M q i y with
  | zero =>
    have ht := (c₀.more hb h hw hi hl).1
    omega
  | succ n ih =>
    rcases (c₀.more hb h hw hi hl).2 with hu|⟨r,l,Y,j,h',hw',hn,hl',hj⟩
    · exact hu
    rw [← undo_append h h'] at hl' hj
    refine ih (h.append h') (widen h hw h' hw') hj hl' ?_
    rw [List.length_append]
    have := List.length_pos_iff.mpr hn
    omega

theorem broad (hb : 2*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : 1 ≤ R * (height q (undo M z) i*d))
    (hl : breadth k K * d ≤ y i) :
    (widthMap H x,z) ∈ rare T (floorAt R') (fare R') u := by
  refine c₀.exhaust hb h hw hi ?_ (Nat.le_add_left (spell H).length M.length)
  rw [breadth,mul_assoc] at hl
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
    (ceiling _ _ _ _ _ _)) (mul_nonneg (baseWidth_pos c₀.main.wide _).le c₀.main.check.pos.le)).trans hl

end Cruise

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
