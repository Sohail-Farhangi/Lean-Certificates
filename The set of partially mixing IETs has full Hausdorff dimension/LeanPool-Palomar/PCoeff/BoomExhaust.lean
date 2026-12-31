module

public import PCoeff.BoomLonger

/-! # Exhaustion of all positions with a sufficiently broad and tall column -/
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


theorem exhaust (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : 1 ≤ R * (height q (undo M z) i*d)) (hl : target q i y K d ≤ y i)
    (hm : stock (R*d) y (height q (undo M z)) ≤ R*(wallRate T*u))
    (hN : (spell H).length ≤ M.length + N₀) :
    (widthMap H x,z) ∈ rare T (floorAt R) (fare R) u := by
  induction N₀ generalizing M q i y with
  | zero =>
    have ht := (hc.longer h hw hi hl hm).1
    omega
  | succ n ih =>
    rcases (hc.longer h hw hi hl hm).2 with hu|⟨r,l,Y,j,h',hw',hn,hl',hh⟩
    · exact hu
    have ha := widen h hw h' hw'
    have hp := hc.check.pos.le
    have hR := zero_le_one.trans hc.check.large
    have ht := stock_le (mul_nonneg hR hp) h' (h.valid T.standard.1) hw'
      (hc.check.entrance.ahead h)
    rw [← undo_append h h'] at ht hh
    refine ih (h.append h') ha (hi.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hp) hR)) hl'
      (ht.trans hm) ?_
    rw [List.length_append]
    have := List.length_pos_iff.mpr hn
    omega

theorem wide_tall (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : 1 ≤ R * (height q (undo M z) i*d))
    (hl : (K+3*(2*(k:ℝ)+1))*d ≤ y i)
    (hm : stock (R*d) y (height q (undo M z)) ≤ R*(wallRate T*u)) :
    (widthMap H x,z) ∈ rare T (floorAt R) (fare R) u := by
  refine hc.exhaust h hw hi ?_ hm (Nat.le_add_left (spell H).length M.length)
  have hf : (fuel q i d y:ℝ) ≤ 2*(k:ℝ)+1 := by exact_mod_cast fuel_bound q i d y
  unfold target
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ)≤3))) hc.check.pos.le).trans hl

end Launch

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
