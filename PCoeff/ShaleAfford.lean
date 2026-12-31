module

public import PCoeff.ShaleBarrier
public import PCoeff.ShaleLast

/-! # Every accessible final segment must be narrow throughout -/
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

open Harbor Flint
namespace Cliff
variable {E₀ : ℝ}


theorem Chill.afford (hc : Chill T x z f d R u) (h : Walk T.row l q)
    (hw : Widths l x y) (hn : ¬ Signed q (undo l f))
    (hh : WindowCost q y (undo l z) d (height T.row z ⬝ᵥ f) R (wallRate T*u))
    (hq : q = orient σ (A++[i]) (B++i::(V++U)))
    (hi : 1 ≤ R * (height q (undo l z) i * d))
    (he : missed T.row x f < height q (undo l z) i * d)
    (hf : spanLen U y + d ≤ y i) :
    ∀ m ∈ U, y m < d := by
  by_contra! hu
  obtain ⟨C,j,W,rfl,hj,hW⟩ := last_broad hu
  have hi' := omitted (h.valid T.standard.1) hq
  have hne : i ≠ j := by rintro rfl; exact hi' (by simp)
  rw [← List.append_assoc V,← List.append_assoc V] at hq
  have h₁ := hc.barrier h hw hn hh hq hne hi he hj
    (fun m hm ↦ (hW m hm).le.trans (le_mul_of_one_le_left hc.pos.le hc.large))
  exact h₁.not_ge ((add_le_add (tail_width (C:=C) (h.width_iff.mp hw).1) le_rfl).trans hf)

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
