module

public import PCoeff.CapeAdapt
public import PCoeff.CapeTravel

/-! # A uniformly priced primitive winner on a large rotating column -/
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
namespace Cape
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}


def premium (A N : ℕ) := Riding.Wake.charge (3*A+1) (N*N)

theorem premium_ge (A N : ℕ) : 1 ≤ premium A N :=
  le_add_of_nonneg_right (by positivity)

theorem Run.win (hc : Launch T H x z f d R a K u)
    (hs : Schedule k b₁ L (D*t) A₀ N₀) (hr : ready A₀ N₀ (D*t) R)
    (hD : D = b₁*d) (ht : 1 ≤ R*(t*d)) (hl : (height T.row z ⬝ᵥ f)*d ≤ L)
    (hu : wallRate T*u ≤ D*t/2)
    (h : Run T (widthMap H x) z f D t d R L u q M y i W) :
    Wins H (premium A₀ N₀*u) x z (pole M i) := by
  have h₀ := hc.check
  have hd := h₀.pos
  have hh := h₀.entrance.ahead h.path i
  have he : d ≤ D := by rw [hD]; exact le_mul_of_one_le_left hd.le hs.broad
  have h₁ : height q (undo M z) i ≤ t :=
    (lt_of_mul_lt_mul_right
      (lt_of_mul_lt_mul_left (h.low.trans_le ht) (zero_le_one.trans h₀.large)) hd.le).le
  obtain ⟨σ,A,B,hq⟩ := h.rows
  have hp := h.path.valid T.standard.1
  obtain ⟨j,hj⟩ := ends_of_rows hq (nonempty hp hq hh)
  have hg := Helm.gap hp hq (h.path.width_iff.mp h.widths).1
  have h₂ := travel h₀.entrance h.path h.widths h.unsigned hc.time hq rfl
    h₀.shift hd he h.span h₁ h.area (h₀.payment.trans hu)
  have h₃ := h.area
  unfold Bank.cap at h₃
  have h₄ : D*t < (y i-D)*height q (undo M z) i := by
    linarith only [h₃,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hs.positive.le]
  have h₅ : D*t < y i*height q (undo M z) i := by
    linarith only [h₄,mul_pos (hd.trans_le he) hh]
  obtain ⟨hg',n,hn,hn',hb,hm⟩ := hs.adapt (g:=q.jump y i) hr hd hh hc.time
    (by rw [hg,← hD]; exact h.span) hl h₅ h.low (by rwa [hg])
  have hm' : missed T.row (widthMap H x) f < height q (undo M z) i*(y i-d) := by
    linarith only [h₀.payment,hu,h₄,hs.positive,mul_le_mul_of_nonneg_left he hh.le]
  exact wake_win hc.solitary h₀.entrance hc.win h.path h.widths h.unsigned hj h₀.shift
    ((le_mul_of_one_le_left hd.le h₀.large).trans hc.margin) hm' hg' (he.trans h.big.le)
    hm hn (hn'.trans hc.margin) hb

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
