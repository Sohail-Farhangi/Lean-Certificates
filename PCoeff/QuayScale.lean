module

public import PCoeff.QuayLanding

/-! # Long-gap volume bound at the actual scale -/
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


namespace Landing

variable (h : Landing T p i j A B C D₁ x z R s u)
include h


theorem sloped (hu : 0 ≤ u) : Sloped p i j (Basin.outer i j) x z (margin T R) u := by
  have h₁ := (roller_two k R).trans (middle T R)
  have he := h.rows.ends h.cone
  refine ⟨one_le_two.trans h₁,h.pos,h.tall,h.positive,
    h.cap'.trans (mul_le_mul (outset ..) h.short h.nonzero.le (zero_le_two.trans h₁)),
    ?_,?_,fun _ hm ↦ h.rows.except h.cone hm,h.terminal he.1,h.terminal he.2.1,
    h.terminal he.2.2⟩
  · intro m hm
    exact (lift_cost hu (mul_nonneg (h.tall m).le (h.pos m).le) (h.tax m hm) h.base).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (charge ..) hu) h.positive.le)
  intro m hm hn
  exact (hn hm).elim

theorem payable (hu : 0 ≤ u) (ht : |t| * |s| ≤ wallRate T*u) :
    |t| * x i ≤ margin T R * u * (height p z ⬝ᵥ x) := by
  have hl := h.cap.trans (mul_le_mul_of_nonneg_right (roller_self k R) h.nonzero.le)
  exact (envelope_charge (T:=T) (zero_le_two.trans (roller_two k R)) (abs_nonneg _)
    hl hu (ht.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hu)) h.base).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (charge ..) hu) h.positive.le)


theorem long (hu : u ∈ Ioc (0:ℝ) 1) (hp : ¬ Order.split p)
    (hf : |position p.top z j| * |s| ≤ wallRate T*u) (hl : |s| < 2*spanLen D₁ x) :
    ∃ X, Loch.Window p i j x z X (Loch.Point.cost (margin T R)) u :=
  ⟨_,h.rows.long (h.sloped hu.1.le) h.cone hu hp h.frame (h.payable hu.1.le hf) hl⟩

end Landing

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
