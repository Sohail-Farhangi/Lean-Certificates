module

public import PCoeff.BayFlags

/-! # Area for every exterior label and width for those in the rotating gap -/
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

namespace Rise
variable (h : Rise p i j A B C D₁ x z y v d)
include h


theorem bill (hc : z ∈ cone p) (hv : v ∈ cone p) (hy : ∀ m, 0 < y m) (hd : 0 < d)
    (hj : d ≤ x j) (hh : RowCosts p y v d b) (hR : 0 ≤ R)
    (hi : 1 ≤ R * (height p z i * d)) (hb : 2*R*b < 1)
    (hb' : 0 ≤ b) (hw : WindowCost p x z d t R b) (hm : m ∈ Basin.outer i j) :
    height p z m * x m ≤ tariff R*b ∧ (m ∉ C.toFinset → x m ≤ tariff R*b*d) := by
  have hm' := hm
  simp [Basin.outer] at hm'
  have hx : 0 < x m := by rw [← h.same m hm'.2]; exact hy m
  have hl := h.third hc hv hy hd hj hh hR hi hb hm
  constructor
  · apply third_cost hR hb' hw.time hw.cap (hw.after _) (hw.before _)
    intro ha
    exact (mul_le_mul_of_nonneg_right (h.increased hc m)
      (le_min hx.le hd.le)).trans (hl ha)
  intro hn
  refine le_trans (b:=2*R*b*d) ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by unfold tariff; nlinarith) hb') hd.le)
  by_contra! ht
  have he := lt_min ht (show 2*R*b*d < d by simpa using mul_lt_mul_of_pos_right hb hd)
  have hg := (mul_le_mul_of_nonneg_right (h.farther hc hm hn) (le_min hx.le hd.le)).trans (hl ht)
  linarith only [he,mul_le_mul_of_nonneg_right hi (le_min hx.le hd.le),
    mul_le_mul_of_nonneg_right hg (mul_nonneg hR hd.le)]

end Rise

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
