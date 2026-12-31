module

public import PCoeff.ShalePiece

/-! # Pricing an arbitrary row off a single broad tower -/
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


open Gate.Deck

theorem disperse (hh : RowCosts p y z d b) (hc : z ∈ cone p) (hy : ∀ j, 0 < y j)
    (hw : WindowCost p y z d t R b) (hR : 0 ≤ R) (hb : 0 ≤ b) (hd : 0 < d)
    (he : 2*R*b < 1) (hi : 1 ≤ 2*R*(wing σ p z i*d)) (hl : d ≤ y i)
    (hm : i ≠ m) :
    wing σ p z m * y m ≤ tariff R*b := by
  have hv : wing σ p z m ≤ height p z m := by
    rw [parts σ]
    exact le_add_of_nonneg_right (wing_nn hc _ _)
  apply third_cost hR hb hw.time hw.cap
    ((mul_le_mul_of_nonneg_right (sub_le_sub hv le_rfl) (hy m).le).trans (hw.after m))
    (upper (wing_nn hc _ _) hv hR hb (hw.before m))

  intro hm'
  have ha := lt_min (hy m) hd
  have hr := lt_min hm' (show 2*R*b*d < d by simpa using mul_lt_mul_of_pos_right he hd)
  have hf : b < wing σ p z i * min (y m) d := by
    by_contra! h
    linarith only [hr,mul_le_mul_of_nonneg_right hi ha.le,
      mul_le_mul_of_nonneg_right h (mul_nonneg hR hd.le)]
  have h₁ := by_piece hh hm hl σ
  rw [min_mul_of_nonneg _ _ ha.le,min_le_iff] at h₁
  exact (h₁.resolve_left hf.not_ge).trans (by linarith only [hb])

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
