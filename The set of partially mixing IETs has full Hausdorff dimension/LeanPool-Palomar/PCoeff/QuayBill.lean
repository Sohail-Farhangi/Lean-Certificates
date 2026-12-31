module

public import PCoeff.QuayFlags
public import PCoeff.QuayScale

/-! # Convert the one-step comparison to unscaled entrance data -/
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


theorem Push.bill (h : Push p q i j x z y v d)
    (hc : z ∈ cone p) (hv : v ∈ cone q) (hy : ∀ m, 0 < y m) (hd : 0 < d)
    (hj : d ≤ x j) (hh : RowCosts q y v d b) (hR : 0 ≤ R)
    (hi : 1 ≤ R * (height p z i * d)) (hb : 2*R*b < 1)
    (hb' : 0 ≤ b) (hw : WindowCost p x z d t R b) (hm : m ∈ Basin.outer i j) :
    height p z m * x m ≤ tariff R*b := by
  have hm' := hm
  simp [Basin.outer] at hm'
  have hx : 0 < x m := by rw [← h.same m hm'.2]; exact hy m
  have hl := h.third hc hv hy hd hj hh hR hi hb hm
  apply third_cost hR hb' hw.time hw.cap (hw.after _) (hw.before _)
  intro ha
  exact (mul_le_mul_of_nonneg_right (h.increased m)
    (le_min hx.le hd.le)).trans (hl ha)

structure Break (p : Rows (Fin k)) (i j : Fin k) (A B C D₁ : List (Fin k))
    (x z : Space k) (d R : ℝ) : Prop where
  rows : Wharf p i j A B C D₁
  high : 1 ≤ R * (height p z i * d)
  broad : d ≤ x j
  gap : d + x j ≤ x i

def SplitEnd (q : Rows (Fin k)) (x z : Space k) (d R : ℝ) :=
  ∃ β i j A B C D₁, Break (face β q) i j A B C D₁ x (direct β z) d R ∧
    (2*spanLen D₁ x ≤ d → d + spanLen (D₁++[j]) x ≤ x i)

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
