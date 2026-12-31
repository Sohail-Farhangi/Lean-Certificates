module

public import PCoeff.QuayBill

/-! # An entrance chart without any small-width requirements -/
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


theorem Push.land (h : Push p q i j x z y v |s|)
    (ho : Break p i j A B C D₁ x z |s| R)
    (hc : z ∈ cone p) (hv : v ∈ cone q) (hx : ∀ m, 0 < x m) (hy : ∀ m, 0 < y m)
    (hz : ∀ m, 0 < height p z m)
    (ha : (Speed.length T.L)⁻¹ ≤ height p z ⬝ᵥ x) (ha' : height p z ⬝ᵥ x ≤ 1)
    (hd : 0 < |s|) (hR : 0 ≤ R) (hu : 0 < u) (hb : 2*R*wallRate T*u < 1)
    (hw : WindowCost p x z |s| t R (wallRate T*u)) (hh : RowCosts q y v |s| (wallRate T*u)) :
    Landing T p i j A B C D₁ x z (levy T R) s u ∧
    |position p.top z j| * |s| ≤ wallRate T*u ∧
    |position p.bottom z i| * |s| ≤ wallRate T*u := by
  have he := (one_width hc hx hd.le ha' ho.high hR).trans
    (mul_le_mul_of_nonneg_right (show R ≤ levy T R from le_max_left ..) hd.le)
  have hl := (le_add_of_nonneg_left hd.le).trans ho.gap
  have hb' := mul_nonneg (zero_le_two.trans (wallRate_large T).le) hu.le
  refine ⟨⟨ho.rows,hc,hx,hz,ha,ha',hd,ho.broad.trans hl,ho.broad,he,hl.trans he,?_⟩,
    h.flags hc hd ho.broad hh ?_ hb'⟩
  · intro m hm
    have ht := h.bill hc hv hy hd ho.broad hh hR ho.high (by rw [← mul_assoc]; exact hb) hb' hw hm
    rw [← mul_assoc] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hu.le)
  by_contra! he'
  linarith only [hb,ho.high,mul_le_mul_of_nonneg_left he' hR]

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
