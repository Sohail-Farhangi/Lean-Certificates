module

public import PCoeff.PierPlays

/-! # A rank-adjusted lower bound on the width of the designated label -/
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


def bill (q : Rows (Fin k)) (y v : Space k) (i : Fin k) (d R K : ℝ) :=
  4 ^ level q y v i d R * (K*d)

def Goes (q : Rows (Fin k)) (y v : Space k) (_i : Fin k) (d R K : ℝ) :=
  ∃ r l Y j, Walk q l r ∧ Widths l y Y ∧ l ≠ [] ∧
    bill r Y (height r (undo l v)) j d R K ≤ Y j ∧
    lit (height r (undo l v)) j d R

theorem bill_le (hd : 0 ≤ d) (hK : 0 ≤ K) (hl : level r Y z j d R ≤ level q y v i d R) :
    bill r Y z j d R K ≤ bill q y v i d R K :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hl)
    (mul_nonneg hK hd)

theorem quarter (hd : 0 ≤ d) (hK : 0 ≤ K) (hl : level r Y z j d R < level q y v i d R)
    (hb : bill q y v i d R K ≤ y i) (hw : y i ≤ 4*Y j) :
    bill r Y z j d R K ≤ Y j := by
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 4) (Nat.succ_le_iff.mpr hl)) (mul_nonneg hK hd)
  rw [pow_succ] at hh
  unfold bill at hb ⊢
  linarith only [hb,hh,hw]

theorem other (h : Step q e r) (hw : WidthStep e y Y) (hq : q.Valid)
    (hv : v ∈ cone q) (hne : i ≠ e.winner) (hd : 0 ≤ d) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hi : lit (height q v) i d R) (hb : bill q y (height q v) i d R K ≤ y i) :
    Goes q y v i d R K := by
  have h' : Walk q [e] r := .cons h (.nil _)
  have hh := height_mono h' hq hv
  have hg : height q v e.winner ≤ height r (undo [e] v) e.loser := by
    rw [rise h hq]
    exact le_add_of_nonneg_left (height_nn hv _)
  refine ⟨_,_,_,i,h',⟨_,hw,(h.width_iff.mp hw).1,rfl⟩,by simp,?_,brighter hd hR (hh i) hi⟩
  rw [hw.2.2.2 _ hne]
  exact (bill_le hd hK (plays h hw hne hh hg hd hR)).trans hb

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
