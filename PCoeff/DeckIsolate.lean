module

public import PCoeff.DeckClip

/-! # Recovering unclipped sizes when a single loser spans the displacement -/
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

namespace Deck
open RankBand Tide


theorem isolate (hd : 0 < d) (hy : ∀ m, 0 < y m) (hh : 0 < a)
    (hl : a*(sumClip S y d-d) ≤ b) (hb : b < a*d)
    (hj : j ∈ S) (hw : d ≤ y j) :
    a*(∑ m ∈ S.erase j, y m) ≤ b := by
  have he : sumClip S y d - d = sumClip (S.erase j) y d := by
    unfold sumClip
    have h := Finset.sum_erase_add S (fun m ↦ min (y m) d) hj
    rw [min_eq_right hw] at h
    exact sub_eq_of_eq_add h.symm
  rw [he] at hl
  have ht := lt_of_mul_lt_mul_left (hl.trans_lt hb) hh.le
  have hx (m) (hm : m ∈ S.erase j) : y m < d := by
    have hm' : min (y m) d ≤ sumClip (S.erase j) y d :=
      Finset.single_le_sum (f:=fun m ↦ min (y m) d)
        (fun m _ ↦ le_min (hy m).le hd.le) hm
    exact (min_lt_iff.mp (hm'.trans_lt ht)).resolve_right (lt_irrefl _)
  rw [show (∑ m ∈ S.erase j, y m) = sumClip (S.erase j) y d from
    Finset.sum_congr rfl fun m hm ↦ (min_eq_left (hx _ hm).le).symm]
  exact hl

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
