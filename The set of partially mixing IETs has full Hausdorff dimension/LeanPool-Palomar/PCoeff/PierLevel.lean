module

public import PCoeff.PierLap

/-! # Finite rank of a broad marked column without a stock budget -/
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


def lit (v : Space k) (i : Fin k) (d R : ℝ) := 1 ≤ R * (v i*d)
def low (v : Space k) (d R : ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun m ↦ ¬ lit v m d R

def count (y v : Space k) (d R : ℝ) :=
  (live d y).card + (live (6*d) y).card + (low v d R).card

def nearby (q : Rows (Fin k)) (y v : Space k) (d R : ℝ) :=
  ∃ m j, Ends q m j ∧ d ≤ y m ∧ ¬ lit v m d R

def level (q : Rows (Fin k)) (y v : Space k) (i : Fin k) (d R : ℝ) : ℕ :=
  4 * count y v d R + (if nearby q y v d R then 0 else 2) +
    if rival q i d y then 0 else 1

theorem ceiling (q : Rows (Fin k)) (y v : Space k) (i : Fin k) (d R : ℝ) :
    level q y v i d R ≤ 12*k+3 := by
  have ha : (live d y).card ≤ k := by simpa using (live d y).card_le_univ
  have hb : (live (6*d) y).card ≤ k := by simpa using (live (6*d) y).card_le_univ
  have hc : (low v d R).card ≤ k := by simpa using (low v d R).card_le_univ
  unfold level count
  split_ifs <;> omega

theorem brighter (hd : 0 ≤ d) (hR : 0 ≤ R) (hh : v i ≤ z i) (hi : lit v i d R) :
    lit z i d R := le_trans hi (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hd) hR)

theorem low_le (hd : 0 ≤ d) (hR : 0 ≤ R) (hh : v ≤ z) :
    low z d R ⊆ low v d R := by
  intro i hi
  simp only [low,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact fun h ↦ hi (brighter hd hR (hh i) h)

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
