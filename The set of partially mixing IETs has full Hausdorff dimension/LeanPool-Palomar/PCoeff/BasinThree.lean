module

public import PCoeff.BasinSlender

/-! # Three columns cannot simultaneously carry two disjoint row charges -/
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


def PairCost (p : Rows (Fin k)) (z : Space k) (i j : Fin k) (a b : ℝ) :=
  min (Suspend.up p z i) (Suspend.up p z j)*a ≤ b ∧ min (dn p z i) (dn p z j)*a ≤ b

theorem PairCost.three (hij : PairCost p z i j d b)
    (him : PairCost p z m i a b) (hjm : PairCost p z m j a b)
    (hd : a ≤ d) (hc : z ∈ cone p) (ha : 0 ≤ a) (hi : 2*b < height p z i*a)
    (hj : 2*b < height p z j*a) : height p z m*a ≤ 2*b := by
  rw [height_eq,add_mul] at hi hj ⊢
  unfold PairCost at hij him hjm
  have h' : PairCost p z i j a b :=
    ⟨(mul_le_mul_of_nonneg_left hd (le_min (hc.1 i) (hc.1 j))).trans hij.1,
     (mul_le_mul_of_nonneg_left hd (le_min (hc.2 i) (hc.2 j))).trans hij.2⟩
  unfold PairCost at h'
  rw [min_mul_of_nonneg _ _ ha,min_mul_of_nonneg _ _ ha] at him hjm h'
  simp only [min_le_iff] at him hjm h'
  grind

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
