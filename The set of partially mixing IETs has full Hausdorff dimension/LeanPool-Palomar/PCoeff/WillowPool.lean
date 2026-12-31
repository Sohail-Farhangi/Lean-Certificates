module

public import PCoeff.WillowCompare

/-! # Clipped heights as a common budget for unchanged stages -/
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
namespace Willow
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

def pool (t : ℝ) (v : Space k) : ℝ := ∑ i, min (v i) t

theorem pool_pos (ht : 0 ≤ t) (hv : ∀ i, 0 < v i) : 0 ≤ pool t v :=
  Finset.sum_nonneg (fun i _ ↦ le_min (hv i).le ht)

theorem pool_cap (t : ℝ) (v : Space k) : pool t v ≤ k*t := by
  have h : pool t v ≤ ∑ _ : Fin k, t :=
    Finset.sum_le_sum (fun _ _ ↦ min_le_right ..)
  simpa using h

theorem pool_mono (t : ℝ) (hv : v ≤ z) : pool t v ≤ pool t z :=
  Finset.sum_le_sum (fun i _ ↦ min_le_min (hv i) le_rfl)

theorem pool_gain (hv : v ≤ z) (hj : z j ≤ t) : z j - v j ≤ pool t z - pool t v := by
  have h : min (z j) t - min (v j) t ≤ ∑ i, (min (z i) t - min (v i) t) :=
    Finset.single_le_sum (f:=fun i ↦ min (z i) t - min (v i) t)
      (fun i _ ↦ sub_nonneg.mpr (min_le_min (hv i) le_rfl)) (Finset.mem_univ j)
  rwa [min_eq_left hj,min_eq_left ((hv j).trans hj),Finset.sum_sub_distrib] at h

end Willow

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
