module

public import PCoeff.MoorGoal
public import PCoeff.TourAction
public import PCoeff.TideBoth

/-! # The row charged by a run of Rauzy wins -/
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


def wing (σ : Side) (p : Rows (Fin k)) (z : Space k) :=
  if σ = Side.top then dn p z else Suspend.up p z

theorem wing_nn (hc : z ∈ cone p) (σ : Side) (i : Fin k) : 0 ≤ wing σ p z i := by
  unfold wing
  split
  · exact hc.2 i
  exact hc.1 i

theorem add_wing (hs : Step p e q) (hp : p.Valid) (z : Space k) (i : Fin k) :
    wing e.side q z i = wing e.side p (e.matrix ℝ *ᵥ z) i +
      if i = e.loser then height p (e.matrix ℝ *ᵥ z) e.winner else 0 := by
  have hh := flag_step (signed hs hp z) i
  cases h : e.side with
  | top => simpa [h,wing] using hh.2
  | bottom => simpa [h,wing] using hh.1

theorem step_up (hs : Step p e q) (hp : p.Valid) (hc : e.matrix ℝ *ᵥ z ∈ cone p)
    (σ : Side) (i : Fin k) : wing σ p (e.matrix ℝ *ᵥ z) i ≤ wing σ q z i := by
  have hh := flag_step (signed hs hp z) i
  unfold wing
  split
  · rw [hh.2]
    exact le_add_of_nonneg_right (ite_nonneg (height_nn hc _) le_rfl)
  rw [hh.1]
  exact le_add_of_nonneg_right (ite_nonneg (height_nn hc _) le_rfl)

end Deck

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
