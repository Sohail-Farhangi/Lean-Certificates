module

public import PCoeff.ShaleUseful

/-! # Local tests imposed on every continuation of a cold comparison -/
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


structure Chill (T : Shining π) (x z f : Space k) (d R u : ℝ) : Prop where
  entrance : Entrance T x z
  shift : d = |T.row.jump x ⬝ᵥ f|
  pos : 0 < d
  large : 1 ≤ R
  payment : missed T.row x f ≤ wallRate T*u
  reject : ∀ {q l y i}, Walk T.row l q → Widths l x y →
    missed T.row x f < height q (undo l z) i * (y i-d) →
    WindowCost q y (undo l z) d (height T.row z ⬝ᵥ f) R (wallRate T*u) →
      ∀ m n, ¬ Hot q y (undo l z) m n d R

theorem chill (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z) (hf : Wins H u x z f)
    (hd : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (hp : 0 < d) (hR : 1 ≤ R)
    (hu : 0 ≤ u) (hc : Cold T (widthMap H x) z f R u) :
    Chill T (widthMap H x) z f d R u := by
  refine ⟨he,hd,hp,hR,?_,fun {_ _ _ _} h hw hi hh ↦ no_hot hx he hf.1 hd h hw hi hc hh⟩
  have hv := (le_add_of_nonneg_left (abs_nonneg _)).trans (rate_bound he hu hf.2 rfl)
  rwa [volumeLoss,← missed_eq T.standard.1 (slice_normal T.cut he.wide).1 rfl] at hv

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
