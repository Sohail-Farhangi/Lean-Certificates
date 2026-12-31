module

public import PCoeff.WharfEnds
public import PCoeff.WharfReflect
public import PCoeff.WharfWindow
public import PCoeff.MoorResult
public import PCoeff.MoorAwayPin
public import PCoeff.DeckDelay

/-! # Uniform constants at a broad terminal -/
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


def margin (T : Shining π) (R : ℝ) :=
  max (envelope T (roller k R)) (max ((k:ℝ)+2) (max (Speed.length T.L) (2*R)))

theorem charge (T : Shining π) (R : ℝ) : envelope T (roller k R) ≤ margin T R :=
  le_max_left ..

theorem middle (T : Shining π) (R : ℝ) : roller k R ≤ margin T R :=
  (show roller k R ≤ envelope T (roller k R) from le_max_left ..).trans (charge ..)

theorem outset (T : Shining π) (R : ℝ) : R ≤ margin T R :=
  (roller_self ..).trans (middle ..)

theorem paired (T : Shining π) (R : ℝ) : 2*R ≤ margin T R :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right ..))

theorem room (T : Shining π) (R : ℝ) : (k:ℝ)+2 ≤ margin T R :=
  (le_max_left _ _).trans (le_max_right ..)

theorem fast (T : Shining π) (R : ℝ) : Speed.length T.L ≤ margin T R :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right ..))

structure Board (T : Shining π) (p : Rows (Fin k)) (i j : Fin k) (A B C D₁ : List (Fin k))
    (x z : Space k) (R s u : ℝ) : Prop where
  rows : Wharf p i j A B C D₁
  cone : z ∈ Suspend.cone p
  pos : ∀ m, 0 < x m
  tall : ∀ m, 0 < height p z m
  base : (Speed.length T.L)⁻¹ ≤ height p z ⬝ᵥ x
  unit : height p z ⬝ᵥ x ≤ 1
  nonzero : 0 < |s|
  short : |s| ≤ x i
  other : |s| ≤ x j
  cap : x i ≤ R*|s|
  cap' : x j ≤ R*|s|
  tax : ∀ m ∈ Basin.outer i j, height p z m * x m ≤ R*u
  skirt : ∀ m ∈ Basin.outer i j, m ∉ C.toFinset → x m ≤ R*u*|s|
  left : |position p.top z j| * |s| ≤ wallRate T*u
  right : |position p.bottom z i| * |s| ≤ wallRate T*u

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
