module

public import PCoeff.MoorTariff
public import PCoeff.MoorStandard

/-! # The standard two-terminal regime of a pinned comparison -/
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


structure SquareEnd (q : Rows (Fin k)) (y v : Space k) (i j : Fin k) (d R : ℝ) : Prop where
  different : i ≠ j
  standard : ∃ A B, q.top = j :: (A++[i]) ∧ q.bottom = i :: (B++[j])
  left : d ≤ y i
  right : d ≤ y j
  high₁ : 1 ≤ R * (height q v i * d)
  high₂ : 1 ≤ R * (height q v j * d)

structure WindowCost (q : Rows (Fin k)) (y v : Space k) (d t R b : ℝ) : Prop where
  time : 0 ≤ t
  cap : t*d ≤ R
  after : ∀ m, (height q v m - t)*y m ≤ b
  before : ∀ m, height q v m*(y m - R*d) ≤ R*b

def levy (T : Shining π) (R : ℝ) := max R (tariff R * wallRate T)

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
