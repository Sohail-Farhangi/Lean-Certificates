module

public import PCoeff.MoorFacingCost
public import PCoeff.FlintGoal

/-! # Removing controlled standard cuts from the pin question -/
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


open RankBand.Harbor

def Exile (H : Block p E J 1) (x z f : Fin k → ℝ) (a R : ℝ) :=
  let s := |p.jump (widthMap H x) ⬝ᵥ f|
  let t := height p z ⬝ᵥ f
  let F := Traverse.missed p (widthMap H x) f
  ∃ q M N y, M++N = spell H ∧ N ≠ [] ∧
    Walk p M q ∧ Walk q N p ∧ Widths M (widthMap H x) y ∧ Widths N y ((den H x)⁻¹ • x) ∧
    Flint.Opened (s/a) F y (height q (undo M z)) ∧
    (∀ i, height q (undo M z) i * (y i - 2*(s/a)) ≤ 2*F) ∧
    (∀ i, (height q (undo M z) i - t) * y i ≤ F) ∧
    ¬ Flint.Signed q (undo M f) ∧
    (t*s ≤ R → ∀ i j, ¬ SquareEnd q y (undo M z) i j s R)

def exiled (T : Shining π) (a R u : ℝ) :=
  {y : Space k × Space k | y.2 ∈ inlet T.row T.L ∧
    ∃ H : Block T.row T.L T.R 1, ∃ x ∈ slice T.R, widthMap H x = y.1 ∧
    ∃ f, Wins H u x y.2 f ∧ a ≤ |T.row.jump y.1 ⬝ᵥ f| * (height T.row y.2 ⬝ᵥ f) ∧
      Exile H x y.2 f a R}


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
