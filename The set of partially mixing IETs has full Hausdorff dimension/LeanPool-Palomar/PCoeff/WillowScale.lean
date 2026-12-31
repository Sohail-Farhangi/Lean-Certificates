module

public import PCoeff.WillowPool

/-! # Expenditure reserved for strict drops of the finite stage -/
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

def baseK (k : ℕ) (A₀ : ℝ) := A₀ + 4*k + 8
def scaleK (k : ℕ) (A₀ : ℝ) (n : ℕ) := baseK k A₀ ^ (4*k+1-n)
def capK (k : ℕ) (A₀ : ℝ) := scaleK k A₀ 0 + k + 1

theorem base_one (k : ℕ) (ha : 0 ≤ A₀) : 1 ≤ baseK k A₀ := by
  unfold baseK
  linarith only [ha,Nat.cast_nonneg (α:=ℝ) k]

theorem scale_one (k : ℕ) (ha : 0 ≤ A₀) (n : ℕ) : 1 ≤ scaleK k A₀ n :=
  one_le_pow₀ (base_one k ha)

theorem cap_one (k : ℕ) (ha : 0 ≤ A₀) : 1 ≤ capK k A₀ := by
  unfold capK
  linarith only [scale_one k ha 0,Nat.cast_nonneg (α:=ℝ) k]

end Willow

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
