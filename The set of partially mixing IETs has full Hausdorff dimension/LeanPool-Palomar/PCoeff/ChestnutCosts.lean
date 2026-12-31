module

public import PCoeff.RowanGuard

/-! # Survival at an adjustable final threshold -/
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
namespace Chestnut
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

open Elm

open Yew
variable {B₀ : ℝ} {p₁ : Rows (Fin k)} {v₁ : Space k}


open Rowan

def bill (k : ℕ) (b L a : ℝ) := max L (Rowan.billAt k b a)
def cost (k : ℕ) (b L : ℝ) := Rowan.steps (Chestnut.bill k b L) (12*k+3)

theorem costs (k : ℕ) (b L : ℝ) (n : ℕ) (hn : n ≤ 12*k+3) :
    let w := Rowan.steps (Chestnut.bill k b L)
    let N := Rowan.laps (prior w n)
    Poplar.fare k N ≤ w n ∧ Poplar.toll k N b ≤ w n ∧ w n ≤ Chestnut.cost k b L := by
  have h := (le_max_right ..).trans (Rowan.rule (Chestnut.bill k b L) n)
  exact ⟨(le_max_left ..).trans h,(le_max_right ..).trans h,(Rowan.ladder (Chestnut.bill k b L)).mono hn⟩

theorem floor (k : ℕ) (b L : ℝ) (n : ℕ) : L ≤ Rowan.steps (Chestnut.bill k b L) n :=
  (le_max_left ..).trans (Rowan.rule (Chestnut.bill k b L) n)

end Chestnut

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
