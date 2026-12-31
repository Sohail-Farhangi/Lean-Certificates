module

public import PCoeff.RowanLadder

/-! # A common scale for two return estimates -/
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
namespace Rowan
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


def laps (a : ℝ) : ℕ := Classical.choose (exists_nat_gt (4*a+1))

theorem laps_ge (a : ℝ) : 4*a+1 ≤ (laps a:ℝ) :=
  (Classical.choose_spec (exists_nat_gt (4*a+1))).le

def billAt (k : ℕ) (b a : ℝ) := max (Poplar.fare k (laps a)) (Poplar.toll k (laps a) b)

def costAt (k : ℕ) (b : ℝ) := steps (billAt k b) (12*k+3)

theorem costs (k : ℕ) (b : ℝ) (n : ℕ) (hn : n ≤ 12*k+3) :
    let w := steps (billAt k b)
    let N := laps (prior w n)
    Poplar.fare k N ≤ w n ∧ Poplar.toll k N b ≤ w n ∧ w n ≤ costAt k b := by
  have h := rule (billAt k b) n
  exact ⟨(le_max_left ..).trans h,(le_max_right ..).trans h,(ladder (billAt k b)).mono hn⟩

theorem mass (hc : Survey T H x z f d R u) (h : Walk T.row M q)
    (hi : Pier.lit (height q (undo M z)) i d R)
    (hw : 0 ≤ a) (hx : a*d ≤ y i) :
    a*u ≤ y i*height q (undo M z) i := by
  have h₀ : u ≤ wallRate T*u := le_mul_of_one_le_left hc.rate
    (one_le_two.trans (wallRate_large T).le)
  calc
    _ ≤ a*(height q (undo M z) i*d) :=
      mul_le_mul_of_nonneg_left (h₀.trans (hc.pay hi).le) hw
    _ = (a*d)*height q (undo M z) i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (hc.entrance.ahead h i).le

end Rowan

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
