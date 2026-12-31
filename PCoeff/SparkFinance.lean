module

public import PCoeff.SparkOrient

/-! # Uniform constants for the half-gap precision estimate -/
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
namespace Spark
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Riding.Ports
variable {ε : ℝ}


def tariff' (T : Shining π) := 6 * Speed.length T.L * wallRate T

theorem price' (T : Shining π) : 0 < tariff' T := by
  have hl : 0 < Speed.length T.L := inv_pos.mp (fee_pos T.cut)
  have hw := zero_lt_two.trans (wallRate_large T)
  unfold tariff'
  positivity

theorem finance (h₀ : (Speed.length T.L)⁻¹ ≤ 2*A₁) (hu : 0 ≤ u) (hg : 0 < g) :
    (3*g)*(wallRate T*u) ≤ A₁ * (tariff' T*u*g) := by
  have hl : 0 < Speed.length T.L := inv_pos.mp (fee_pos T.cut)
  have hw := zero_lt_two.trans (wallRate_large T)
  have ht := mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hl).mp h₀)
    (show 0 ≤ (3*g)*(wallRate T*u) by positivity)
  unfold tariff'
  linarith only [ht]

theorem cleared {v₁ : ℝ} (hp : Riding.Ports.Principal p x z i j B C ε)
    (hw : ∀ o, o ≠ i → ∀ m, speedAt v₁ * x o < x m)
    (hu : 0 ≤ u) (ht : 2*tariff' T*u ≤ speedAt v₁) (m : Fin k) :
    tariff' T*u*spanLen C x < x m := by
  have hl := hp.close_width.2
  have ha := price' T
  linarith only [hw j hp.ne m, mul_le_mul_of_nonneg_right ht (hp.pos j).le,
    mul_le_mul_of_nonneg_left hl.le (mul_nonneg ha.le hu)]

end Spark

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
