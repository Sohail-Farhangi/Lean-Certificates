module

public import PCoeff.MoorFacingCost

/-! # Enlarging both margins at the pin -/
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


theorem window_of_pin (hz : ∀ m, 0 < height q v m) (hd : 0 ≤ d)
    (hr : 2 ≤ R) (hR : 2/a ≤ R) (hb : 0 ≤ b) (hb' : b ≤ c)
    (ht : 0 ≤ t) (ht' : t*d ≤ R)
    (hl : ∀ m, height q v m*(y m - 2*(d/a)) ≤ 2*b)
    (hv : ∀ m, (height q v m-t)*y m ≤ b) :
    WindowCost q y v d t R c := by
  refine ⟨ht,ht',fun m ↦ (hv m).trans hb',?_⟩
  intro m
  have he : 2*(d/a) ≤ R*d := by
    rw [show 2*(d/a) = 2/a*d by ring]
    exact mul_le_mul_of_nonneg_right hR hd
  have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub_left he (y m)) (hz m).le
  exact h₁.trans ((hl m).trans (mul_le_mul hr hb' hb (zero_le_two.trans hr)))

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
