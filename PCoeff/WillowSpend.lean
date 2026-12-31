module

public import PCoeff.WillowScale

/-! # One strict drop pays for an unrestricted run -/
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

theorem spend (ha : 0 ≤ A₀) (ht : 0 ≤ t) {n m : ℕ} (hn : n ≤ 4*k+1) (hm : m < n) :
    scaleK k A₀ n*t + k*t + 2*(scaleK k A₀ n*t + k*t + t) + A₀*t ≤ scaleK k A₀ m*t := by
  have h₁ : scaleK k A₀ n * baseK k A₀ ≤ scaleK k A₀ m := by
    unfold scaleK
    rw [← pow_succ]
    exact pow_le_pow_right₀ (base_one k ha) (by omega)
  have h₂ : 0 ≤ A₀ + 4*k + 5 := by positivity
  have h₃ := le_mul_of_one_le_left h₂ (scale_one k ha n)
  have h₄ := Nat.cast_nonneg (α:=ℝ) k
  have h₅ : scaleK k A₀ n + k + 2*(scaleK k A₀ n + k + 1) + A₀ ≤ scaleK k A₀ m := by
    unfold baseK at h₁
    linarith only [h₁,h₃,h₄]
  linarith only [mul_le_mul_of_nonneg_right h₅ ht]

end Willow

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
