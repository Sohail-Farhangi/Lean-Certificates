module

public import PCoeff.CairnAll

/-! # Period and radius of a wide rotating terminal -/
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
namespace Cairn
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


theorem sweep_radius (hJ : 16 ≤ J₀) (hd : 0 < d) (hg : 0 < |g|)
    (hh : 0 < t) (hl : |g| ≤ N₀*d) (hw : 16*need N₀*d ≤ b) :
    |g| < b ∧ 4*t ≤ Riding.Spray.radius J₀ b t g := by
  have he : (N₀:ℝ) ≤ need N₀ := by unfold need; nlinarith [Nat.cast_nonneg (α:=ℝ) N₀]
  have hb : 16*|g| ≤ b := by
    linarith only [hw,hl,mul_le_mul_of_nonneg_right he hd.le]
  have h₁ : 16 ≤ (J₀:ℝ) := by exact_mod_cast hJ
  have h₂ : t ≤ b*t/(16*|g|) := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [mul_le_mul_of_nonneg_right hb hh.le])
  unfold Riding.Spray.radius
  exact ⟨by linarith only [hb,hg],by
    linarith only [mul_le_mul h₁ h₂ hh.le (Nat.cast_nonneg (α:=ℝ) J₀)]⟩

end Cairn

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
