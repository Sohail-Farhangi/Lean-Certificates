module

public import PCoeff.SurfRise

/-! # Bounding the area product of the terminal jump -/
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
namespace Surf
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

variable (h : Terms T a K δ L b c A₀ N₀ Q C₁ F₁' R)
include h


theorem Terms.low (hg : g ≤ N₀*d) (hv : 0 < s) (hi : R*(s*d) < 1) :
    g*s < a := by
  have hr := zero_lt_one.trans_le h.r_ge
  apply lt_of_mul_lt_mul_left _ hr.le
  calc
    _ ≤ R*(N₀*d*s) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg hv.le) hr.le
    _ = (N₀:ℝ)*(R*(s*d)) := by ring
    _ < N₀ := mul_lt_of_lt_one_right (by exact_mod_cast h.many) hi
    _ ≤ _ := h.small

theorem Terms.hit (hc : Launch T H x z f d R a K u) (hS : Safe T a F₁' (C₁*u) (widthMap H x) z)
    (hv : Wins H (premium A₀ N₀*u) x z v) (hf : Helm.Solid T.row v)
    (hj : g = |T.row.jump (widthMap H x) ⬝ᵥ v|) (hg : g ≤ N₀*d)
    (ht : 0 < height T.row z ⬝ᵥ v) (hi : R*((height T.row z ⬝ᵥ v)*d) < 1) :
    Encounter T H x z g (C₁*u) :=
  hS.single h.gauge hc.exit hc.check.entrance
    (relax hc.check.entrance hv (mul_le_mul_of_nonneg_right h.rate hc.rate)) hf hj
    (h.low hg ht hi)

end Surf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
