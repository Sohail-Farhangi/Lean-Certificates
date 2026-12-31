module

public import PCoeff.SurfRise

/-! # The broad-column obstruction for every smaller certified comparison -/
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


theorem Terms.bar (hx : x ∈ slice T.R) (hz : z ∈ inlet T.row T.L)
    (he : Entrance T (widthMap H x) z)
    (hf : Above T.row (widthMap H x) z f (1-u))
    (ht : 0 < height T.row z ⬝ᵥ f) (hd : 0 < d) (hc : b*d*t = c)
    (hl : (height T.row z ⬝ᵥ f)*d ≤ Q*(L+1))
    (hs : Safe T a F₁' u (widthMap H x) z)
    (hh : Clear T a (reserve k R) u (widthMap H x) z)
    (hp : Encounter T H x z g u) (hg : 0 < g) (hg' : g ≤ N₀*d)
    (h₀ : s = |T.row.jump (widthMap H x) ⬝ᵥ f|) (h₁ : s < g) (h₂ : s < d)
    (h₃ : (N₀:ℝ)*s < g)
    (hw : Walk T.row J q) (hy : Widths J (widthMap H x) y)
    (hb : g ≤ k*y j) (hv : t ≤ height q (undo J z) j) : False := by
  have h₄ := mul_le_mul_of_nonneg_left hg' ht.le
  have h₅ : (height T.row z ⬝ᵥ f)*g ≤ Gulf.depth T*(F₁'*T.eps) :=
    h₄.trans ((show (height T.row z ⬝ᵥ f)*(N₀*d) =
      N₀*((height T.row z ⬝ᵥ f)*d) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hl (by positivity)).trans h.deep))
  have hf' := hs.accept hx he hp hg hf h₅
  have h₆ := hs.minimum h.gauge hx he hp hf' h₀ h₁
  have ha := h.tall hd hc ht hl h₆
  have h₇ : 0 ≤ s := h₀.symm ▸ abs_nonneg _
  have h₈ := hh.broad h.gauge hx hz he hf' h₀ h.r_ge
    ((mul_le_mul_of_nonneg_left h₂.le ht.le).trans (hl.trans h.limit))
    hw hy (h.wide hb h₇ h₃)
  exact h₈.not_ge (ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv h₇)
    (zero_le_one.trans h.r_ge)))

end Surf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
