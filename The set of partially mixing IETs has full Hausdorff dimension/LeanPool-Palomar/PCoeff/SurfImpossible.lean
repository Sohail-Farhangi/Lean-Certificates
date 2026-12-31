module

public import PCoeff.SurfBar
public import PCoeff.SurfPrice

/-! # Excluding a bounded comparison once a primitive pole is available -/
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


theorem Terms.impossible (hx : x ∈ slice T.R) (hz : z ∈ inlet T.row T.L)
    (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hv : Wins H (premium A₀ N₀*u) x z v)
    (h₀ : 0 ≤ u) (hd : 0 < d) (hc : b*d*t = c)
    (h₁ : d = |T.row.jump (widthMap H x) ⬝ᵥ f|) (h₂ : d ≤ T.eps)
    (h₃ : g = |T.row.jump (widthMap H x) ⬝ᵥ v|) (h₄ : g ≤ T.eps)
    (hl : δ ≤ (height T.row z ⬝ᵥ f)*d) (hL : (height T.row z ⬝ᵥ f)*d ≤ L)
    (hH : 0 < height T.row z ⬝ᵥ v) (hR : R*((height T.row z ⬝ᵥ v)*d) < 1)
    (hs : Safe T a F₁' (C₁*u) (widthMap H x) z)
    (hh : Clear T a (reserve k R) (C₁*u) (widthMap H x) z)
    (hp : Encounter T H x z g (C₁*u)) (hg : 0 < g) (hg' : g ≤ N₀*d)
    (ha : c/2*d < L*g)
    (hw : Walk T.row J q) (hy : Widths J (widthMap H x) y)
    (hb : g ≤ k*y j) (ht : t ≤ height q (undo J z) j) : False := by
  subst d g
  obtain ⟨m,n,X,hm,hm',_,hB,hX,hn⟩ := Riding.Rill.approximate h.many hd hg hg'
  have hm₁ := (show (m:ℝ) ≤ N₀ by exact_mod_cast hm').trans h.count
  rw [abs_mul,Nat.abs_cast] at hn
  have hn₁ := Swell.second hd h.sched.positive h.bound ha h.other hn
  obtain ⟨hx₁,hx₂⟩ := Swell.height_bounds hm hm₁ hn₁ h.floor hl hL hd hH hR h.r_ge h.time
    (hB.linear (height T.row z))
  obtain ⟨hs₁,hs₂⟩ := h.reduced hg' hX (abs_nonneg _)
  have hx₃ := h.moved he hf.2 hv.2 h₂ h₄ hB hx₁ (hs₂.le.trans h₂) h₀ hs.unit.2 hm₁ hn₁
  exact h.bar hx hz he hx₃ hx₁ hd hc hx₂ hs hh hp hg hg' rfl hs₁ hs₂ hX hw hy hb ht

end Surf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
