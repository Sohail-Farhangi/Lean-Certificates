module

public import PCoeff.SurfHit
public import PCoeff.SurfImpossible

/-! # The terminal rotating column excludes a pinned bounded return -/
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


theorem Terms.exclude (hc : Launch T H x z f d R a K u) (hz : z ∈ inlet T.row T.L)
    (hS : Safe T a F₁' (C₁*u) (widthMap H x) z)
    (hh : Clear T a (reserve k R) (C₁*u) (widthMap H x) z)
    (hl : δ ≤ (height T.row z ⬝ᵥ f)*d) (hL : (height T.row z ⬝ᵥ f)*d ≤ L)
    (ht : b*d*t = c) (hT : 1 ≤ R*(t*d)) (hu : wallRate T*u ≤ b*d*t/2)
    (hw : Cape.Run T (widthMap H x) z f (b*d) t d R L u q M y i W) : False := by
  have hd := hc.check.pos
  have he := hc.check.entrance
  have hp := hw.path.valid T.standard.1
  have hD := mul_pos (zero_lt_one.trans_le h.sched.broad) hd
  have h₀ : height q (undo M z) i ≤ t :=
    (lt_of_mul_lt_mul_right (lt_of_mul_lt_mul_left (hw.low.trans_le hT)
      (zero_le_one.trans h.r_ge)) hd.le).le
  have hw' := hw.win hc (A₀:=A₀) (N₀:=N₀) (b₁:=b)
    (by rw [ht]; exact h.sched) (by rw [ht]; exact h.ready) rfl hT hL hu
  obtain ⟨σ,A,B,hq⟩ := hw.rows
  have hgap := Helm.gap hp hq (hw.path.width_iff.mp hw.widths).1
  have ha := hw.drift
  rw [ht,← hgap] at ha
  have hg := pos_of_mul_pos_right ((mul_pos (half_pos h.sched.positive) hd).trans ha) h.bound.le
  have hg' : |q.jump y i| ≤ N₀*d := by
    rw [hgap]
    exact hw.span.trans ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right h.sched.jump hd.le))
  have h₁ := congrArg abs (pole_jump hw.path T.standard.1 hw.widths i).symm
  have h₂ := (vertical hw.path T.standard.1 z i).symm
  have h₃ : 0 < height T.row z ⬝ᵥ pole M i := by rw [← h₂]; exact he.ahead hw.path i
  have h₄ := hw.low
  rw [h₂] at h₄
  have h₅ := h.hit hc hS hw' (Helm.solid hw.path T.standard.1 hg) h₁ hg' h₃ h₄
  have h₆ := (le_mul_of_one_le_left hd.le h.r_ge).trans hc.margin
  have h₇ := hg'.trans ((mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans h.ready.1) hd.le).trans hc.margin)
  obtain ⟨J,Y,j,hJ,hY,hj,hv⟩ := Swell.tall he hw hD h₀
  exact h.impossible hc.exit hz he hc.win hw' hc.rate hd ht hc.check.shift h₆ h₁ h₇
    hl hL h₃ h₄ hS hh h₅ hg hg' ha hJ hY hj hv

end Surf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
