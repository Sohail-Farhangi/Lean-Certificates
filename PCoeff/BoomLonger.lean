module

public import PCoeff.BoomFurther
public import PCoeff.BoomNeeds

/-! # Every nonexceptional cut with sufficient width admits a strict successor -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

namespace Launch
variable (hc : Launch T H x z f d R a K u)
include hc


theorem longer (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : 1 ≤ R * (height q (undo M z) i*d)) (hl : target q i y K d ≤ y i)
    (hm : stock (R*d) y (height q (undo M z)) ≤ R*(wallRate T*u)) :
    M.length < (spell H).length ∧
      ((widthMap H x,z) ∈ rare T (floorAt R) (fare R) u ∨ Further q y (undo M z) i d K) := by
  have hp := hc.check.pos.le
  have hl' : K*d ≤ y i :=
    by unfold target at hl; exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp).trans hl
  obtain ⟨hh,e,r,Y,hs,hY⟩ := hc.needs h hw hi hl'
  refine ⟨hh,?_⟩
  rcases eq_or_ne i e.winner with he|hne
  · subst i
    exact (hc.winner h hw hi hl' hm hs.ends hs.1 hY.2.1).imp_right fun h₀ ↦ h₀.further hp hl
  exact .inr (carry hs hY (h.valid T.standard.1) (undo_cone h T.standard.1
    (source_base T.cut T.standard hc.check.entrance.tall).1) hne hp hl)

end Launch

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
