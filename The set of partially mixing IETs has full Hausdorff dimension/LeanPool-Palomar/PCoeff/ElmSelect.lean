module

public import PCoeff.ElmPivot

/-! # Existence of a last active cut without any time bound -/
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
namespace Elm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

theorem select (hc : Survey T H x z f d R u) (hw : Scale wn)
    (hp : Walk T.row M q) (hy : Widths M (widthMap H x) y)
    (ha : Active q y (undo M z) i d R wn) (hn : (spell H).length ≤ M.length + N₀) :
    ∃ r N Y j, Pivot T H x z f d R u wn r N Y j := by
  induction N₀ generalizing q M y i with
  | zero =>
    have h₁ := ha.width hw hc.pos.le
    have h₂ := (hc.needs hp hy ha.1 (by linarith only [h₁,hc.pos])).2.1
    omega
  | succ n ih =>
    by_cases h₀ : ∀ {r l Y j}, Walk q l r → Widths l y Y → l ≠ [] →
        ¬ Active r Y (undo l (undo M z)) j d R wn
    · exact ⟨q,M,y,i,hc,hw,hp,hy,ha,h₀⟩
    push Not at h₀
    obtain ⟨r,l,Y,j,hl,hY,hne,hb⟩ := h₀
    rw [← undo_append hp hl] at hb
    refine ih (hp.append hl) (widen hp hy hl hY) hb ?_
    rw [List.length_append]
    have := List.length_pos_iff.mpr hne
    omega

theorem start (hc : Survey T H x z f d R u) (hw : Scale wn)
    (ho : Opening T H x z d R (wn (12*k+3)) []) :
    ∃ r N Y j, Pivot T H x z f d R u wn r N Y j := by
  obtain ⟨q,M,y,i,j,_,_,hp,hy,_,_,hi,hl,_⟩ := ho
  exact select hc hw hp hy (i:=i) ⟨hi,(mul_le_mul_of_nonneg_right
    (hw.mono (ceiling ..)) hc.pos.le).trans hl⟩ (Nat.le_add_left _ M.length)

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
