module

public import PCoeff.ElmClose
public import PCoeff.ElmSame
public import PCoeff.ElmTerminal

/-! # An isolated two-letter configuration at the change of winner -/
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


structure Duo (q : Rows (Fin k)) (y v : Space k) (i j : Fin k) (d R : ℝ) : Prop where
  ends : Ends q j i
  ne : j ≠ i
  tall : Pier.lit (height q v) j d R
  other : Pier.lit (height q v) i d R
  higher : height q v i ≤ height q v j
  broad : 6*d ≤ y i
  gap : 4*d ≤ |q.jump y j|
  fits : |q.jump y j| + 4*d ≤ y j
  close : Riding.Dike.Close q y j i (d/16)

namespace Pivot
variable (P₀ : Pivot T H x z f d R u wn q M y i)
include P₀

theorem duo (hb : 16*R*(wallRate T*u) < 1)
    (he : Ends q i j) (hn : i ≠ j)
    (hy : 4*(prior wn (level q y (height q (undo M z)) i d R)*d) ≤ y j) :
    ∃ l Y, Walk q l q ∧ Widths l y Y ∧ (∀ m, m ≠ i → Y m = y m) ∧
      Duo q Y (undo (M++l) z) i j d R ∧ Y j < cost q y (undo M z) i d R wn*d := by
  have hc := P₀.survey
  have hd := hc.pos
  have hp := P₀.valid
  have ht := P₀.opening.2.2
  obtain ⟨σ,A,B,W,hq,hj⟩ := Elm.facing hp he hn
  have hv := mul_le_mul_of_nonneg_right (P₀.ladder.floor
    (level q y (height q (undo M z)) i d R)) hd.le
  have h₀ := surcharge hc hb P₀.path P₀.widths P₀.active.1 he hn
    (by linarith only [hy,hv,hd]) ht
  have h₁ := Helm.gap hp hq P₀.pos
  obtain ⟨l,Y,h,hw,hl,hi,hs,hh,hp₁⟩ := finish hp P₀.pos hq hj
    (by linarith only [h₁,ht,hd]) P₀.cone
  have hY := (h.width_iff.mp hw).1
  have h₂ := hs j hn.symm
  have h₃ := light hd.le hc.large hh P₀.active.1
  obtain ⟨_,h₄,h₅,h₆⟩ := P₀.reverse h hw hl h₃ (by rwa [h₂]) he hn
    (by linarith only [h₀,h₁,h₂,hi,hd])
  have h₇ := P₀.ascend h
  rw [← undo_append P₀.path h] at h₃ h₇
  have h₈ := Elm.same hp P₀.pos hY hq hs
  have h₉ := surcharge hc hb (P₀.path.append h) (widen P₀.path P₀.widths h hw)
    h₃ he.swap hn.symm (by linarith only [hd,h₄]) h₅
  have ha : height q (undo (M++l) z) i ≤ height q (undo (M++l) z) j := by
    rw [← Strand.vertical (P₀.path.append h) T.standard.1 z i,hp₁ M,
      Strand.vertical P₀.path T.standard.1,undo_append P₀.path h]
    exact hh
  exact ⟨l,Y,h,hw,hs,⟨he.swap,hn.symm,h₃,h₇,ha,h₄,
    (by linarith only [h₄,hd,gap_le hp hY he.swap hn.symm]),h₅,
    Elm.close hp he.swap h₉ (by rwa [h₈,h₂])⟩,h₆⟩

end Pivot

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
