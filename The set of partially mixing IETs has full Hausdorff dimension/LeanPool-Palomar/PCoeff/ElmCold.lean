module

public import PCoeff.ElmWindow
public import PCoeff.ElmHigh

/-! # A concentrated change of winner is caught at a bounded window -/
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


theorem Duo.cold (D : Duo q y (undo M z) i j d R)
    (hc : Survey T H x z f d R u)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (ha : Outside y (height q (undo M z)) i j (wallRate T*a))
    (hu : 0 ≤ a) (h₀ : 2*k*(wallRate T*a) ≤ (Speed.length T.L)⁻¹)
    (h₁ : 1 ≤ L) (h₂ : K ≤ L) (hb : y j ≤ K*d)
    (h₃ : 2*k*K ≤ (Speed.length T.L)⁻¹*L) :
    ¬ Cold T (widthMap H x) z f L a := by
  intro hr
  have he := hc.entrance
  have hp := h.valid T.standard.1
  have hy := (h.width_iff.mp hw).1
  have hv := he.ahead h
  have hd := hc.pos
  have hh := area_normal T.cut T.standard he.wide he.tall
  rw [(h.width_iff.mp hw).2,transport_area h T.standard.1] at hh
  have hx := D.high hp hy hv hd ha hh.1 (mul_nonneg (zero_le_two.trans
    (wallRate_large T).le) hu) h₀ (fee_pos T.cut) hb h₃
  have hg := D.window hp hy hv hd ha hh.2 (mul_nonneg (zero_le_two.trans
    (wallRate_large T).le) hu) h₁ (hb.trans (mul_le_mul_of_nonneg_right h₂ hd.le))
  have ht := Cliff.no_hot hc.exit he hc.win.1 hc.shift h hw
    (hc.toll h D.tall (by linarith only [D.fits,D.gap,hd])) hr hg
  have hm := gap_le hp hy D.ends D.ne
  have hb' : d + y i ≤ y j := by linarith only [hm,D.fits,hd]
  have hi : d ≤ y i := by linarith only [D.broad,hd]
  have hj : d ≤ y j := by linarith only [hi,hd,hb']
  have hn := D.ne
  obtain ⟨σ,A,B,hq⟩ := D.ends
  subst q
  cases σ
  · exact ht j i ⟨⟨A,rfl⟩,⟨B,rfl⟩,hn,hj,hi,.inl ⟨hx,Or.inl hb'⟩⟩
  exact ht i j ⟨⟨B,rfl⟩,⟨A,rfl⟩,hn.symm,hi,hj,.inr ⟨hx,hb'⟩⟩

end Elm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
