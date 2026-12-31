module

public import PCoeff.QuayGlintWindow
public import PCoeff.QuayPost
public import PCoeff.QuayWinnable
public import PCoeff.QuayCapture

/-! # No restriction on the size of the gap in the second row -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

theorem step_capture (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : Entrance T x z) (hz : z ∈ inlet T.row T.L)
    (hu : Gently T.toChanneled u) (hu' : u ∈ Ioc (0:ℝ) 1)
    (hf : Above T.row x z f (1-u)) (D : Port T.row T.L T.R q)
    (hD : x ∈ raw (marked T.L T.R D.gap.val)) (hw : Widths D.start x y)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|) (hR : 0 ≤ R)
    (hb : 2*R*wallRate T*u < 1)
    (ht' : WindowCost q y (undo D.start z) |s| t R (wallRate T*u))
    (ho : Break (face β q) i j A B C D₁ y (direct β (undo D.start z)) |s| R) :
    (x,z) ∈ cover T R u := by
  have hp := unsplit β (Loch.Point.standard T.standard ⟨D.start,D.left⟩)
  obtain ⟨hL,hF,hI⟩ := take_step hk hr hx hu'.1 hf D.left hw hs hd hR hb ht' ho
  have aux (X : Space k) (hh : Loch.Window (face β q) i j y
      (direct β (undo D.start z)) X (amount T R) u) : (x,z) ∈ cover T R u := by
    right
    refine Loch.capture (Q:=X) D hD hw hu'.1 ho.rows.different ?_
    cases β
    · exact hh
    exact reflectWindow hh
  rcases le_or_gt (2*spanLen D₁ y) |s| with hl|hl
  · have hw' := winnable hk hr hx hu'.1 hf D.left hw hs hd hR hb ho hl
    have ha : Board T (face β q) i j A B C D₁ y (direct β (undo D.start z)) (levy T R) s u :=
      ⟨hL.rows,hL.cone,hL.pos,hL.tall,hL.base,hL.unit,hL.nonzero,hL.short,hL.other,
       hL.cap,hL.cap',hL.tax,hw',hF,hI⟩
    by_cases hh : A ≠ [] ∨ C ≠ []
    · obtain ⟨r,Y,v,hv⟩ := aux_post hk ht hr hx hu hf D.left hw hs hd hR ho
      exact aux _ (ha.glint_window hu' hp hh hv)
    push Not at hh
    obtain ⟨rfl,rfl⟩ := hh
    subst s
    exact .inl ⟨hx.wide,hz,f,hf,abs_pos.mp hd,q,D,hD,y,hw,standard_board ha⟩
  obtain ⟨X,hX⟩ := hL.long hu' hp hF hl
  exact aux X hX

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
