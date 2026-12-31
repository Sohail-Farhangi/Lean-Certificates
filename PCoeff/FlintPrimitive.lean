module

public import PCoeff.FlintTouch
public import PCoeff.FlintChange
public import PCoeff.StrandInternal
public import PCoeff.StrandWin

/-! # Recovering the primitive test even at a nonterminal label -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed






variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Peak.Channeled
open PMix.Rauzy Return Defect Suspend Fabric
open scoped Matrix
variable {C : Channeled π} {x z : Fin k → ℝ} {s t : ℝ}

namespace Spot
variable {X Y : Spot C} {H : Block C.row C.L C.R 1}


open PMix.SectionMap

variable {f : Fin k → ℝ}

open PMix.Fixed.Clock Edge Traverse Traverse.Bank


open Prism.Hinge Prism.Hinge.Strand


variable {q : Rows (Fin k)} {w i : Fin k} {l : List (Arrow (Fin k))} {y : Fin k → ℝ}

open RankBand.Harbor Traverse.Region
variable {M N : List (Arrow (Fin k))} {b : Fin k → ℝ} {a : ℝ} {j : Fin k}


theorem power_wins (hr : Prism.Solitary C.row)
    (hz : z ∈ source C.row C.L) (hf : Wins H u x z f)
    (h : Walk C.row M q) (hw : Widths M (widthMap H x) y)
    (hn : Walk q N C.row) (hv : Widths N y b) (he : M++N = spell H)
    (hm : multiple q (undo M f) i)
    (hl : 2*|C.row.jump (widthMap H x) ⬝ᵥ f| < y i) :
    Wins H u x z (pole M i) := by
  have hne : pole M i ≠ pole (M++N) i := by
    rw [he]
    intro hp
    have hh := Prism.Hinge.Strand.short C.cut C.standard h hm hf.1 z hz i
    rw [hp,vertical (C.cut.loop H) C.standard.1] at hh
    exact lt_irrefl _ hh
  obtain ⟨r,L,Y,j,_,hL,hY,ht,hp,hy⟩ := Flint.touch h hw hn hv hne
  rw [hp]
  exact wins C.cut C.standard hr hL hY ht hz (Flint.change h C.standard.1 hL hp hm)
    (hl.trans_eq hy) hf

end Spot
end Peak.Channeled
end PMix.Fixed
