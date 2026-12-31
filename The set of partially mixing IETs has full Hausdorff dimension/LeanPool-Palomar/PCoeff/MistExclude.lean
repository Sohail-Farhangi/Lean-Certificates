module

public import PCoeff.StrandMove

/-! # A primitive match cannot occupy the narrow part of the removed tail -/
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
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

theorem excluded (he : Step p e r) (h : Walk r l q) (hp : p.Valid) (hf : Start p)
    (hs : WidthStep e x Y) (hw : Widths l Y X) (hj : q.jump X w = -d)
    (hd : 0 < d) (hl : 2*d < X w)
    (ha : a ∈ off e x Y) (hh : a < position (p.winning e.side) x e.winner + d) :
    a ∉ good p x (product ℝ (e::l) *ᵥ Pi.single w 1) (-d) := by
  intro hg
  have H := he.cuts hp hs
  have hm := hg.2.2
  rw [first,last,max_eq_right (neg_nonpos.mpr hd.le),sub_zero,neg_neg,max_eq_left hd.le] at hm
  obtain ⟨U,hU,hu,hu'⟩ := hm
  obtain ⟨r₀,z₀,hr₀,hsol,hreach,hz₀⟩ := hf
  have ht : ∑ i, X i ≤ a :=
    (Finset.sum_le_sum fun i _ ↦ width_mono hw i).trans ha.1
  have hv := above hr₀ hsol hreach hz₀ (.cons he h) ⟨Y,hs,hw⟩ hj hd hl ht hU hu hu'
  have hc := clear_tower (.cons he h) hp hs.1 ⟨Y,hs,hw⟩ hj hd.le hl hu hv
  have hh' := cross he hp hs hu hU hc ha (by linarith)
  rw [hv] at hh'
  exact False.elim (hh' (narrow_tie he h hw (by linarith only [H.win_tail,ha.1,hh,hd,hl])))

end Strand

end Hinge

end Prism
end PMix.Fixed
