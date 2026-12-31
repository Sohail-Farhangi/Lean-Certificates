module

public import PCoeff.RankThin
public import PCoeff.RankCross
public import PCoeff.PrismRank

/-! # No match in the exposed part of a terminal exchange -/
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

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}

variable {X Y : Fin k → ℝ}

variable {e : Arrow (Fin k)}


theorem reflected (he : Step p e r) (h : Walk r l q) (hp : p.Valid) (hf : Faithful p)
    (hs : WidthStep e x Y) (hw : Widths l Y X) (hj : q.jump X w = -d)
    (hd : 0 ≤ d) (hl : 2*d < X w)
    (ha : a ∈ off e x Y) (hg : a ∈ good p x (product ℝ (e::l) *ᵥ Pi.single w 1) (-d)) :
    a + stepShift p e x ∈ good p x (product ℝ (e::l) *ᵥ Pi.single w 1) (-d) := by
  have H := he.cuts hp hs
  by_cases hh : position (p.winning e.side) x e.winner + |-d| ≤ a
  · exact (switched_after hp H hs ha hh).mp hg
  rw [abs_neg,abs_of_nonneg hd] at hh
  have hm := hg.2.2
  rw [first,last,max_eq_right (neg_nonpos.mpr hd),sub_zero,neg_neg,max_eq_left hd] at hm
  obtain ⟨U,hU,hu,hu'⟩ := hm
  have hv := sub_eq_zero.mp (hf _ hu')
  have hc := clear_tower (.cons he h) hp hs.1 ⟨Y,hs,hw⟩ hj hd hl hu hv
  have hh' := cross he hp hs hu hU hc ha (by linarith)
  rw [hv] at hh'
  exact False.elim (hh' (narrow_tie he h hw (by linarith only [H.win_tail,ha.1,hh,hd,hl])))

end Rank

end Hinge

end Prism
end PMix.Fixed
