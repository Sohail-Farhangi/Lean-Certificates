module

public import PCoeff.LoomAbove

/-! # A primitive comparison cannot cross a terminal strip on any solitary class -/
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

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {Y : Fin k → ℝ} {e : Arrow (Fin k)}

def Start (p : Rows (Fin k)) :=
  ∃ (r : Rows (Fin k)) (z : Fin k → ℝ), Standard r ∧ Solitary r ∧ Reach r p ∧
    ∀ i, 0 < height r z i

theorem reflected (he : Step p e r) (h : Walk r l q) (hp : p.Valid) (hf : Start p)
    (hs : WidthStep e x Y) (hw : Widths l Y X) (hj : q.jump X w = -d)
    (hd : 0 < d) (hl : 2*d < X w)
    (ha : a ∈ off e x Y) (hg : a ∈ good p x (product ℝ (e::l) *ᵥ Pi.single w 1) (-d)) :
    a + stepShift p e x ∈ good p x (product ℝ (e::l) *ᵥ Pi.single w 1) (-d) := by
  have H := he.cuts hp hs
  by_cases hh : position (p.winning e.side) x e.winner + |-d| ≤ a
  · exact (switched_after hp H hs ha hh).mp hg
  rw [abs_neg,abs_of_nonneg hd.le] at hh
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

end Thread

end Hinge

end Prism
end PMix.Fixed
