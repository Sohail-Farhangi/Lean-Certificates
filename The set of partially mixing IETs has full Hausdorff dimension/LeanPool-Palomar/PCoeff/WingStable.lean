module

public import PCoeff.WingUniform
public import PCoeff.WingSign
public import PCoeff.ShiningTarget

/-! # Stability of a joined history under one central avoidance condition -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {p : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

open PMix.Lineage
variable {β c : ℝ} {x : Row S.base.dim}


theorem stable (h : W.Joined Y) (ht : 0 < T)
    (ha : Anchored Y x) (hc : 0 < c) (hb : 0 < β) (hg : Guarded Y x W.test.test.B c β)
    (Q : ℕ → ℕ) : Rear.Stable S.toChanneled S.base Y Q := by
  refine ⟨W.finite_range h,?_,W.uniform h (W.junction h ha hc hb hg),
    T/4,by positivity,W.ramp h ht Q⟩
  intro v hv hn
  exact W.uniform_sign h hv hn

theorem anchor_row (Y : ℤ → Box S) :
    Anchored Y (Rear.row S.toChanneled S.base Y 1) := by
  have : NeZero S.base.dim := ⟨by have := S.four; omega⟩
  intro l
  obtain ⟨t,ht,he⟩ := Rear.steps S.toChanneled S.base Y (1-l) l
  rw [sub_add_cancel] at he
  have hp (j) := mul_pos ht (Rear.pos S.toChanneled S.base Y (1-l) j)
  exact ⟨t • Rear.row S.toChanneled S.base Y (1-l),fun j ↦ (hp j).le,
    Finset.sum_pos (fun j _ ↦ hp j) Finset.univ_nonempty,by rw [smul_vecMul]; exact he.symm⟩

end Wings

end Thread

end PMix.Fixed
