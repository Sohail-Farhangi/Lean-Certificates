module

public import PCoeff.WingCompare

/-! # Transferring a fixed band across a controlled shift -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

variable {H : ℕ → Row S.base.dim} {o b e d a l : ℕ} {t B η : ℝ}

open PMix.Window.Gate
variable {x y z : Row S.base.dim} {c V β : ℝ}


theorem Trail.adjust (hh : Trail Y s H b d) (hv : 1 ≤ V)
    (hs : ∀ (i : ℤ) (m : ℕ), Stretch (V^m) (prod Y i m))
    (hj : j ≤ d) (he : e ≤ d) (hg : j ≤ e+l) (hf : e ≤ j+l)
    (hb : 2 ≤ B) (hl : 2*B * V^l ≤ exp ρ) (ht : t ∈ band B (H (b+j))) :
    exp (-ρ) ≤ |t| * total (H (b+e)) ∧ |t| * total (H (b+e)) ≤ exp ρ := by
  have hp : 0 < 2 * B := by linarith
  have hu := (hh.span (e := e) (l := 0) (by omega)).pos
  have ha := zero_lt_one.trans_le hv
  constructor
  · rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm _ (exp ρ)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hl (by positivity))
    rw [mul_assoc (2*B),mul_left_comm (V^l)]
    exact ((div_le_iff₀' hp).mp ht.1).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hh.compare hv hs hj he hg) (abs_nonneg t)) hp.le)
  · apply (mul_le_mul_of_nonneg_left (hh.compare hv hs he hj hf) (abs_nonneg t)).trans
    rw [mul_left_comm]
    apply le_trans _ hl
    rw [mul_comm (2*B)]
    exact mul_le_mul_of_nonneg_left (ht.2.trans (by linarith)) (by positivity)

end Wings

end Thread

end PMix.Fixed
