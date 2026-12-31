module

public import PCoeff.WingJunction

/-! # Choosing a longer test window to absorb short overlaps -/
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


theorem enlarge (d : ℕ) (ha : 0 < ρ) (hv : 1 ≤ V) (B : ℝ) :
    ∃ D : ℕ, 0 < D ∧ (d:ℝ)+1 ≤ ρ*D ∧
    ∀ᶠ m : ℕ in atTop, 2*B * V^(d*m) ≤ exp (ρ*((D*m:ℕ):ℝ)) := by
  have hp := Real.log_nonneg hv
  obtain ⟨D,hD⟩ := exists_nat_gt (((d:ℝ)+1 + Real.log V*d) / ρ)
  rw [div_lt_iff₀ ha,mul_comm (D:ℝ)] at hD
  have h₁ : (d:ℝ)+1 < ρ*D := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hD
  have h₂ : Real.log V*d < ρ*D := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hD
  refine ⟨D,?_,h₁.le,?_⟩
  · by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,Nat.cast_zero,mul_zero] at h₁
    linarith [Nat.cast_nonneg (α := ℝ) d]
  filter_upwards [beat (2*B) h₂] with m hm
  rw [mul_assoc (Real.log V),← Nat.cast_mul,mul_comm (Real.log V),Real.exp_nat_mul,
    Real.exp_log (zero_lt_one.trans_le hv)] at hm
  rw [Nat.cast_mul,← mul_assoc ρ]
  exact hm.le

end Wings

end Thread

end PMix.Fixed
