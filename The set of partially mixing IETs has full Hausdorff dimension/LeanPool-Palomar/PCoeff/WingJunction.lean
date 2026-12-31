module

public import PCoeff.WingGuard

/-! # Exponential slack for the central avoidance estimate -/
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


def Junction (Y : ℤ → Box S) : Prop :=
  ∃ (r : ℕ) (a η : ℝ), 0 < r ∧ 0 < a ∧ 0 < η ∧
    ∀ᶠ m : ℕ in atTop, ∀ (H : ℕ → Row S.base.dim) (b : ℕ),
      Trail Y (1-((r*m:ℕ):ℤ)) H b (r*m+m) →
      ∀ t : ℝ, exp (-(a*m)) ≤ |t| * total (H (b+r*m)) →
      |t| * total (H (b+r*m)) ≤ exp (a*m) →
        a*m < ((hits H η t (b+r*m) m).card:ℝ)

theorem beat (D : ℝ) (hb : ρ < β) :
    ∀ᶠ m : ℕ in atTop, D * exp (ρ*m) < exp (β*m) := by
  have he := (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hb))).eventually
    (eventually_gt_atTop D)
  filter_upwards [he] with m hm
  change D < exp ((β-ρ)*m) at hm
  apply (mul_lt_mul_of_pos_right hm (Real.exp_pos _)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

theorem exists_step_radius (B : ℝ) (hb : 2 ≤ B) :
    ∃ η : ℝ, 0 < η ∧ η + B*η < 1 := by
  have hp : 0 < 1+B := by linarith
  refine ⟨(1+B)⁻¹/2,by positivity,?_⟩
  rw [← one_add_mul,← mul_div_assoc,mul_inv_cancel₀ hp.ne']
  norm_num

end Wings

end Thread

end PMix.Fixed
