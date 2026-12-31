module

public import PCoeff.PressureBound

/-! # Mass of width cylinders contained in a single ball -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}

variable (M : Margin r A J a)


def Cut.cost : ℝ := (1+coneNormalCost C.br.base)*2^(k-1)

theorem Cut.cost_pos : 0 < C.cost := by
  have hp := coneNormalCost_pos C.base_pos
  unfold cost
  positivity

theorem tileBall (E : Set (Block r A J n)) (x : Space k) (R : ℝ) (hR : 0 < R)
    (h : ∀ w ∈ E, ∀ y ∈ tile w, ‖y-x‖ ≤ R) :
    (gauge C M).mass E k ≤ C.cost * R^(k-1) := by
  have hp := coneNormalCost_pos C.base_pos
  have hk : 1 ≤ k := le_trans (by decide : 1≤2) C.rank
  rw [Cut.cost,mul_assoc,← mul_pow]
  by_cases hr : 2*R < 1
  · have hv := coneNormal_hvol C.base_pos hk x (2*R) (by positivity) hr
    rw [show (k:ℝ)-1 = ((k-1:ℕ):ℝ) by rw [Nat.cast_sub hk,Nat.cast_one],
      Real.rpow_natCast] at hv
    refine (pressureBound C M E (Metric.ball x (2*R)) (fun w hw y hy ↦ ?_)).trans ?_
    · rw [Metric.mem_ball,dist_eq_norm]
      exact (h w hw y hy).trans_lt (by linarith)
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans ?_
    rw [ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine (pressureBound C M E C.br.base (fun w _ ↦ C.contained w)).trans ?_
  rw [coneNormal_base C.base_pos]
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hp.le)
    (one_le_pow₀ (le_of_not_gt hr))

end Return

end PMix.Fixed
