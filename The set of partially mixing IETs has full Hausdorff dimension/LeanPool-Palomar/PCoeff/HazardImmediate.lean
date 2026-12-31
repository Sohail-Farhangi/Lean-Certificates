module

public import PCoeff.HazardNarrow
public import PCoeff.HazardCharge

/-! # The immediate narrow-win contribution fits the logarithmic allowance -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
namespace Hazard
open PMix.Rauzy Matrix Speed
open scoped Matrix Classical
variable {k N : ℕ} {x y z v : Fin k → ℝ} {p q r : Rows (Fin k)}
  {i j w : Fin k} {e f : Arrow (Fin k)} {l b : List (Arrow (Fin k))}
  {B D R a u δ ε : ℝ}


theorem step_bound (hx : Tall x) (he : Step p e q) (hd : 0 ≤ δ) :
    weight (gain e.winner e.loser x) (narrow e.winner e.loser δ) ≤ δ * bill x e := by
  apply (narrow_bound (hx.after_gain _ _) _ _ hd).trans
  rw [gain_other _ _ he.1,gain_self]
  exact mul_le_mul_of_nonneg_left (bill_one hx e) hd

theorem weight_union (hx : Tall x) (E F : Set (Fin k → ℝ)) :
    weight x (E ∪ F) ≤ weight x E + weight x F := by
  rw [weight,weight,weight,← mul_add,inter_union_distrib_left]
  exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) hx.prod_pos.le

end Hazard
end Prism
end PMix.Fixed
