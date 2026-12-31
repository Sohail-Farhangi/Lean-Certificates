module

public import PCoeff.IncidenceStep

/-! # Uniform tails for the positive samples -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Incidence
open Metric Radial
open scoped Classical
variable {k : ℕ} {x y z v w : Space k} {f g : Space k →L[ℝ] ℝ}
  {a b c d r s t u C D K L M R S U V ε : ℝ}
  {μ ν : Measure (Space k)} {E F X Y : Set (Space k)}

variable {B : Kernel k}

variable {i j m n : ℕ}


theorem tail_zero (c : ℝ) : Tendsto (fun n : ℕ ↦ c * shrink^n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one shrink_pos.le shrink_lt).const_mul c

theorem telescope {F : ℕ → ℝ} (hC : 0 ≤ C)
    (h : ∀ j, |F j - F (j+1)| ≤ C * shrink^j - C * shrink^(j+1))
    (hm : n ≤ m) : |F n - F m| ≤ C * shrink^n := by
  suffices |F n - F m| ≤ C * shrink^n - C * shrink^m from
    this.trans (sub_le_self _ (mul_nonneg hC (pow_pos shrink_pos _).le))
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [← sub_add_sub_cancel (F n) (F j) (F (j+1))]
    exact ((abs_add_le ..).trans (add_le_add ih (h j))).trans_eq (sub_add_sub_cancel _ _ _)

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Scale.tail (h : Scale D ε R) (hx : Cloud μ X D ε R) (hy : Cloud ν Y D ε R)
    (hb : Active B X M) (hm : n ≤ m) :
    |mass μ ν B (width n) - mass μ ν B (width m)| ≤ tailCost k D R M * shrink^n := by
  apply telescope (F := fun j ↦ mass μ ν B (width j))
    (h.cost_nn k ((norm_nonneg B).trans hb.1)) _ hm
  intro j
  rw [← step_cost]
  exact h.step hx hy hb _

end Incidence

end PMix.Fixed
