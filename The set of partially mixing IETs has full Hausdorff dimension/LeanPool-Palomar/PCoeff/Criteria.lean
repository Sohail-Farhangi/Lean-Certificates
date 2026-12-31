module

public import PCoeff.Growth

/-! # Finite certificates on either side of the pressure root -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

open Real
variable {L H : ℕ → ℝ} {C : ℝ} (h : Bracket L H C)
include h


theorem Bracket.positive : 0 < value L ↔ ∃ n : ℕ, 0 < n ∧ 1 < L n := by
  constructor
  · intro hp
    obtain ⟨n,hn,hr⟩ := ((eventually_gt_atTop 0).and
      (h.growth.1.eventually (lt_mem_nhds hp))).exists
    have hx : 0 < log (L n) / (n:ℝ) := hr
    exact ⟨n,hn,(Real.log_pos_iff (h.pos n).le).mp (by
      rw [lt_div_iff₀ (by positivity : (0:ℝ)<n),zero_mul] at hx
      exact hx)⟩
  rintro ⟨n,hn,ht⟩
  exact (div_pos (Real.log_pos ht) (Nat.cast_pos.mpr hn)).trans_le (h.lower_rate hn)

theorem Bracket.negative : value L < 0 ↔ ∃ n : ℕ, 0 < n ∧ H n < 1 := by
  constructor
  · intro hp
    obtain ⟨n,hn,hr⟩ := ((eventually_gt_atTop 0).and
      (h.growth.2.eventually (gt_mem_nhds hp))).exists
    refine ⟨n,hn,?_⟩
    by_contra! hf
    exact (not_lt_of_ge (div_nonneg (Real.log_nonneg hf) (Nat.cast_nonneg n))) hr
  rintro ⟨n,hn,ht⟩
  exact (h.upper_rate hn).trans_lt
    (div_neg_of_neg_of_pos (Real.log_neg (h.high n) ht) (Nat.cast_pos.mpr hn))

end Pressure
end PMix.Fixed
