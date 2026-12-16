module
public import Katznelson.RouteDiv

/-! The block lengths grow at least geometrically and the one-step exception ratios tend to zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit
variable {S : Set Profile} {P : Plan S} {A : Fleet}
namespace Deck
variable (E : Deck) (A : Fleet)

open Filter Topology

theorem growth (i : ℕ) : 2^i ≤ E.D A i := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    rw [pow_succ,D]
    apply Nat.mul_le_mul ih
    exact ((lower i).trans (v_large i)).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (q_pos A i) (E.positive i)))

theorem weight {i n : ℕ} (h : 2^i ≤ n) : (n:ℝ≥0∞)⁻¹ ≤ testWeight i := by
  rw [testWeight,← ENNReal.inv_pow]
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast h)

theorem series : ∑' i, (E.D A i:ℝ≥0∞)⁻¹ ≠ ∞ := by
  refine ne_of_lt ((ENNReal.tsum_le_tsum (fun i => weight (E.growth A i))).trans_lt ?_)
  unfold testWeight
  rw [ENNReal.tsum_geometric_two]
  norm_num

theorem rare : Tendsto (fun i => (1:ℝ≥0∞)/V i) atTop (𝓝 0) := by
  have ht : Tendsto testWeight atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [ENNReal.inv_lt_one]; norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun _ => bot_le
  intro i
  change 1/(V i:ℝ≥0∞) ≤ testWeight i
  rw [ENNReal.div_eq_inv_mul, mul_one]
  exact weight ((Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
    (show i ≤ i+5 by omega)).trans (v_large i))

end Deck

end Katznelson.Routing
end
