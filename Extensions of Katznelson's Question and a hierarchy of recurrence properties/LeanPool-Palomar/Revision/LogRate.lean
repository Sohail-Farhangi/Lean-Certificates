module
public import Revision.Mean
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

/-! Counting choices for one short block costs arbitrarily little per site. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


theorem small_rate (c : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → ∀ a : ℕ, a ≤ c^n →
      ENNReal.log (a : ENNReal) / ↑(n*k : ℕ) < (ε:EReal) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (Real.log (↑(c+1 : ℕ)) / ε))
  obtain ⟨hp,hk⟩ := max_lt_iff.mp hk
  have hp' : 0 < k := by exact_mod_cast hp
  refine ⟨k,hp',fun n hn a ha => ?_⟩
  have hb : a ≤ (c+1)^n := ha.trans (Nat.pow_le_pow_left (Nat.le_succ _) n)
  have hc : (a : ENNReal) ≤ (↑(c+1 : ℕ):ENNReal)^n := by exact_mod_cast hb
  have hh := EReal.monotone_div_right_of_nonneg
    (show 0 ≤ (↑(n*k : ℕ) : EReal) by positivity) (ENNReal.log_le_log hc)
  apply hh.trans_lt
  have hz : 0 < ((↑(c+1 : ℕ)):ℝ) := by positivity
  change ENNReal.log ((↑(c+1 : ℕ):ENNReal)^n) / ↑(n*k : ℕ) < (ε:EReal)
  rw [ENNReal.log_pow,← ENNReal.ofReal_natCast,ENNReal.log_ofReal_of_pos hz,
    ← EReal.coe_natCast (n:=n),← EReal.coe_mul,← EReal.coe_natCast,← EReal.coe_div,EReal.coe_lt_coe_iff]
  rw [div_lt_iff₀ (by positivity),Nat.cast_mul,mul_left_comm,mul_comm ε]
  exact mul_lt_mul_of_pos_left ((div_lt_iff₀ he).mp hk) (by positivity)

end Katznelson.ZeroCase
end
