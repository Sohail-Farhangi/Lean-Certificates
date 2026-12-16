module
public import Katznelson.RouteFrame

/-! The exact independence bounds for the roles have finite total cost. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

def η (i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2/(q i:ℝ) + 1/((q i - 1:ℕ):ℝ))

theorem small (i : ℕ) : η i ≤ testWeight i := by
  have h : 2 ≤ q i := lower i
  have hq : (q i:ℝ) = 2^i*32 := by
    simp [q,pow_add]
  have h₀ : (2:ℝ) ≤ q i := by exact_mod_cast h
  have h₁ : ((q i-1:ℕ):ℝ) = q i - 1 := Nat.cast_sub (by omega) |>.trans (by norm_num)
  have h₂ : (0:ℝ) < q i-1 := by linarith
  have h₃ : (1:ℝ)/(q i-1) ≤ 2/(q i:ℝ) := by
    rw [div_le_div_iff₀ h₂ (by linarith)]
    linarith
  have h₄ : (2:ℝ)/(q i:ℝ)+2/(q i:ℝ) ≤ (2⁻¹:ℝ)^i := by
    rw [hq,inv_pow,← one_div]
    field_simp
    norm_num
  unfold η testWeight
  rw [h₁]
  refine (ENNReal.ofReal_le_ofReal ((add_le_add le_rfl h₃).trans h₄)).trans ?_
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem total : ∑' i, η i ≠ ∞ := by
  exact ne_of_lt ((ENNReal.tsum_le_tsum small).trans_lt
    (by unfold testWeight; rw [ENNReal.tsum_geometric_two]; norm_num))

end Katznelson.Routing
end
