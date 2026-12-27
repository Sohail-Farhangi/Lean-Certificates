module
public import Revision.XDKExpand

/-! The literal, unscaled skew shift and character in §1.4. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Skew
open Finset
open Set Filter Topology Function
open TopologicalSpace

theorem character (s : ℕ) :
    ∃ c : Fin (s+1) → ℤ, ∀ (α : ℝ) (n : ℕ),
      (∑ j, c j • (skewShift (s+1) α)^[n] 0 j) =
          (↑((n:ℝ)^(s+1)*α) : UnitAddCircle) := by
  obtain ⟨c,h⟩ := expand_power s
  refine ⟨c, fun α n => ?_⟩
  calc
    _ = (∑ j, c j * (n.choose (j.val+1) : ℤ)) • (↑α : UnitAddCircle) := by
      simp only [sum_smul, mul_smul, natCast_zsmul, binomial_torus]
    _ = _ := by rw [← h, ← AddCircle.coe_zsmul, zsmul_eq_mul]; push_cast; rfl

theorem misses_origin (s : ℕ) :
    ∃ V : Set (Torus (s+1)), IsOpen V ∧ (0:Torus (s+1)) ∈ V ∧
      ∀ α : ℝ, ∀ n ∈ band (s+1) α, (skewShift (s+1) α)^[n] 0 ∉ V := by
  obtain ⟨c,h⟩ := character s
  refine ⟨{x | ‖∑ j, c j • x j‖ < (1:ℝ)/4},
    isOpen_lt (Continuous.norm (by fun_prop)) continuous_const, ?_, ?_⟩
  · simp
  intro α n hn
  exact not_lt.mpr ((h α n).symm ▸ hn.2 : (1:ℝ)/4 ≤ ‖∑ j, c j • (skewShift (s+1) α)^[n] 0 j‖)

end Katznelson.Steps.Skew
end
