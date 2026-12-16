module
public import Katznelson.Stretch

/-! Build one long period of the first input. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

def UniformTest (d : ℕ) (η : ℝ) (S : Set ℤ) :=
  ∀ x : Target d, ∃ a ∈ S, ∀ i, ‖a • x i‖ < η

theorem multiple_large (T : ℕ) (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℕ, 0 < D ∧ T ∣ D ∧ (T:ℝ) ≤ ρ*D := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ρ)
  have hp : 0 < j := by exact_mod_cast (show (0:ℝ) < j from lt_trans (by positivity) hj)
  refine ⟨T*j,by positivity,dvd_mul_right _ _,?_⟩
  rw [Nat.cast_mul,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity)
    (by rw [mul_comm]; exact ((div_lt_iff₀ hρ).mp hj).le)

end Katznelson.Tower
end
