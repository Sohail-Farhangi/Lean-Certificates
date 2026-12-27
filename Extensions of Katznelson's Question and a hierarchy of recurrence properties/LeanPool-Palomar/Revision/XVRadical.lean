module
public import Revision.XVDen

/-! A rational value whose square is an integer divisible by the squared modulus has integral root divisible by that modulus. -/
@[expose] public section
noncomputable section
namespace Katznelson.Layers
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions RightGroup Filter

theorem square_test {d m : ℕ} (hd : 0 < d) {x : ℚ} {a b : ℤ}
    (ha : (d:ℚ)*x = a) (hb : x^2 = (b:ℚ)) (h : (m:ℤ)^2 ∣ b) :
    ∃ c : ℤ, x = c ∧ (m:ℤ) ∣ c := by
  have h' : a^2 = (d:ℤ)^2 * b := by
    have e : (a:ℚ)^2 = (d:ℚ)^2*(b:ℚ) := by rw [← ha,mul_pow,hb]
    exact_mod_cast e
  have e : (d:ℤ)*(m:ℤ) ∣ a := by
    apply (Int.pow_dvd_pow_iff (n:=2) (by decide)).mp
    rw [h',mul_pow]
    exact mul_dvd_mul_left _ h
  obtain ⟨v,rfl⟩ := e
  refine ⟨m*v,?_,dvd_mul_right _ _⟩
  apply mul_left_cancel₀ (show (d:ℚ) ≠ 0 by positivity)
  rw [ha,mul_assoc]
  push_cast
  rfl

end Katznelson.Layers
end
