module
public import Katznelson.PlateLimit

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {P n U : ℕ} {ε : ℝ}

theorem length_choice (hp : 100000*((n:ℝ)+1)*(2*U+4)/ε < P) (hε : 0 < ε)
    (hε' : ε ≤ 1) : ∃ C : ℕ, 0 < C ∧ 2*((U:ℝ)+1)+1 ≤ ε*C ∧ 100000*(n+1)*C < P := by
  let a : ℝ := (2*((U:ℝ)+1)+1)/ε
  let C := ⌊a⌋₊+1
  have ha : 0 < a := by unfold a; positivity
  have hh : a < C := by simpa only [C,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one a
  have hc : (C:ℝ) ≤ a+1 := by
    simp only [C,Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.floor_le ha.le) le_rfl
  refine ⟨C,Nat.succ_pos _,?_,?_⟩
  · rw [mul_comm ε]; exact ((div_lt_iff₀ hε).mp hh).le
  have ht : (C:ℝ) ≤ (2*U+4)/ε := by
    refine hc.trans ?_
    rw [le_div_iff₀ hε,add_mul,one_mul]
    unfold a
    rw [div_mul_cancel₀ _ hε.ne']
    linarith
  have hj := mul_le_mul_of_nonneg_left ht (show 0 ≤ (100000:ℝ)*(n+1) by positivity)
  rw [← mul_div_assoc] at hj
  exact_mod_cast (hj.trans_lt hp)

end Katznelson.FiniteRotation.Table
end
