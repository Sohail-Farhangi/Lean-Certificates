module
public import Katznelson.ExamplePlan

/-! The first eight questions in Section 14, and the first and later occurrences of question four in Section 20. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Finset

open Routing

/-- Zero-based values of the first eight displayed questions. -/
theorem first_eight :
    ask 0 = 0 ∧ ask 1 = 1 ∧ ask 2 = 0 ∧ ask 3 = 2 ∧
    ask 4 = 0 ∧ ask 5 = 1 ∧ ask 6 = 0 ∧ ask 7 = 3 :=
  ⟨odd_multiple 0 0,odd_multiple 1 0,odd_multiple 0 1,odd_multiple 2 0,
    odd_multiple 0 2,odd_multiple 1 1,odd_multiple 0 3,odd_multiple 3 0⟩

def question (i : ℕ) := ask (i-1)+1

theorem printed_eight :
    [1,2,3,4,5,6,7,8].map question = [1,2,1,3,1,2,1,4] := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := first_eight
  norm_num [question,a,b,c,d,e,f,g,h]

theorem fourth :
    question 8 = 4 ∧ (∀ i : ℕ, 1 ≤ i → i < 8 → question i ≠ 4) ∧
    ∀ n, ∃ i > n, question i = 4 := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := first_eight
  refine ⟨congrArg (· + 1) h,?_,?_⟩
  · intro i h₁ h₂
    interval_cases i <;> norm_num [question,a,b,c,d,e,f,g]
  intro n
  obtain ⟨i,hi,hj⟩ := repeats 3 n
  exact ⟨i+1,by omega,by rw [question,Nat.add_sub_cancel,hj]⟩

end Katznelson.Examples
end
