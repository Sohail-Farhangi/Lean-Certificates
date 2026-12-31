module

public import PMix.Avoidance
public import Mathlib.Tactic.Ring

/-! # From conditional window estimates to an infinite flow
Here p l is the conditional failure bound for windows of length l+1.
The free and forced symbol laws may vary with the whole past.
-/
@[expose] public section
noncomputable section

namespace PMix.Tree.Avoidance
open Finset

variable {A : Type*} [Fintype A] (D : Avoidance A)

def inflate (E : ℝ) (hE : 0 ≤ E) : Avoidance A where
  W w := E^w.length * D.W w
  W_nil := by simp [D.W_nil]
  nonneg w := mul_nonneg (pow_nonneg hE _) (D.nonneg w)
  bad := D.bad

theorem inflate_future (E : ℝ) (hE : 0 ≤ E) (j : ℕ) (w : List A) (r : ℕ) :
    (D.inflate E hE).future j w r = E^(w.length + r) * D.future j w r := by
  induction r generalizing w with
  | zero =>
    rw [future, future]
    by_cases h : D.bad j w
    · have h' : (D.inflate E hE).bad j w := h
      rw [ite_eq_left h', ite_eq_left h]
      rfl
    · have h' : ¬ (D.inflate E hE).bad j w := h
      rw [ite_eq_right h', ite_eq_right h, mul_zero]
  | succ r ih =>
    rw [future, future, mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    congr 2
    omega

/-- The conditional estimate is expressed without division, so even a prefix
of probability zero creates no exceptional case. -/
theorem budget_of_conditional
    (hD : ∀ w, (∑ a : A, D.W (w ++ [a])) = D.W w)
    {E : ℝ} (hE : 0 ≤ E) (p : ℕ → ℝ)
    (hp : ∀ N, ∑ l ∈ range (N+1), E^(l+1) * p l ≤ E - 1)
    (hcond : ∀ w : List A, ∀ l, D.future w.length w (l+1) ≤ p l * D.W w) :
    (D.inflate E hE).Budget := by
  intro w N
  have hw : 0 ≤ E^w.length * D.W w := mul_nonneg (pow_nonneg hE _) (D.nonneg w)
  have H : ∑ l ∈ range (N+1), (D.inflate E hE).future w.length w (l+1) ≤
      (E-1) * (E^w.length * D.W w) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hp N) hw)
    rw [sum_mul]
    refine sum_le_sum fun l _ ↦ ?_
    rw [inflate_future]
    refine (mul_le_mul_of_nonneg_left (hcond w l) (pow_nonneg hE _)).trans_eq ?_
    rw [pow_add]
    ring
  refine (add_le_add_right H _).trans ?_
  simp only [inflate, List.length_append, List.length_cons, List.length_nil, zero_add,
    ← mul_sum, hD, pow_succ]
  exact le_of_eq (by ring)

end PMix.Tree.Avoidance
