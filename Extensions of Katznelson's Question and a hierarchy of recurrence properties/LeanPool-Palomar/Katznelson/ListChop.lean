module
public import Katznelson.ListDistance

/-! Splitting at a pivot without commuting any two quaternion factors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

variable {k n : ℕ}

/-- Omit all factors through the pivot k. -/
def after (k n : ℕ) (f : ℕ → Spin) :=
  chain n (fun i => if k < i then f i else 1)

theorem chain_eq (f g : ℕ → Spin) (h : ∀ i < n, f i = g i) :
    chain n f = chain n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem after_eq (f g : ℕ → Spin) (h : ∀ i, k < i → i < n → f i = g i) :
    after k n f = after k n g := by
  apply chain_eq
  intro i hi
  split
  · rw [h i (by assumption) hi]
  rfl

theorem chop (f : ℕ → Spin) (hk : k < n) :
    chain n f = chain k f * (f k * after k n f) := by
  unfold after
  induction n with
  | zero => omega
  | succ n ih =>
    rw [chain,chain]
    by_cases he : k = n
    · subst n
      have one (m : ℕ) (h : m ≤ k) :
          chain m (fun i => if k < i then f i else 1) = 1 := by
        induction m with
        | zero => rfl
        | succ m hi => rw [chain,hi (by omega),ite_eq_right (show ¬ k < m by omega),one_mul]
      rw [one k le_rfl,ite_eq_right (lt_irrefl _),one_mul,mul_one]
    rw [ih (by omega),ite_eq_left (show k < n by omega)]
    simp only [mul_assoc]

theorem pieces {B : Type} [AddCommMonoid B] (f : ℕ → B) (hk : k < n) :
    ∑ i ∈ range n, f i = (∑ i ∈ range k, f i) + f k + ∑ i ∈ Ico (k+1) n, f i := by
  rw [← sum_range_succ, sum_range_add_sum_Ico _ (by omega : k+1 ≤ n)]

end Katznelson.Refresh
end
