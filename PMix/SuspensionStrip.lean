module

public import PMix.SuspensionDeck

/-! # Every orbit meets the strip -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set
variable {A : Type*} (R : RoofMap A)

theorem from_above (n : ℕ) {p : A × ℝ} (hp : 0 ≤ p.2) (hn : p.2 < n * R.lower) :
    ∃ a : ℤ, (R.deck ^ a) p ∈ R.strip := by
  induction n generalizing p with
  | zero => simp only [Nat.cast_zero,zero_mul] at hn; exact (not_lt_of_ge hp hn).elim
  | succ n ih =>
    by_cases ht : p.2 < R.roof p.1
    · exact ⟨0,by rw [zpow_zero]; exact ⟨hp,ht⟩⟩
    have hq : 0 ≤ (R.deck p).2 := sub_nonneg.mpr (le_of_not_gt ht)
    have hr : (R.deck p).2 < n * R.lower := by
      rw [Nat.cast_succ] at hn
      change p.2 - R.roof p.1 < _
      linarith [R.bound p.1]
    obtain ⟨a,ha⟩ := ih hq hr
    exact ⟨a+1,by rwa [R.deck_add,zpow_one]⟩

theorem above {p : A × ℝ} (hp : 0 ≤ p.2) : ∃ a : ℤ, (R.deck ^ a) p ∈ R.strip := by
  obtain ⟨n,hn⟩ := exists_nat_gt (p.2 / R.lower)
  exact R.from_above n hp ((div_lt_iff₀ R.pos).mp hn)

theorem from_below (n : ℕ) {p : A × ℝ} (hn : -p.2 < n * R.lower) :
    ∃ a : ℤ, (R.deck ^ a) p ∈ R.strip := by
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hn
    exact R.above (by linarith)
  | succ n ih =>
    have hr : -(R.deck.symm p).2 < n * R.lower := by
      rw [Nat.cast_succ] at hn
      change -(p.2 + R.roof (R.base.symm p.1)) < _
      linarith [R.bound (R.base.symm p.1)]
    obtain ⟨a,ha⟩ := ih hr
    exact ⟨a + (-1),by rw [R.deck_add,zpow_neg,zpow_one]; exact ha⟩

theorem has_rep (p : A × ℝ) : ∃ a : ℤ, (R.deck ^ a) p ∈ R.strip := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-p.2 / R.lower)
  exact R.from_below n ((div_lt_iff₀ R.pos).mp hn)

def exponent (p : A × ℝ) : ℤ := (R.has_rep p).choose

theorem exp_spec (p : A × ℝ) : (R.deck ^ R.exponent p) p ∈ R.strip :=
  (R.has_rep p).choose_spec

theorem exp_eq (p : A × ℝ) {a : ℤ} (ha : (R.deck ^ a) p ∈ R.strip) :
    R.exponent p = a := R.unique_index p (R.exp_spec p) ha

theorem exp_zero {p : A × ℝ} (hp : p ∈ R.strip) : R.exponent p = 0 :=
  R.unique hp (R.exp_spec p)

theorem exp_shift (p : A × ℝ) (b : ℤ) :
    R.exponent ((R.deck ^ b) p) = R.exponent p - b :=
  R.exp_eq _ (by rw [← R.deck_add,sub_add_cancel]; exact R.exp_spec p)

end PMix.RoofMap
