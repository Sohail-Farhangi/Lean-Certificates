module

public import PMix.Delayed
public import PMix.Annulus
public import PMix.Rare

/-! # Initial delay and the exponential frequency cutoff -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Filter Real
namespace PMix.Window

theorem delay_cut {c : ℝ} (hc : 0 < c) :
    ∃ a : ℝ, 0 < a ∧ a ≤ c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ r : ℕ, (r:ℝ) ≤ c*n ∧ 1 ≤ exp (-a*n) * 2^r := by
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  let a := min c (c * log 2 / 2)
  refine ⟨a,lt_min hc (by positivity),min_le_left _ _,?_⟩
  have he : ∀ᶠ n : ℕ in atTop, 2/c ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [he] with n hn
  let x := c*n/2
  refine ⟨⌈x⌉₊,?_,?_⟩
  · apply (Nat.ceil_lt_add_one (show 0 ≤ x by unfold x; positivity)).le.trans
    unfold x
    linarith only [(div_le_iff₀ hc).mp hn]
  · rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul,← exp_add]
    apply Real.one_le_exp
    have hx := mul_le_mul_of_nonneg_right (Nat.le_ceil x) hl.le
    have ha := mul_le_mul_of_nonneg_right (show a ≤ c * log 2 / 2 from min_le_right _ _)
      (Nat.cast_nonneg n)
    dsimp only [x] at hx ⊢
    linarith only [hx,ha]

end PMix.Window
