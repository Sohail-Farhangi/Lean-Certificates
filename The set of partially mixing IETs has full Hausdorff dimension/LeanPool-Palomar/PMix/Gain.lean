module

public import PMix.Rauzy
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Uniformly positive heights, and the transition weights -/
@[expose] public section
noncomputable section
open Finset Matrix
open scoped Matrix
namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α]

def Tall (x : α → ℝ) : Prop := ∀ i, 1 ≤ x i

def gain (a b : α) (x : α → ℝ) (i : α) := x i + if i = b then x a else 0

def odds (a b : α) (x : α → ℝ) := x b / (x b + x a)

variable {x : α → ℝ} {a b : α} {M : ℝ}

omit [DecidableEq α] in
theorem Tall.pos (h : Tall x) (i : α) : 0 < x i := lt_of_lt_of_le zero_lt_one (h i)

omit [DecidableEq α] in
theorem Tall.odds_pos (h : Tall x) (a b : α) : 0 < odds a b x :=
  div_pos (h.pos b) (add_pos (h.pos _) (h.pos _))

omit [DecidableEq α] in
theorem Tall.odds_add (h : Tall x) (a b : α) : odds a b x + odds b a x = 1 := by
  rw [odds,odds, add_comm (x a),← add_div, div_self (add_pos (h.pos _) (h.pos _)).ne']

@[simp] theorem gain_self (x : α → ℝ) (a b : α) : gain a b x b = x b + x a := by
  simp [gain]

theorem gain_other (x : α → ℝ) (a : α) {i : α} (h : i ≠ b) : gain a b x i = x i := by
  simp [gain,h]

theorem Tall.le_gain (h : Tall x) (a b i : α) : x i ≤ gain a b x i := by
  unfold gain
  split
  · exact le_add_of_nonneg_right (h.pos a).le
  · exact le_add_of_nonneg_right le_rfl

theorem Tall.after_gain (h : Tall x) (a b : α) : Tall (PMix.Rauzy.gain a b x) :=
  fun i ↦ (h i).trans (h.le_gain a b i)

theorem gain_bound (hm : ∀ i, x i ≤ M) (a b i : α) (hM : 0 ≤ M) :
    gain a b x i ≤ 2 * M := by
  unfold gain
  split <;> linarith [hm i,hm a]

variable [Fintype α]

theorem gain_sum (x : α → ℝ) (a b : α) :
    ∑ i, gain a b x i = (∑ i, x i) + x a := by simp [gain,sum_add_distrib]

theorem gain_matrix (e : Arrow α) (x : α → ℝ) :
    x ᵥ* e.matrix ℝ = gain e.winner e.loser x := by
  funext i
  simp only [Arrow.matrix, Matrix.transvection, Matrix.vecMul_add, Matrix.vecMul_one,
    Pi.add_apply,gain, add_right_inj]
  by_cases h : i = e.loser
  · subst i
    simp [Matrix.vecMul, dotProduct, Matrix.single_apply]
  · simp [Matrix.vecMul, dotProduct, h,Ne.symm h]

omit [Fintype α] in
theorem gain_prod_in {R : Finset α} (hb : b ∈ R) (h : Tall x) (a : α) (M : ℝ) :
    odds a b x * (∏ i ∈ R, gain a b x i / M) = ∏ i ∈ R, x i / M := by
  have he : (∏ i ∈ R.erase b, gain a b x i / M) = ∏ i ∈ R.erase b, x i / M :=
    prod_congr rfl (fun _ hi ↦ by rw [gain_other _ _ (mem_erase.mp hi).1])
  rw [← mul_prod_erase R _ hb, ← mul_prod_erase R (fun i ↦ x i / M) hb,
    he, gain_self, ← mul_assoc, ← mul_div_assoc, odds,
    div_mul_cancel₀ _ (add_pos (h.pos _) (h.pos _)).ne']

omit [Fintype α] in
theorem gain_prod_out {R : Finset α} (hb : b ∉ R) (a : α) (x : α → ℝ) (M : ℝ) :
    (∏ i ∈ R, gain a b x i / M) = ∏ i ∈ R, x i / M := by
  apply prod_congr rfl
  intro i hi
  rw [gain_other _ _ (ne_of_mem_of_not_mem hi hb)]

theorem Tall.odds_prod (h : Tall x) (a b : α) :
    odds a b x * ∏ i, gain a b x i = ∏ i, x i := by
  simpa using gain_prod_in (mem_univ b) h a 1

end PMix.Rauzy
