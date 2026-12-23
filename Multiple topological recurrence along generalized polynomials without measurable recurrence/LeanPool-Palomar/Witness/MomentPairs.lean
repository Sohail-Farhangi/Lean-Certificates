module
public import Witness.Positive
/-! Fourth moments for bounded centered sums on finite product spaces.
Pair statistics use two matchings, so there is no appeal to an
independence assertion for overlapping pairs. -/
@[expose] public section
noncomputable section
namespace Witness.Random
open Finset

variable {Ω : Type*} [Fintype Ω]
def total (S : Finset ℕ) (f : ℕ → Ω → ℝ) (x : Ω) := ∑ i ∈ S, f i x

def Centered (f : ℕ → Ω → ℝ) (S : Finset ℕ) : Prop :=
  ∀ i ∈ S, ∀ A ⊆ S, i ∉ A → ∀ h : ℝ → ℝ,
    ∑ x, h (total A f x) * f i x = 0

theorem Centered.mono {f : ℕ → Ω → ℝ} {S S' : Finset ℕ} (h : Centered f S) (hs : S' ⊆ S) :
    Centered f S' := fun i hi A ha => h i (hs hi) A (ha.trans hs)

omit [Fintype Ω] in
theorem insert_total {A : Finset ℕ} {i : ℕ} (hi : i ∉ A) (f : ℕ → Ω → ℝ) (x : Ω) :
    total (insert i A) f x = total A f x + f i x := by
  simp [total,hi,add_comm]

theorem moment2 {f : ℕ → Ω → ℝ} (hf : ∀ i x, |f i x| ≤ 1)
    {S : Finset ℕ} (hc : Centered f S) :
    ∑ x, (total S f x)^2 ≤ S.card * (Fintype.card Ω : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [total]
  | @insert i A hi ih =>
    have he := hc i (mem_insert_self _ _) A (subset_insert _ _) hi (fun x => 2*x)
    specialize ih (hc.mono (subset_insert _ _))
    calc
      _ ≤ ∑ x, ((total A f x)^2 + (2*total A f x)*f i x + 1) := by
        apply sum_le_sum
        intro x _
        rw [insert_total hi]
        have ht := pow_le_pow_left₀ (abs_nonneg _) (hf i x) 2
        rw [sq_abs] at ht
        linarith
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,he,card_insert_of_notMem hi]
        simp
        linarith

theorem fourth_step {x y : ℝ} (h : |y| ≤ 1) :
    (x+y)^4 ≤ (x^4 + 4*x^3*y) + 8*x^2 + 3 := by
  have hy := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hy
  have hxy := mul_le_mul_of_nonneg_left hy (sq_nonneg x)
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h 4
  rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ y^4)] at h4
  nlinarith [sq_nonneg (x*y-y^2)]

theorem moment4 {f : ℕ → Ω → ℝ} (hf : ∀ i x, |f i x| ≤ 1)
    {S : Finset ℕ} (hc : Centered f S) :
    ∑ x, (total S f x)^4 ≤ 4*(S.card : ℝ)^2 * Fintype.card Ω := by
  induction S using Finset.induction_on with
  | empty => simp [total]
  | @insert i A hi ih =>
    have he := hc i (mem_insert_self _ _) A (subset_insert _ _) hi (fun x => 4*x^3)
    have ha := hc.mono (subset_insert _ _)
    specialize ih ha
    calc
      _ ≤ ∑ x, ((total A f x)^4 + 4*(total A f x)^3*f i x + 8*(total A f x)^2 + 3) := by
        apply sum_le_sum
        intro x _
        rw [insert_total hi]
        exact fourth_step (hf i x)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,he,← mul_sum,card_insert_of_notMem hi]
        simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        linarith [moment2 hf ha,Nat.cast_nonneg (α := ℝ) (Fintype.card Ω)]
end Witness.Random
