module

public import PMix.Energy
public import PMix.TowerLoss

/-! # From one polynomial to simultaneous control of all rows -/
@[expose] public section
noncomputable section
open PMix.Tower Finset
namespace PMix.Sampling

variable {A : Type*} [Fintype A] {G : ℕ} {B : ℝ}

theorem sum_square (u : A → ℝ) :
    (∑ i, u i)^2 ≤ Fintype.card A * ∑ i, u i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : A ↦ (1:ℝ)) u

theorem collective (u : A → ℕ → ℝ) (hb : ∀ a, ∑ i ∈ range G, (u a i)^2 ≤ B) :
    ∑ i ∈ range G, (∑ a, u a i)^2 ≤ Fintype.card A ^ 2 * B := by
  apply (sum_le_sum (s:=range G) (fun i _ ↦ sum_square fun a ↦ u a i)).trans
  rw [← mul_sum,sum_comm,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (g:=fun _ ↦ B) (fun a _ ↦ hb a)) (Nat.cast_nonneg _)

/-- S is total tower height. Every entry is controlled by a normalized
sum with a different set of exponents, and at most S terms. -/
def Capped (P : ℝ → A → A → ℂ) (S K : ℝ) : Prop :=
  ∀ J I, ∃ T : Finset ℕ, (T.card:ℝ) ≤ S ∧ (∀ v ∈ T, (v:ℝ) ≤ S) ∧
    ∀ x : ℝ, ‖P x J I‖ ≤ K/S * ‖poly T (fun _ ↦ 1) x‖

theorem single_grid {T : Finset ℕ} {S K : ℝ} (hg : 0 < G) (hS : 0 < S)
    (h₁ : 16*S ≤ G) (h₂ : (G:ℝ) ≤ B*S)
    (ht : (T.card:ℝ) ≤ S) (hv : ∀ v ∈ T, (v:ℝ) ≤ S) :
    ∑ i ∈ range G, (K/S * amp G i T (fun _ ↦ 1))^2 ≤ K^2*(4*B) := by
  have h : ∀ v ∈ T, 16*v ≤ G := by
    intro v h
    exact_mod_cast (mul_le_mul_of_nonneg_left (hv v h) (by norm_num : (0:ℝ) ≤ 16)).trans h₁
  simp_rw [mul_pow,← mul_sum]
  have he := energy_le (a:=fun _ ↦ 1) hg h (by simp)
  have hl := mul_le_mul h₂ ht (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h₂)
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hl (by norm_num)))
    (sq_nonneg (K/S))).trans_eq ?_
  field_simp

end PMix.Sampling
