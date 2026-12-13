module

public import Szemeredi.AppendixShares

/-! # Finite witness marginals as fractional packing bounds -/
@[expose] public section
noncomputable section
open Set
namespace Szemeredi.Simplex

variable {J : Type*} [Fintype J] [DecidableEq J] {C : J → Type*}

def partialMass (p : ∀ j, C j → ℝ) (S : Set J) (z : ∀ j, C j) : ℝ := by
  classical
  exact ∏ j ∈ S.toFinset, p j (z j)

omit [DecidableEq J] in
theorem partial_nonneg {p : ∀ j, C j → ℝ} (h : ∀ j c, 0 ≤ p j c)
    (S : Set J) (z : ∀ j, C j) : 0 ≤ partialMass p S z :=
  Finset.prod_nonneg fun j _ => h j _

def compatibleColours (S : Set J) (z y : ∀ j, C j) := ∀ j ∈ S, z j = y j

omit [DecidableEq J] in
theorem freeze_mass (p : ∀ j, C j → ℝ) (S : Set J) (z y : ∀ j, C j) :
    partialMass p S z * (∏ j, freeze p S z j (y j)) =
      flag (compatibleColours S z y) * ∏ j, p j (y j) := by
  classical
  by_cases h : compatibleColours S z y
  · rw [flag_true h,one_mul]
    have he : partialMass p S z = ∏ j, if j ∈ S then p j (z j) else 1 := by
      rw [← Finset.prod_filter]
      unfold partialMass
      exact Finset.prod_congr (by ext j; simp) (fun _ _ => rfl)
    rw [he,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j ∈ S
    · simp [freeze,hj,h j hj,flag]
    simp [freeze,hj]
  unfold compatibleColours at h
  obtain ⟨j,hj⟩ := not_forall.mp h
  obtain ⟨hs,hn⟩ := not_imp.mp hj
  have he : freeze p S z j (y j) = 0 := by simp [freeze,hs,flag,hn]
  rw [flag_false (show ¬ compatibleColours S z y from h),zero_mul,
    Finset.prod_eq_zero (f := fun k => freeze p S z k (y k)) (Finset.mem_univ j) he,mul_zero]

omit [DecidableEq J] in
theorem frozen_zero (p : ∀ j, C j → ℝ) (S : Set J) (z y : ∀ j, C j)
    (h : partialMass p S z = 0) :
    (∏ j, freeze p S z j (y j)) = 0 ∨ (∏ j, p j (y j)) = 0 := by
  by_cases he : compatibleColours S z y
  · right
    have hf := freeze_mass p S z y
    rw [flag_true he,one_mul,h,zero_mul] at hf
    exact hf.symm
  left
  unfold compatibleColours at he
  obtain ⟨j,hj⟩ := not_forall.mp he
  obtain ⟨hs,hn⟩ := not_imp.mp hj
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [freeze,hs,flag,hn])

variable [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)] {k : ℕ}

/-- Exact equality of the observed marginal for each row suffices.
The full joint witness need not be a product. -/
theorem witness_line {a b : ℝ} (ha : 0 ≤ a) (hl : ∀ H : Graph k, a*d H+b ≤ t H)
    (S : Fin (k+1) → Set J) {P : Fin (k+1) → (∀ j, C j) → Prop} (hp : LocalRows S P)
    (p : ∀ j, C j → ℝ) (h₀ : ∀ j x, 0 ≤ p j x) (h₁ : ∀ j, ∑ x, p j x = 1)
    (q : (∀ j, C j) → ℝ) (hq : ∀ z, 0 ≤ q z)
    (hz : ∀ z, (∏ j, p j (z j)) = 0 → q z = 0)
    (hc : ∀ i z, ∑ y, q y * flag (compatibleColours (S i) z y) = partialMass p (S i) z) :
    a * (∑ z, q z * success P z) + b ≤ mass p (success P) := by
  let w (z : ∀ j, C j) := q z * success P z / (∏ j, p j (z j))
  have hw (z) : 0 ≤ w z :=
    div_nonneg (mul_nonneg (hq z) (flag_nonneg _)) (Finset.prod_nonneg fun _ _ => h₀ _ _)
  have hs (z) (h : ¬∀ i, P i z) : w z = 0 := by
    rw [show w z = q z * flag (∀ i, P i z) / _ from rfl,flag_false h,mul_zero,zero_div]
  have he (y) : (∏ j, p j (y j)) * w y = q y * success P y := by
    by_cases h : (∏ j, p j (y j)) = 0
    · rw [h,hz y h,zero_mul,zero_mul]
    exact mul_div_cancel₀ _ h
  have hm : mass p w = ∑ z, q z * success P z := Finset.sum_congr rfl fun z _ => he z
  rw [← hm]
  apply product_line ha hl S hp p h₀ h₁ w hw hs
  intro i z
  rcases (partial_nonneg h₀ (S i) z).eq_or_lt with h|h
  · unfold mass
    refine le_trans (b := 0) (le_of_eq (Finset.sum_eq_zero fun y _ => ?_)) zero_le_one
    rcases frozen_zero p (S i) z y h.symm with hy|hy
    · rw [hy,zero_mul]
    · unfold w
      rw [hy,div_zero,mul_zero]
  apply le_of_mul_le_mul_left _ h
  rw [mul_one,mass,Finset.mul_sum]
  refine le_trans ?_ (hc i z).le
  apply Finset.sum_le_sum
  intro y _
  rw [← mul_assoc,freeze_mass,mul_assoc,he,mul_comm (q y) (flag _)]
  apply mul_le_mul_of_nonneg_left _ (flag_nonneg _)
  by_cases hy : ∀ j, P j y
  · rw [success,flag_true hy,mul_one]
  rw [success,flag_false hy,mul_zero]
  exact hq y

end Szemeredi.Simplex
