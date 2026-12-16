module
public import Katznelson.Defs
public import Mathlib.Data.Nat.Choose.Factorization

/-! Enough primes of polynomial size. Keeping a polynomial bound is
important when counting possible table tests. -/
@[expose] public section
namespace Katznelson.FiniteRotation
open Finset Nat

def primesTo (n : ℕ) := (range (2*n+1)).filter Nat.Prime

theorem binomial_prime_bound (n : ℕ) (hn : 4 ≤ n) :
    4^n < (2*n)^((primesTo n).card+1) := by
  have he : (∏ p ∈ primesTo n, p ^ n.centralBinom.factorization p) = n.centralBinom := by
    rw [primesTo,prod_filter]
    apply Eq.trans _ (Nat.prod_pow_factorization_centralBinom n)
    apply prod_congr rfl
    intro p _
    split
    · rfl
    · rename_i hp
      rw [factorization_eq_zero_of_not_prime _ hp,pow_zero]
  have hu : n.centralBinom ≤ (2*n)^(primesTo n).card := by
    rw [← he,← prod_const]
    exact prod_le_prod fun i _ => Nat.pow_factorization_choose_le (by omega)
  rw [_root_.pow_succ']
  have := Nat.four_pow_lt_mul_centralBinom n hn
  nlinarith [Nat.mul_le_mul_left n hu]

theorem poly_bound {M : ℕ} (hM : 6 ≤ M) :
    2*M^2+1 < (primesTo (M^5)).card := by
  have h : 4 ≤ M^5 := by
    exact le_trans (by norm_num : 4 ≤ 6^5) (Nat.pow_le_pow_left hM _)
  have hx := binomial_prime_bound (M^5) h
  have hp : 2*M^5 ≤ 2^(1+M*5) := by
    rw [pow_add,pow_one,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  by_contra! he
  have hb : (1+M*5)*((primesTo (M^5)).card+1) ≤ 2*M^5 := by
    calc
      _ ≤ (6*M)*(4*M^2) := by gcongr <;> nlinarith
      _ = 24*M^3 := by ring
      _ ≤ (2*M^2)*M^3 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  apply hx.not_ge
  calc
    _ ≤ (2^(1+M*5))^((primesTo (M^5)).card+1) := Nat.pow_le_pow_left hp _
    _ ≤ 2^(2*M^5) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hb
    _ = _ := by rw [pow_mul]; rfl

theorem fresh_primes {M : ℕ} (hM : 6 ≤ M) {ι : Type} [Fintype ι]
    (hc : Fintype.card ι ≤ M^2) :
    ∃ p : ι → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime ∧ M^2 < p i ∧ p i ≤ M^6 := by
  let S := primesTo (M^5)
  let U := S \ range (M^2+1)
  have hu : S ⊆ U ∪ range (M^2+1) := by
    intro p hp
    by_cases h : p ∈ range (M^2+1)
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have hs := (card_le_card hu).trans (card_union_le _ _)
  rw [card_range] at hs
  have hb : 2*M^2+1 < S.card := poly_bound hM
  have he : Fintype.card ι ≤ Fintype.card U := by rw [Fintype.card_coe]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => ?_⟩
  obtain ⟨hp,hn⟩ := mem_sdiff.mp (e i).property
  obtain ⟨ha,hpr⟩ := mem_filter.mp hp
  rw [mem_range] at ha hn
  refine ⟨hpr,le_of_not_gt hn,?_⟩
  apply le_trans (Nat.le_of_lt_succ ha)
  rw [show M^6 = M*M^5 by ring]
  exact Nat.mul_le_mul_right _ (by omega)

end Katznelson.FiniteRotation
end
