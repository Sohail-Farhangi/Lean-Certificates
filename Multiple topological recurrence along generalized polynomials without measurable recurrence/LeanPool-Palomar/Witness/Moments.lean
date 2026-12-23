module
public import Witness.Signs

@[expose] public section
noncomputable section
namespace Witness
open Finset
variable {I : Type} [DecidableEq I] [Fintype I]
abbrev mass (I : Type) [DecidableEq I] [Fintype I] := (Fintype.card (I → Bit) : ℝ)

theorem pair_sum {S : Finset I} {i : I} (hi : i ∉ S) (f g : ℝ → ℝ)
    (h : ∀ (a : ℝ) (b : Bit), f (a+sign b) + f (a-sign b) = 2*g a) :
    ∑ x : I → Bit, f (score (insert i S) x) = ∑ x : I → Bit, g (score S x) := by
  let F := fun x => f (score (insert i S) x)
  have eq : ∑ x, F (switchAt i x) = ∑ x, F x := Fintype.sum_equiv (switchAt i) _ _ (fun _ => rfl)
  have eq' : ∑ x, F x + ∑ x, F (switchAt i x) = 2 * ∑ x, g (score S x) := by
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro x _
    unfold F
    rw [score_switch hi,score_insert hi]
    exact h _ _
  rw [eq] at eq'
  change ∑ x, F x = _
  linarith

theorem second (S : Finset I) :
    ∑ x : I → Bit, score S x ^ 2 = (S.card : ℝ) * mass I := by
  induction S using Finset.induction_on with
  | empty => simp [score]
  | @insert i s hi ih =>
    rw [pair_sum hi (fun a => a^2) (fun a => a^2+1) (by
      intro a b; rcases bit_cases b with rfl|rfl <;> simp <;> ring)]
    rw [sum_add_distrib,ih,card_insert_of_notMem hi]
    simp [mass]
    ring

theorem fourth (S : Finset I) :
    ∑ x : I → Bit, score S x ^ 4 = (3*(S.card : ℝ)^2 - 2*S.card) * mass I := by
  induction S using Finset.induction_on with
  | empty => simp [score]
  | @insert i s hi ih =>
    rw [pair_sum hi (fun a => a^4) (fun a => a^4 + 6*a^2 + 1) (by
      intro a b; rcases bit_cases b with rfl|rfl <;> simp <;> ring)]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,ih,second,card_insert_of_notMem hi]
    simp [mass]
    ring
end Witness
