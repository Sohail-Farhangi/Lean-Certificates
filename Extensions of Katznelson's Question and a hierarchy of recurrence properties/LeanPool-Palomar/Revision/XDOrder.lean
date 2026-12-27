module
public import Revision.XDParts

/-! At most one order of vanishing is lost per differentiation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

theorem lose_one (i : I) {d p : M I} {k : ℕ}
    (h : d^(k+1) ∣ p) : d^k ∣ pderiv i p := by
  obtain ⟨u,rfl⟩ := h
  rw [pderiv_mul,pderiv_pow,Nat.add_sub_cancel]
  exact dvd_add
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _)

theorem lose_many (D : Finset I) {d p : M I} (k : ℕ)
    (h : d ^ (k+D.card) ∣ p) :
    d^k ∣ (∏ i ∈ D, diffOp ℚ i).val p := by
  classical
  induction D using Finset.induction_on generalizing k with
  | empty => simpa using h
  | @insert i D hi ih =>
    rw [prod_insert hi,op_mul,diff_apply]
    apply lose_one
    apply ih
    rw [Finset.card_insert_of_notMem hi,show k+(D.card+1)=k+1+D.card by omega] at h
    exact h

variable [Fintype I]
def margin (I : Type) [Fintype I] := Fintype.card I + 1

theorem noninjective_zero {a : I → I} (h : ¬ Injective a) (s : I → Bool) {p : M I}
    (hp : denom g I ^ margin I ∣ p) : rename a (parts s p) = 0 := by
  obtain ⟨i,j,hij,hn⟩ := Function.not_injective_iff.mp h
  have hl : wall i j ∣ parts s p := by
    refine (wall_dvd hn g).trans ?_
    rw [← pow_one (denom g I)]
    apply lose_many
    refine (pow_dvd_pow _ ?_).trans hp
    have := Finset.card_le_univ (univ.filter fun i => s i = true)
    unfold margin
    omega
  obtain ⟨b,hb⟩ := hl
  simp [hb,wall,hij]


end Katznelson.Substitutions
end
