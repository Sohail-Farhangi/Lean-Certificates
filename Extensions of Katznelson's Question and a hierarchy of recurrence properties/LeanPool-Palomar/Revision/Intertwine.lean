module
public import Revision.CenterForm
public import Revision.Change

/-! Row-by-row interpolation of a central matrix. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Spin

variable {m q : ℕ} [NeZero m] [NeZero q] {a : ℂ}

theorem weights (ha : a^m = 1) (s : Finset (Fin q)) (hs : 0 ∉ s) :
    ∃ A : Spin → SU q, Continuous A ∧ Weight m A 0 (a⁻¹^s.card) ∧
      (∀ i ∈ s, Weight m A i a) ∧ ∀ i ∉ s, i ≠ 0 → Weight m A i 1 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,continuous_const,?_,by simp,fun i _ _ => ?_⟩ <;> simp [Weight]
  | @insert i s hi ih =>
    have hi₀ : i ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨A,hA,hj,h₁,h₂⟩ := ih (fun h => hs (mem_insert_of_mem h))
    have hv : (a⁻¹^s.card)^m = 1 := by rw [← pow_mul,mul_comm,pow_mul,inv_pow,ha,inv_one,one_pow]
    obtain ⟨B,hB,bi,bj,br⟩ := change_weights hi₀ ha hv hA (h₂ i hi hi₀) hj
    rw [card_insert_of_notMem hi,pow_succ,← div_eq_mul_inv]
    refine ⟨B,hB,bj,?_,?_⟩
    · intro l hl
      rcases mem_insert.mp hl with rfl|hm
      · exact bi
      exact br l (by rintro rfl; contradiction) (by rintro rfl; exact hs hl) a (h₁ l hm)
    intro l hl hne
    simp only [mem_insert,not_or] at hl
    exact br l hl.1 hne 1 (h₂ l hl.2 hne)

theorem lift_SU {c : SU q} (h : ∀ x, c*x = x*c) (hc : c^m = 1) :
    ∃ f : Spin → SU q, Continuous f ∧ ∀ x, f (rot (root m)*x) = c * f x := by
  obtain ⟨a,he,hq,ha⟩ := scalar_form h hc
  obtain ⟨A,hA,hj,h₁,_⟩ := weights ha (univ.erase (0:Fin q)) (notMem_erase _ _)
  have eq : a⁻¹ ^ (univ.erase (0:Fin q)).card = a := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    have h₀ : a ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm ha]; exact one_ne_zero)
    apply mul_right_cancel₀ (pow_ne_zero (q-1) h₀)
    rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ h₀),← pow_succ',Nat.sub_add_cancel (NeZero.pos q),hq]
  rw [eq] at hj
  refine ⟨A,hA,fun x => ?_⟩
  apply Subtype.ext
  change _ = c.val * (A x).val
  rw [he,smul_mul_assoc,one_mul]
  ext i j
  rw [Matrix.smul_apply,smul_eq_mul]
  by_cases hi : i = 0
  · subst i; exact hj x j
  exact h₁ _ (mem_erase.mpr ⟨hi,mem_univ _⟩) x j

end Katznelson.CentralShift
end
