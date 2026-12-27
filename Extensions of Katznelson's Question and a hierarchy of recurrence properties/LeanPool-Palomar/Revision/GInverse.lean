module
public import Revision.GRow

/-! Reindexing is an automorphism of the row lattice by finite triangular substitution. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


namespace Register
variable (A : Register)

def Below (k : ℕ) (r : A.Row) := ∀ i j, k ≤ A.wt i → r i j = 0

theorem drop (t : ℤ) {k : ℕ} {r : A.Row} (h : A.Below (k+1) r) :
    A.Below k (A.move t r - r) := by
  intro i j hi
  rw [Pi.sub_apply,Pi.sub_apply,move_at,sum_eq_single i]
  · simp [A.diag]
  · intro l _ hl
    by_cases he : A.M t l i = 0
    · rw [he,mul_zero]
    rw [h l j (hi.trans_lt (A.low _ _ _ hl he)),zero_mul]
  simp

theorem invert (t : ℤ) : Bijective (A.move t) := by
  have h : ∀ k r, A.Below k r →
      (A.move t r = 0 → r = 0) ∧ ∃ s, A.move t s = r := by
    intro k
    induction k with
    | zero =>
      intro r hr
      have e : r = 0 := funext fun i => funext fun j => hr i j (Nat.zero_le _)
      exact ⟨fun _ => e,0,(map_zero _).trans e.symm⟩
    | succ k ih =>
      intro r hr
      obtain ⟨hin,s,hs⟩ := ih _ (A.drop t hr)
      refine ⟨fun he => ?_,r-s,by rw [map_sub,hs,sub_sub_cancel]⟩
      rw [he,zero_sub] at hin
      exact neg_eq_zero.mp (hin (by rw [map_neg,he,neg_zero]))
  have ha (r : A.Row) : A.Below (Finset.univ.sup A.wt + 1) r :=
    fun i _ hi => False.elim ((Nat.not_succ_le_self _)
      (hi.trans (Finset.le_sup (f:=A.wt) (Finset.mem_univ i))))
  exact ⟨fun x y he => sub_eq_zero.mp ((h _ _ (ha (x-y))).1
    (by rw [map_sub,he,sub_self])),fun r => (h _ _ (ha r)).2⟩

def changeRows (t : ℤ) : A.Row ≃+ A.Row :=
  AddEquiv.ofBijective (A.move t) (A.invert t)

end Register

end Katznelson.Expressions
end
