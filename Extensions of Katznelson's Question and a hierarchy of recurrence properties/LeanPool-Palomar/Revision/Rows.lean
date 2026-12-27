module
public import Revision.Givens
public import Revision.Blocks

/-! Two-row formula inside SU(q). -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {q : ℕ} {i j : Fin q}

structure PairSlot (i j : Fin q) where
  atPair : SU 2 → SU q
  cont : Continuous atPair
  hit : ∀ A a b, (atPair A).val (![i,j] a) (![i,j] b) = A.val a b
  miss : ∀ A a b, (a ≠ i ∧ a ≠ j ∨ b ≠ i ∧ b ≠ j) →
      (atPair A).val a b = (1 : Mat q) a b
  sep : i ≠ j

def slot (h : i ≠ j) : PairSlot i j :=
  ⟨(place_on h).choose,(place_on h).choose_spec.1,
    (place_on h).choose_spec.2.1,(place_on h).choose_spec.2.2,h⟩

namespace PairSlot

variable (S : PairSlot i j) (A : SU 2) (B : SU q)

theorem row (a : Fin 2) (b : Fin q) :
    (S.atPair A * B).val (![i,j] a) b =
      A.val a 0 * B.val i b + A.val a 1 * B.val j b := by
  change ( (S.atPair A).val * B.val ) _ _ = _
  rw [Matrix.mul_apply,← sum_subset (subset_univ ({i,j} : Finset (Fin q))) ?_]
  · rw [sum_pair S.sep]
    have h₀ := S.hit A a 0
    have h₁ := S.hit A a 1
    change (S.atPair A).val (![i,j] a) i = _ at h₀
    change (S.atPair A).val (![i,j] a) j = _ at h₁
    rw [h₀,h₁]
  intro k _ h
  simp only [mem_insert,mem_singleton,not_or] at h
  rw [S.miss A _ _ (.inr h),Matrix.one_apply_ne,zero_mul]
  fin_cases a
  · exact Ne.symm h.1
  exact Ne.symm h.2

theorem other (a b : Fin q) (h : a ≠ i ∧ a ≠ j) :
    (S.atPair A * B).val a b = B.val a b := by
  change ((S.atPair A).val * B.val) a b = _
  conv_rhs => rw [← one_mul B.val]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [S.miss A _ _ (.inl h)]

theorem col (a : Fin q) (b : Fin 2) :
    (B * S.atPair A).val a (![i,j] b) =
      B.val a i * A.val 0 b + B.val a j * A.val 1 b := by
  change (B.val * (S.atPair A).val) a _ = _
  rw [Matrix.mul_apply,← sum_subset (subset_univ ({i,j} : Finset (Fin q))) ?_]
  · rw [sum_pair S.sep]
    have h₀ := S.hit A 0 b
    have h₁ := S.hit A 1 b
    change (S.atPair A).val i (![i,j] b) = _ at h₀
    change (S.atPair A).val j (![i,j] b) = _ at h₁
    rw [h₀,h₁]
  intro k _ h
  simp only [mem_insert,mem_singleton,not_or] at h
  rw [S.miss A _ _ (.inl h),Matrix.one_apply_ne,mul_zero]
  fin_cases b
  · exact h.1
  exact h.2

end PairSlot

end Katznelson.CentralShift
end
