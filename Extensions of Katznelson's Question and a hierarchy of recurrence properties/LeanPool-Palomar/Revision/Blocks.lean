module
public import Revision.Scalars

/-! Placing a special unitary block on an arbitrary ordered pair of distinct rows. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {q : ℕ} {J : Type} [Fintype J] [DecidableEq J]

def place (e : Fin 2 ⊕ J ≃ Fin q) (A : SU 2) : SU q :=
  ⟨reindex e e (fromBlocks A.val 0 0 1),by
    rw [mem_specialUnitaryGroup_iff,det_reindex_self,det_fromBlocks_zero₂₁,determinant,
      det_one,one_mul,mem_unitaryGroup_iff,star_eq_conjTranspose,conjTranspose_reindex,
      reindex_apply,reindex_apply,submatrix_mul_equiv,fromBlocks_conjTranspose,
      fromBlocks_multiply]
    have he : A.val * A.valᴴ = 1 := mem_unitaryGroup_iff.mp (uni A)
    simp [he]⟩

theorem place_cont (e : Fin 2 ⊕ J ≃ Fin q) : Continuous (place e) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  simp only [reindex_apply,submatrix_apply]
  cases e.symm i with
  | inl k =>
    cases e.symm j with
    | inl l => exact entry k l
    | inr l => exact continuous_const
  | inr _ =>
    cases e.symm j <;> exact continuous_const

theorem place_pair (e : Fin 2 ⊕ J ≃ Fin q) (A : SU 2) (i j : Fin 2) :
    (place e A).val (e (.inl i)) (e (.inl j)) = A.val i j := by
  simp [place,reindex_apply]

theorem place_out (e : Fin 2 ⊕ J ≃ Fin q) (A : SU 2) (i j : Fin q)
    (h : i ≠ e (.inl 0) ∧ i ≠ e (.inl 1) ∨ j ≠ e (.inl 0) ∧ j ≠ e (.inl 1)) :
    (place e A).val i j = (1 : Mat q) i j := by
  obtain ⟨a,rfl⟩ := e.surjective i
  obtain ⟨b,rfl⟩ := e.surjective j
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      fin_cases u <;> fin_cases v <;> simp at h
    | inr v => simp [place,reindex_apply]
  | inr u => cases b <;> simp [place,reindex_apply,Matrix.one_apply]

theorem place_on {i j : Fin q} (h : i ≠ j) : ∃ R : SU 2 → SU q, Continuous R ∧
    (∀ A a b, (R A).val (![i,j] a) (![i,j] b) = A.val a b) ∧
    (∀ A a b, (a ≠ i ∧ a ≠ j ∨ b ≠ i ∧ b ≠ j) →
      (R A).val a b = (1 : Mat q) a b) := by
  classical
  let f : Fin 2 → Fin q := ![i,j]
  have hf : Function.Injective f := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [f,h,h.symm]
  let e := (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun x => x ∈ Set.range f))
  exact ⟨place e,place_cont e,place_pair e,place_out e⟩

end Katznelson.CentralShift
end
