module
public import Katznelson.Refinement
public import Katznelson.TrivialNil
public import Katznelson.NilGeometry

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems NilBohr.NilSystems.Components NilBohr.Alweiss

open scoped Topology Manifold ContDiff
open NilBohr.Malcev
theorem cofinal {B : Set ℕ} (h : NilTest B) :
    ∃ i : Selection, ∃ x : (select i).K, (select i).times x ⊆ B := by
  obtain ⟨X,τ,T,⟨M,e,he⟩,x,U,hU,hx,hsub⟩ := h
  obtain ⟨a,ha⟩ := QuotientGroup.mk_surjective (e x)
  have horb (n : ℕ) : e (T^[n] x) = ((M.g ^ n * a : M.G) : M.G ⧸ M.Γ) := by
    induction n with
    | zero => simpa using ha.symm
    | succ n ih =>
      rw [iterate_succ_apply',he,ih,pow_succ',mul_assoc]
      rfl
  obtain ⟨i,y,hy⟩ := refinement M a (hU.preimage e.symm.continuous)
    (by simpa only [Set.mem_preimage,ha,e.symm_apply_apply] using hx)
  refine ⟨i,y,?_⟩
  intro r hr
  have hhit := hy r hr
  obtain ⟨t,ht,_,heq⟩ := hr
  refine hsub ⟨heq ▸ Nat.mul_pos (select i).pos ht,?_⟩
  simpa only [Set.mem_preimage,← horb,e.symm_apply_apply] using hhit

theorem exists_code : Nonempty Code := by
  obtain ⟨M⟩ := trivial_nil
  obtain ⟨_,_,D,_⟩ := affine_model M 1
  let V : View D.n := ⟨M,D,D.c⟩
  obtain ⟨k,s,h⟩ := V.table
  exact ⟨⟨⟨D.n,k,s⟩,V,h⟩⟩

/-- Lemma 5.2. Every test contains a member of the list at some
parameter, and each item occurs at arbitrarily large positive indices. -/
theorem catalogue :
    ∃ F : ℕ → Test, (∀ B : Set ℕ, NilTest B →
      ∃ j : ℕ, 0 < j ∧ ∃ x : (F j).K, (F j).times x ⊆ B) ∧
      ∀ i n : ℕ, ∃ j : ℕ, n < j ∧ F j = F i := by
  have : Nonempty Code := exists_code
  obtain ⟨e,he⟩ := exists_surjective_nat Selection
  let F := fun n => select (e (Nat.unpair n).1)
  have hh (i n) : F (Nat.pair i (n+1)) = select (e i) := by
    simp [F,Nat.unpair_pair]
  refine ⟨F,?_,?_⟩
  · intro B hB
    obtain ⟨i,hi⟩ := cofinal hB
    obtain ⟨k,rfl⟩ := he i
    exact ⟨Nat.pair k (0+1),Nat.right_le_pair _ _,by rwa [hh]⟩
  intro i n
  exact ⟨Nat.pair (Nat.unpair i).1 (n+1),Nat.right_le_pair _ _,hh _ n⟩

end Katznelson.Flag
end
