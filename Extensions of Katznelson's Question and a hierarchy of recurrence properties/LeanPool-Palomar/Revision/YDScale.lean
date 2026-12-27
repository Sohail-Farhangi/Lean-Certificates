module
public import Revision.YDTune
public import Revision.YDFinite

/-! Finite centered polynomial templates giving a monochromatic base and all shifts by a common positive dilation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.FinitePattern
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial
def scale (p : R) (k : ℕ) : R := d (tune p) k
theorem scale_eval (p : R) (k : ℕ) (n : ℤ) :
    (scale p k).eval n = p.eval (k*n) - p.eval 0 := tune_change p n k

theorem dilation (F : Set R) (hf : F.Finite) (κ : Type) [Fintype κ] :
    ∃ (D : Set R) (N : Set ℕ), D.Finite ∧ N.Finite ∧
    (∀ p ∈ D, p.eval 0 = 0) ∧ (∀ k ∈ N, 0 < k) ∧
    ∀ c : R → κ, ∃ x ∈ D, ∃ k ∈ N, ∀ p ∈ F,
      x + scale p k ∈ D ∧ c (x+scale p k) = c x := by
  obtain ⟨D,N,hd,hn,h⟩ := finite_vdw _ (hf.image tune) κ
  let z : R → R := fun p => p-C (p.eval 0)
  let T := D ∪ Set.image2 (· + ·) D (Set.image2 scale F N)
  have ht : T.Finite := hd.union (hd.image2 _ (hf.image2 _ hn))
  refine ⟨z '' T,N ∩ Set.Ioi 0,ht.image _,hn.inter_of_left _,?_,fun _ hp => hp.2,?_⟩
  · rintro _ ⟨p,_,rfl⟩; simp [z]
  intro c
  obtain ⟨x,hx,k,hk,hp,hw⟩ := h (c ∘ z)
  refine ⟨z x,⟨x,Or.inl hx,rfl⟩,k,⟨hk,hp⟩,fun p ht => ?_⟩
  have he : z (x+scale p k) = z x + scale p k := by
    simp only [z,eval_add,scale_eval,mul_zero,sub_self,add_zero]; abel
  rw [← he]
  exact ⟨⟨_,Or.inr ⟨x,hx,_,⟨p,ht,k,hk,rfl⟩,rfl⟩,rfl⟩,hw _ ⟨p,ht,rfl⟩⟩

end Katznelson.Lifting.Averaging.FinitePattern
end
