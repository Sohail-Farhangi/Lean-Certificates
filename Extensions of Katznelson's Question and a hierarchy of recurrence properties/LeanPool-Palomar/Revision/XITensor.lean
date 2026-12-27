module
public import Revision.XIRelation

/-! Tensorization of independently varying rational jet inputs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J K : Type} [Nonempty K]

theorem tensor_span (v : I → K → J → ℚ) (b : I → J → ℚ)
    (h : ∀ i, b i ∈ Submodule.span ℚ (Set.range (v i))) (D : Finset I) :
    (fun j => ∏ i ∈ D, b i j) ∈ Submodule.span ℚ
      (Set.range fun z : I → K => fun j => ∏ i ∈ D, v i (z i) j) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact Submodule.subset_span ⟨fun _ => Classical.arbitrary K,by simp⟩
  | @insert i D hi ih =>
    let U := Submodule.span ℚ
      (Set.range fun z : I → K => fun j => ∏ k ∈ insert i D, v k (z k) j)
    have aux {a : J → ℚ}
        (ha : a ∈ Submodule.span ℚ (Set.range (v i))) {c : J → ℚ}
        (hc : c ∈ Submodule.span ℚ
          (Set.range fun z : I → K => fun j => ∏ k ∈ D, v k (z k) j)) :
        a * c ∈ U := by
      induction ha using Submodule.span_induction with
      | zero => rw [zero_mul]; exact U.zero_mem
      | add a b _ _ ha hb => rw [add_mul]; exact U.add_mem ha hb
      | smul r x _ hx => rw [smul_mul_assoc]; exact U.smul_mem _ hx
      | mem a ha =>
        obtain ⟨k,rfl⟩ := ha
        induction hc using Submodule.span_induction with
        | zero => rw [mul_zero]; exact U.zero_mem
        | add a b _ _ ha hb => rw [mul_add]; exact U.add_mem ha hb
        | smul r x _ hx => rw [mul_smul_comm]; exact U.smul_mem _ hx
        | mem c hc =>
          obtain ⟨z,rfl⟩ := hc
          apply Submodule.subset_span
          refine ⟨Function.update z i k,?_⟩
          funext j
          dsimp only
          rw [prod_insert hi,Function.update_self,Pi.mul_apply]
          exact congrArg (v i k j * ·) (Finset.prod_congr rfl fun t ht =>
            by rw [Function.update_of_ne (show t ≠ i by rintro rfl; contradiction)])
    rw [show (fun j => ∏ k ∈ insert i D, b k j) = b i * (fun j => ∏ k ∈ D, b k j) by
      funext j; rw [prod_insert hi]; rfl]
    exact aux (h i) ih


end Katznelson.Substitutions
end
