module
public import Revision.XKUniform

/-! One finite coefficient set works for every common dilation and a whole list of polynomials. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [Right G]
    (S : Tower G)

open Polynomial
include S in
theorem broadcast (x : G) (P : Finset (Polynomial ℤ)) (hp : ∀ p ∈ P, p.eval 0 = 0)
    {U : Set G} (hu : IsOpen U) (he : 1 ∈ U) (a : Stream' ℤ) :
    ∃ D : Finset ℤ, (∀ k ∈ D, Hindman.FS a k) ∧
      ∀ n : ℤ, ∃ k ∈ D, ∀ p ∈ P, x ^ p.eval (k*n) ∈ U := by
  classical
  let Q := fun (n : ℤ) (p : Polynomial ℤ) (k : ℤ) => x ^ p.eval (k*n)
  let K := closure (Set.range Q)
  let R := fun (z : Polynomial ℤ → ℤ → G) (k : ℤ) => ∀ p ∈ P, z p k ∈ U
  have ho (k : ℤ) : IsOpen {z | R z k} := by
    simp only [R,Set.ofPred_forall]
    exact isOpen_biInter_finset fun p _ => hu.preimage
      (show Continuous (fun z : Polynomial ℤ → ℤ → G => z p k) by fun_prop)
  have hr (z) (hz : z ∈ K) : DenseFS (R z) := by
    apply DenseFS.finite P (fun p k => z p k ∈ U)
    intro p h
    refine star_limit S x p (hp p h) hu he ?_
    have hz' := image_closure_subset_closure_image
      (show Continuous (fun z : Polynomial ℤ → ℤ → G => z p) from continuous_apply p)
      (s:=Set.range Q) (Set.mem_image_of_mem _ hz)
    rwa [← Set.range_comp] at hz'
  obtain ⟨D,hd,hf⟩ := select_finite _ isClosed_closure.isCompact R ho hr a
  exact ⟨_,hd,fun n => hf _ (subset_closure ⟨n,rfl⟩)⟩


end Katznelson.RightGroup
end
