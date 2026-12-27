module
public import Revision.XKHit

/-! A finite set of coefficients from any IP set suffices for all dilations simultaneously. -/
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
theorem star_limit (x : G) (p : Polynomial ℤ) (hp0 : p.eval 0 = 0)
    {U : Set G} (hu : IsOpen U) (he : 1 ∈ U) {f : ℤ → G}
    (hf : f ∈ closure (Set.range (fun n : ℤ => fun k : ℤ => x ^ p.eval (k*n)))) :
    DenseFS (fun k => f k ∈ U) := by
  obtain ⟨r,hr⟩ := some_bound p
  let m := 2^S.d*r+1
  refine recurrent_block S r m (Nat.lt_succ_self _) hu he ?_
  have hc : IsClosed {w : ℤ → G | Block S r m w} := block_close S r m
  exact closure_minimal (Set.range_subset_iff.mpr fun n => encode S r m hr hp0 x n) hc hf

variable {J : Type}
theorem select_finite {Y : Type} [TopologicalSpace Y] (K : Set Y) (hc : IsCompact K)
    (P : Y → ℤ → Prop) (ho : ∀ k, IsOpen {y | P y k})
    (hp : ∀ y ∈ K, DenseFS (P y)) (a : Stream' ℤ) :
    ∃ D : Finset ℤ, (∀ k ∈ D, Hindman.FS a k) ∧ ∀ y ∈ K, ∃ k ∈ D, P y k := by
  classical
  let W (k : {k // Hindman.FS a k}) := {y | P y k.val}
  obtain ⟨B,hB⟩ := hc.elim_finite_subcover W (fun k => ho _) (by
    intro y hy
    obtain ⟨k,hk,h⟩ := hp y hy a
    exact Set.mem_iUnion.mpr ⟨⟨k,hk⟩,h⟩)
  refine ⟨B.image Subtype.val,?_,?_⟩
  · intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact i.property
  intro y hy
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hB hy)
  exact ⟨_,Finset.mem_image_of_mem _ hi,h⟩


end Katznelson.RightGroup
end
